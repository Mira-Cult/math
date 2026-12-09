import TMLibPA.RelationalLet

namespace TMLibPA.LeastOrigin
open BeeperPA.Spec.PA BeeperPA.PAControls TMLibPA.CertifiedArithmetic
open TMLibPA.QuantifierBounds TMLibPA.RelationalLet
set_option autoImplicit false

theorem safe_successor_self (x : Nat) (p : Form) : SafeSubst x (.succ (.var x)) p := by
  induction p with
  | eq a b | lt a b => trivial
  | neg p ih => exact ih
  | imp p q ihp ihq => exact ⟨ihp,ihq⟩
  | all y p ih =>
    by_cases hy : y=x
    · exact .inl hy
    · exact .inr ⟨by simp [Term.vars,hy],ih⟩

theorem object_induction (x : Nat) (g p : Form) (fresh : x ∉ g.freeVars)
    (base : Derives (.imp g (p.subst x .zero)))
    (advance : Derives (.imp g (.imp p (p.subst x (.succ (.var x)))))) :
    Derives (.imp g (.all x p)) := by
  have ax := Derives.ind x p (safeSubst_of_vars_nil x rfl p) (safe_successor_self x p)
  exact imp_mp_ctx (imp_mp_ctx (weaken _ ax) base) (to_context_all x fresh advance)

def earlier (current other : Nat) (previous : Form) : Form :=
  .bEx other (.var current) previous

def emptyBelow (_current other : Nat) (previous : Form) (limit : Term) : Form :=
  .bAll other limit (.neg previous)

def noOrigin (current other : Nat) (p : Form) : Form :=
  .all current (.imp p (earlier current other (p.subst current (.var other))))

-- The previous-index binder remains in the exact stock formula. There is no
-- semantic replacement of a row by choosing a fresh outside witness.
theorem emptyBelow_no_earlier (x y : Nat) (f : Form) :
    Derives (.imp (emptyBelow x y f (.var x)) (.neg (earlier x y f))) := by
  unfold emptyBelow earlier Form.bAll Form.bEx Form.ex
  exact imp_syl (forall_mono y (dni (.imp (.lt (.var y) (.var x)) (.neg f)))) (dni _)

theorem noOrigin_noRows (x y : Nat) (p : Form)
    (xy : x ≠ y) (fy : y ∉ p.freeVars)
    (ren : SafeSubst x (.var y) p)
    (back_safe : SafeSubst y (.var x) (p.subst x (.var y)))
    (back_sub : (p.subst x (.var y)).subst y (.var x) = p) :
    Derives (.imp (noOrigin x y p) (.neg (.ex x p))) := by
  let g := noOrigin x y p
  let f := p.subst x (.var y)
  let i := emptyBelow x y f (.var x)
  have yx : y≠x := Ne.symm xy
  have xf : x ∉ f.freeVars := subst_removes_bound x p (.var y) (by simp [Term.vars,xy])
  have gx : x ∉ g.freeVars := by simp [g,noOrigin,Form.freeVars]
  have gy : y ∉ g.freeVars := by
    simp [g,noOrigin,earlier,Form.bEx,Form.ex,Form.and,Form.freeVars,fy]
  have iy : y ∉ i.freeVars := by simp [i,emptyBelow,Form.bAll,Form.freeVars]
  have isub (t : Term) : i.subst x t = emptyBelow x y f t := by
    simp [i,emptyBelow,Form.bAll,Form.subst,Term.subst,yx,form_subst_fixed x t f xf]
  have base : Derives (.imp g (i.subst x .zero)) := by
    rw [isub]
    exact weaken _ (.gen y (.mp (ex_falso _ _) (.ltZero (.var y))))
  have g_to_reply : Derives (.imp g (.imp p (earlier x y f))) := by
    have h := Derives.allElim x (.var x) (.imp p (earlier x y f))
      (safeSubst_var_self x _)
    simpa [g,noOrigin,f,form_subst_var_self] using h
  let D := Form.and g i
  have no_reply : Derives (.imp D (.neg (earlier x y f))) :=
    imp_syl (and_right _ _) (emptyBelow_no_earlier x y f)
  have no_current : Derives (.imp D (.neg p)) :=
    imp_mp_ctx (imp_syl (imp_syl (and_left _ _) g_to_reply) (contraRule _ _)) no_reply
  have old_less : Derives (.imp D (.imp (.lt (.var y) (.var x)) (.neg f))) := by
    have h := Derives.allElim y (.var y) (.imp (.lt (.var y) (.var x)) (.neg f))
      (safeSubst_var_self y _)
    exact imp_syl (and_right _ _) (by simpa [i,emptyBelow,Form.bAll,form_subst_var_self] using h)
  have old_equal : Derives (.imp D (.imp (.eq (.var y) (.var x)) (.neg f))) := by
    have h := Derives.eqSubst x (.var x) (.var y) (.neg p) (safeSubst_var_self x _) ren
    have h' : Derives (.imp (.eq (.var x) (.var y)) (.imp (.neg p) (.neg f))) := by
      simpa [Form.subst,f,form_subst_var_self] using h
    exact imp_mp_ctx (weaken _ (imp_swap (imp_syl (eq_symm_imp _ _) h'))) no_current
  have next : Derives (.imp D (.imp (.lt (.var y) (.succ (.var x))) (.neg f))) := by
    let A := Form.lt (.var y) (.var x)
    let B := Form.eq (.var y) (.var x)
    let O := Form.or A B
    let above := Form.and D O
    have useL : Derives (.imp above (.imp A (.neg f))) := imp_syl (and_left _ _) old_less
    have useR : Derives (.imp above (.imp B (.neg f))) := imp_syl (and_left _ _) old_equal
    exact imp_syl (discharge_and (or_ctx (and_right D O) useL useR))
      (preComp _ (iff_mp (.ltSucc _ _)))
  have dy : y ∉ D.freeVars := by simp [D,Form.and,Form.freeVars,gy,iy]
  have next' : Derives (.imp D (emptyBelow x y f (.succ (.var x)))) :=
    to_context_all y dy next
  have step : Derives (.imp g (.imp i (i.subst x (.succ (.var x))))) := by
    rw [isub]
    exact discharge_and next'
  have allI := object_induction x g i gx base step
  have nextI : Derives (.imp g (emptyBelow x y f (.succ (.var x)))) := by
    have h := Derives.allElim x (.succ (.var x)) i (safe_successor_self x i)
    rw [isub] at h
    exact imp_syl allI h
  have read : Derives (.imp (emptyBelow x y f (.succ (.var x)))
      (.imp (.lt (.var x) (.succ (.var x))) (.neg p))) := by
    let b := Form.imp (.lt (.var y) (.succ (.var x))) (.neg f)
    have hs : SafeSubst y (.var x) b := ⟨trivial,back_safe⟩
    have actual := Derives.allElim y (.var x) b hs
    have hsub : b.subst y (.var x) = .imp (.lt (.var x) (.succ (.var x))) (.neg p) := by
      simp [b,Form.subst,Term.subst,xy,f,back_sub]
    rw [hsub] at actual
    exact actual
  have no_p : Derives (.imp g (.neg p)) :=
    imp_mp_ctx (imp_syl nextI read) (weaken _ (lt_succ_self _))
  exact imp_syl (to_context_all x gx no_p) (dni _)

def rooted (x y : Nat) (p : Form) : Form :=
  .ex x (.and p (.neg (earlier x y (p.subst x (.var y)))))

theorem exists_least_origin (x y : Nat) (p : Form)
    (xy : x ≠ y) (fy : y ∉ p.freeVars)
    (ren : SafeSubst x (.var y) p)
    (back_safe : SafeSubst y (.var x) (p.subst x (.var y)))
    (back_sub : (p.subst x (.var y)).subst y (.var x) = p) :
    Derives (.imp (.ex x p) (rooted x y p)) := by
  let E := earlier x y (p.subst x (.var y))
  let r := rooted x y p
  let g := Form.neg r
  let W := Form.and p (.neg E)
  have ent : Derives (.imp W r) := by
    have h := ex_enter x (.var x) W (safeSubst_var_self x W)
    simpa [r,rooted,W,E,form_subst_var_self] using h
  have nW : Derives (.imp g (.neg W)) := contrapos ent
  have orRoot : Derives (.imp (.neg W) (.imp p E)) :=
    imp_syl (dne (.imp p (.neg (.neg E)))) (postComp p (dne E))
  have hgn : Derives (.imp g (noOrigin x y p)) :=
    to_context_all x (by simp [g,r,rooted,Form.ex,Form.freeVars]) (imp_syl nW orRoot)
  have nE := imp_syl hgn (noOrigin_noRows x y p xy fy ren back_safe back_sub)
  exact imp_syl (imp_syl (dni _) (contrapos nE)) (dne _)

/-- Different arithmetic client, a true marked residue 3 in an arbitrary
published radix rail at any time. Numeric test cannot choose an unlicensed
later row; the output is the actual object proof of an earliest live 3. -/
def markedAt : Form :=
  boundedSlot 27 (.var 2) (.succ (.mul (.succ (.var 12)) (.var 6))) (.num 3)

theorem marked_rail_has_origin :
    Derives (.imp (.ex 12 markedAt) (rooted 12 13 markedAt)) := by
  have hren : SafeSubst 12 (.var 13) markedAt :=
    (safeCheck_exact _ _ _).1 (by decide)
  have hback : SafeSubst 13 (.var 12) (markedAt.subst 12 (.var 13)) :=
    (safeCheck_exact _ _ _).1 (by decide)
  exact exists_least_origin 12 13 markedAt (by decide) (by decide) hren hback rfl

#print axioms marked_rail_has_origin
#print axioms exists_least_origin
#print axioms noOrigin_noRows
end TMLibPA.LeastOrigin
