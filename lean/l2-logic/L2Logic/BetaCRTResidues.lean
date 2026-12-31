import L2Logic.BetaCongruence
import L2Logic.FreshExists

/-! Actual residue availability for extension of a finite beta history.
Old values are bounded by the old dividend; the appended value is
prescribed explicitly. The larger modulus is above both. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.Spec.TraceEncoding PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}
local infixl:65 " +ₜ " => Term.add
local infixl:70 " *ₜ " => Term.mul

theorem withBetaValue {b c i : Term} {goal : L2.Form}
    (hb : 11∉b.vars) (hc : 11∉c.vars) (hi : 11∉i.vars) (avoid : List Nat)
    (branch : ∀ v, v≠11 → v∉avoid → D T (Γ++[betaL2 b c i (.var v)]) goal) : D T Γ goal := by
  let avoid':=Γ.flatMap L2.Form.freeNumVars ++ goal.freeNumVars ++ avoid
  obtain ⟨v,hv,_,_,_,hf,d⟩:=betaTotalityAvoid (T:=T) b c i avoid' hb hc hi
  have ex : D T Γ (.ex0 v (betaL2 b c i (.var v))) := lift d
  apply ex0Elim ex (branch v hv (fun h=>hf (by simp [avoid',h])))
  · intro f hm h
    have e : v∈Γ.flatMap L2.Form.freeNumVars:=List.mem_flatMap.mpr ⟨f,hm,h⟩
    exact hf (by simp [avoid',e])
  · intro h; exact hf (by simp [avoid',h])

theorem betaValueLt {b c i v C : Term} (hb : 11∉b.vars) (hc : 11∉c.vars) (hi : 11∉i.vars)
    (hv : 11∉v.vars) (freshΓ : ∀ f∈Γ,11∉f.freeNumVars)
    (proof : D T Γ (betaL2 b c i v)) (lt : D T Γ (.lt b C)) : D T Γ (.lt v C) := by
  apply withBetaDiv hb hc hi hv freshΓ proof
  intro q _ _
  let m:=Term.succ (betaProduct c i)
  let Δ:=Γ++[divBody b m (.var q) v]
  let H:=under T Δ
  have d : D T Δ (divBody b m (.var q) v):=hyp (by simp [Δ])
  have eq : D T Δ (.eq b (Term.var q *ₜ m +ₜ v)):=H.mp (H.and_left _ _) d
  have h : D T Δ (.lt b C):=weaken lt (fun f hf=>List.mem_append_left _ hf)
  exact ltAddElimRight (mp (ltRwLeft C eq) h)

theorem modAbove (C i : Term) : D T Γ (.lt C (betaMod C i)) := by
  have eq : D T Γ (.eq (betaMod C i) (.succ (C +ₜ i *ₜ C))) :=
    Polynomial.ring (.num 1 +ₜ (.var 0 +ₜ .num 1) *ₜ .var 1)
      (.succ (.var 1 +ₜ .var 0 *ₜ .var 1)) (fun |0=>i |_=>C) (by decide)
  exact mp (ltRwRight C (eqSymm eq)) (lift (ltAddSucc C (i *ₜ C)))

def residue (b c n w i r : Term) : L2.Form :=
  .or (.and (.lt i n) (betaL2 b c i r)) (.and (.eq i n) (.eq r w))

theorem betaSubstValue (b c i : Term) (x : Nat) (r : Term) (hx : x≠11)
    (h : x∉b.vars ∧ x∉c.vars ∧ x∉i.vars) :
    (betaL2 b c i (.var x)).subst0 x r=betaL2 b c i r := by
  rw [betaL2,betaL2,← L2Logic.ofPA_subst0]
  simp [betaForm,PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.bEx,PALogic.Spec.PA.Form.ex,
    PALogic.Spec.PA.Form.subst,Term.subst,term_subst_of_not_mem b x r h.1,
    term_subst_of_not_mem c x r h.2.1,term_subst_of_not_mem i x r h.2.2,Ne.symm hx,Term.num]

theorem residueIntro {j : Nat} {b c n w i C r : Term}
    (j11 : j≠11) (hj : j∉b.vars ∧ j∉c.vars ∧ j∉n.vars ∧ j∉w.vars ∧ j∉i.vars ∧ j∉C.vars)
    (r11 : 11∉r.vars)
    (d : D T Γ (.and (residue b c n w i r) (.lt r (betaMod C i)))) :
    D T Γ (.ex0 j (.and (residue b c n w i (.var j)) (.lt (.var j) (betaMod C i)))) := by
  have safe : SafeSubst0 j r (betaL2 b c i (.var j)) := by
    rw [betaL2,L2Logic.ofPA_safeSubst0]
    simp [betaForm,PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.bEx,PALogic.Spec.PA.Form.ex,
      PALogic.Spec.PA.SafeSubst,r11]
  have eq : (.and (residue b c n w i (.var j)) (.lt (.var j) (betaMod C i)) : L2.Form).subst0 j r =
      .and (residue b c n w i r) (.lt r (betaMod C i)) := by
    simp [residue,L2.Form.and,L2.Form.or,L2.Form.subst0,Term.subst,term_subst_of_not_mem n j r hj.2.2.1,
      term_subst_of_not_mem w j r hj.2.2.2.1,term_subst_of_not_mem i j r hj.2.2.2.2.1,
      term_subst_of_not_mem C j r hj.2.2.2.2.2,betaSubstValue b c i j r j11 ⟨hj.1,hj.2.1,hj.2.2.2.2.1⟩,
      betaMod,betaProduct,Term.num]
  apply ex0Intro (s:=r)
  · simp [residue,L2.Form.and,L2.Form.or,SafeSubst0,safe]
  · rwa [eq]

theorem residueAvailable {j : Nat} {b c n w i C : Term}
    (j11 : j≠11) (hj : j∉b.vars ∧ j∉c.vars ∧ j∉n.vars ∧ j∉w.vars ∧ j∉i.vars ∧ j∉C.vars)
    (hb : 11∉b.vars) (hc : 11∉c.vars) (hi : 11∉i.vars) (hn : 11∉n.vars) (hw : 11∉w.vars)
    (freshΓ : ∀ f∈Γ,11∉f.freeNumVars)
    (bigB : D T Γ (.lt b C)) (bigW : D T Γ (.lt w C))
    (h : D T Γ (.lt i (.succ n))) :
    D T Γ (.ex0 j (.and (residue b c n w i (.var j)) (.lt (.var j) (betaMod C i)))) := by
  let goal:=L2.Form.ex0 j (.and (residue b c n w i (.var j)) (.lt (.var j) (betaMod C i)))
  let H:=under T Γ
  have cases : D T Γ (.or (.lt i n) (.eq i n)) := H.mp (H.iff_mp (lift (.ax (.ltSucc i n)))) h
  have old : D T Γ (.imp (.lt i n) goal) := by
    apply introImp
    let Δ:=Γ++[.lt i n]
    have fr : ∀ f∈Δ,11∉f.freeNumVars := by
      intro f hf
      rcases List.mem_append.mp hf with h|h
      · exact freshΓ f h
      · have e : f=.lt i n:=by simpa using h
        subst f
        -- n's 11-occurrence matters only for this branch hypothesis.
        -- It is supplied below through an amended guard.
        simp [L2.Form.freeNumVars,hi,hn]
    apply withBetaValue hb hc hi [j]
    intro r hr11 _
    let D':=Δ++[betaL2 b c i (.var r)]
    let K:=under T D'
    have bproof : D T D' (betaL2 b c i (.var r)):=hyp (by simp [D'])
    have fi : ∀ f∈D',11∉f.freeNumVars := by
      intro f hf
      rcases List.mem_append.mp hf with h|h
      · exact fr f h
      · have e : f=betaL2 b c i (.var r):=by simpa using h
        subst f; exact betaFresh11 _ _ _ _ hb hc hi (by simp [Term.vars,Ne.symm hr11])
    have rC := betaValueLt hb hc hi (by simp [Term.vars,Ne.symm hr11]) fi bproof
      (weaken bigB (by intro f hf; exact List.mem_append_left _ (List.mem_append_left _ hf)))
    have oldRes : D T D' (residue b c n w i (.var r)) :=
      K.or_inl (K.and_intro (hyp (by simp [D',Δ])) bproof)
    exact residueIntro j11 hj (by simp [Term.vars,Ne.symm hr11]) (K.and_intro oldRes (ltTrans rC (modAbove C i)))
  have new : D T Γ (.imp (.eq i n) goal) := by
    apply introImp
    let Δ:=Γ++[.eq i n]
    let K:=under T Δ
    have newRes : D T Δ (residue b c n w i w) :=
      K.or_inr (K.and_intro (hyp (by simp [Δ])) (eqRefl w))
    exact residueIntro j11 hj hw (K.and_intro newRes (ltTrans
      (weaken bigW (fun f hf=>List.mem_append_left _ hf)) (modAbove C i)))
  exact H.mp (H.or_elim old new) cases

#print axioms residueAvailable
end L2Logic.ACA0.Context
