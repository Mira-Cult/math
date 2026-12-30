import ArithmeticSemantics.Diagram.Instances

import ArithmeticSemantics.Diagram.Audited

import ArithmeticSemantics.Diagram.Ready

/-! Realize the multi-table interface by pulling one diagram along
all term assignments. No witness is presumed to be a variable. -/
namespace Z3Source.Diagram.Assign

variable {k : Nat} {M : Henkin k} {c d : Ctx} {s : SortTy} {r : Map} {u : Tm} {x : Fm}

def Attached (M : Henkin k) (c : Ctx) (V : Fm → Prop) :=
  ∃ d r, d.length = k ∧ Sound c d r ∧ V = fun x => M.truth (fm r x)

theorem Sound.opened (h : Sound c d r) (a : c.allows s = true) (e : u.ty = s)
    (l : d.length = k) :
    Attached M (c.push s) (fun x => M.truth ((fm (up r s) x).subst s 0 u)) := by
  obtain ⟨n,t⟩ := largeTerm ((Ren.ok h.1 _).symm.trans a) e
  have go := (larger d n).upward s
  refine ⟨large d n,comp (pick 0 u) (up r s),(larger d n).1.symm.trans l,
    ⟨(h.upward s).1.trans (go.1.trans (Ctx.push_length _ _)),?_⟩,?_⟩
  · intro i g j f
    have v := go.tmOK ((h.upward s).2 _ g _ f)
    rw [Ren.id_up,Ren.id_tm] at v
    rw [tm_comp,tm_pick e]
    exact sub_tm v t (Nat.zero_le _)
  · funext X; rw [fm_comp,fm_pick e]

theorem compatible (M : Henkin k) (c : Ctx) (r : Map) (e : u.ty = s) :
    Agrees c s (fun x => M.truth (fm r x))
      (fun x => M.truth ((fm (up r s) x).subst s 0 u)) := by
  intro x _
  simp only [fm_lift,cancel e]

def family (M : Henkin k) : Model k where
  state := Attached M
  ceiling := by
    rintro c _ ⟨_,_,l,h,_⟩
    exact h.1.trans l
  laws := by
    rintro c _ ⟨_,_,l,h,rfl⟩
    exact pull (M.laws l) h
  witness := by
    rintro c _ s x ⟨d,r,l,h,rfl⟩ a b y
    obtain ⟨u,e,v⟩ := (M.existsLaw l ((Ren.ok h.1 _).symm.trans a)
      ((h.upward s).fmOK b)).mp y
    exact ⟨_,h.opened a e l,compatible M c r e,v⟩
  challenge := by
    rintro c _ s x ⟨d,r,l,h,rfl⟩ a b y
    have g := mt (M.forallLaw l ((Ren.ok h.1 _).symm.trans a)
      ((h.upward s).fmOK b)).mpr y
    obtain ⟨u,q⟩ := Classical.not_forall.mp g
    obtain ⟨e,v⟩ := Classical.not_forall.mp q
    exact ⟨_,h.opened a e l,compatible M c r e,v⟩

theorem current (M : Henkin k) (l : c.length = k) :
    (family M).state c M.truth := by
  refine ⟨c,embed Ren.idMap,l,⟨rfl,?_⟩,?_⟩
  · intro s a i b; rw [tm_embed,Ren.id_tm]; exact varFits a b
  · funext X; rw [fm_embed,Ren.id_fm]

end Z3Source.Diagram.Assign
namespace Z3Source.Diagram
variable {k : Nat} {x : Fm} {p : Pf} {c : Ctx}

theorem justified (M : Henkin k) (l : c.length = k)
    (w : x.wf c = true) (e : infer c p = some ⟨[],[x]⟩) : M.truth x := by
  apply Classical.byContradiction
  intro a
  exact audit (Assign.family M) e M.truth (Assign.current M l) All.nil
    (All.cons ⟨w,a⟩ All.nil)

theorem iffHenkin (w : x.wf (Ctx.empty k) = true) :
    (∃ p : Pf, infer (Ctx.empty k) p = some ⟨[],[x]⟩) ↔ (∀ M : Henkin k, M.truth x) := by
  refine ⟨?_,henkin w⟩
  rintro ⟨p,e⟩ M
  exact justified M (by simp [Ctx.empty]) w e

#print axioms justified
#print axioms iffHenkin
end Z3Source.Diagram

