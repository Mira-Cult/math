import FiniteOrderAnalysis.Internal.ApertureDiagramBinders

/-! Comprehension at an arbitrary admitted sort and extensional
substitution on definable mixed tests. -/
namespace Aperture.Names.Mixed
open Z3Source Z3Source.Diagram
variable {k : Nat} {M : Henkin k} {s : SortTy} {x y : Ob s} {P : Ob s → Prop}

abbrev Test (M : Henkin k) (s : SortTy) (P : Ob s → Prop) :=
  Form M (ext s base) (fun p => P p.1)

theorem Test.witness (d : Test M s P) :
    ∃ a : Fm, Shape k a ∧ ∀ t, M.truth (a.subst s 0 (termOf s t)) ↔ P t := by
  obtain ⟨a,b,h⟩ := d
  refine ⟨a,b,fun t => ?_⟩
  have l := h (t,())
  rw [openAt,base,Assign.up_embed,Ren.id_up,Assign.fm_embed,Ren.id_fm] at l
  exact l

theorem Test.subst (b : s.level < k) (d : Test M s P) (e : Same M s x y) (h : P x) :
    P y := by
  obtain ⟨a,w,u⟩ := d.witness
  have v : Shape k (.and (.eq s (termOf s x) (termOf s y)) (.all s a)) :=
    ⟨⟨b,quoted _ _,quoted _ _⟩,b,w⟩
  obtain ⟨_,l,t⟩ := v.ready
  simp only [Fm.wf,Bool.and_eq_true] at t
  exact (u _).mp ((M.laws l).change t.2.1 t.1.1.2 t.1.2 t.2.2 e ((u _).mpr h))

theorem Same.refl (b : s.level < k) (x : Ob s) : Same M s x x := by
  have v : Shape k (.eq s (termOf s x) (termOf s x)) := ⟨b,quoted _ _,quoted _ _⟩
  obtain ⟨_,l,t⟩ := v.ready
  simp only [Fm.wf,Bool.and_eq_true] at t
  exact (M.laws l).eqR t.1.1 t.2

theorem Same.symm (b : s.level < k) (e : Same M s x y) : Same M s y x :=
  Test.subst (P := fun t => Same M s t x) b
    (Form.eq M b (.fresh _ _) (.old (.fixed _ x))) e (Same.refl b x)

theorem Same.trans {z : Ob s} (b : s.level < k) (e : Same M s x y) (h : Same M s y z) :
    Same M s x z :=
  Test.subst (P := fun t => Same M s x t) b
    (Form.eq M b (.old (.fixed _ x)) (.fresh _ _)) h e

theorem Member.change {A : Nat} (b : s.level+1 < k) (e : Same M s x y)
    (h : Member M s x A) : Member M s y A :=
  Test.subst (P := fun t => Member M s t A) (Nat.lt_of_succ_lt b)
    (Form.mem M b (.fresh _ _) (.old (.fixed (.set s) A))) e h

theorem Member.replace {A B : Nat} (b : s.level+1 < k) (e : Same M (.set s) A B)
    (h : Member M s x A) : Member M s x B :=
  Test.subst (s := .set s) (P := fun t => Member M s x t) b
    (Form.mem M b (.old (.fixed _ x)) (.fresh _ _)) e h

theorem everyOb {a : Fm} {F : Ob s → Prop}
    (h : ∀ x, Says M (a.subst s 0 (termOf s x)) (F x)) :
    Says M (.all s a) (∀ x, F x) := by
  rintro ⟨_,l,t⟩
  simp only [Fm.wf,Bool.and_eq_true] at t
  rw [M.forallLaw l t.1 t.2]
  constructor
  · exact fun u x => (h x (opened l t.1 t.2 (quoted _ _))).mp (u _ (quoted _ _))
  · intro u w e
    obtain ⟨x,rfl⟩ := unpack e
    exact (h x (opened l t.1 t.2 e)).mpr (u x)

theorem saysIff {p q : Prop} {a b : Fm} (u : Says M a p) (v : Says M b q) :
    Says M (.iff a b) (p ↔ q) := by
  intro d
  unfold Fm.iff
  rw [Says.conj (Says.arr u v) (Says.arr v u) d]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem apart (s : SortTy) : s ≠ .set s := by
  intro h
  have v := congrArg SortTy.level h
  simp [SortTy.level] at v

theorem substituteMem (t : Ob s) (i : Nat) :
    (Fm.mem s (Tm.var0 s) (.setVar s i)).subst s 0 (termOf s t) =
      Fm.mem s (termOf s t) (.setVar s i) := by
  simp only [Fm.subst,Tm.subst,ite_eq_right (apart s)]
  cases s <;> simp [Tm.var0,termOf,NumTm.subst]

theorem applySpec (a : Fm) (s : SortTy) (i : Nat) :
    (specFormula s a).subst (.set s) 0 (.setVar s i) =
      .all s (.iff (.mem s (Tm.var0 s) (.setVar s i)) a) := by
  have h : Tm.subst (.set s) 0 (.setVar s i) (Tm.var0 s) = Tm.var0 s := by
    rw [← Assign.tm_pick (show (Tm.setVar s i).ty = .set s from rfl)]
    cases s <;> simp [Tm.var0,Assign.tm,Assign.num,Assign.pick,Ne.symm (apart _)]
  simp only [specFormula,Fm.iff,Fm.subst,under,ite_eq_right (Ne.symm (apart s)),Tm.lift,
    ite_eq_right (show ¬ (s = .set s ∧ 0 ≤ i) from fun p => apart s p.1),h,
    Assign.cancel (show (Tm.setVar s i).ty = .set s from rfl)]
  simp [Tm.subst]

theorem Test.comprehension (b : s.level+1 < k) (d : Test M s P) :
    ∃ G : Nat, ∀ t, Member M s t G ↔ P t := by
  obtain ⟨a,w,h⟩ := d.witness
  obtain ⟨c,l,t⟩ := (Shape.ready (x := .all s a) (k := k) ⟨Nat.lt_of_succ_lt b,w⟩)
  simp only [Fm.wf,Bool.and_eq_true] at t
  have e : c.allows (.set s) = true := by
    simp only [Ctx.allows,SortTy.level,l,decide_eq_true_eq]; exact b
  have ok := specFits e t.2
  obtain ⟨z,r,u⟩ := (M.existsLaw l e ok).mp ((M.laws l).comp e t.2)
  obtain ⟨i,rfl⟩ := unpack r
  have sz := opened l e ok r
  change Ready k ((specFormula s a).subst (.set s) 0 (.setVar s i)) at sz
  change M.truth ((specFormula s a).subst (.set s) 0 (.setVar s i)) at u
  rw [applySpec] at sz u
  refine ⟨i,?_⟩
  refine (everyOb (F := fun z => Member M s z i ↔ P z) ?_ sz).mp u
  intro z
  change Says M (.iff ((Fm.mem s (Tm.var0 s) (.setVar s i)).subst s 0 (termOf s z))
    (a.subst s 0 (termOf s z))) _
  rw [substituteMem]
  exact saysIff (Says.same _) (fun _ => h z)

theorem applyExt (s : SortTy) (i j : Nat) :
    ((Fm.imp
      (.all s (.iff (.mem s (Tm.var0 s) (.setVar s 1))
                     (.mem s (Tm.var0 s) (.setVar s 0))))
      (.eq (.set s) (.setVar s 1) (.setVar s 0))).subst
        (.set s) 1 (.setVar s (i+1))).subst (.set s) 0 (.setVar s j) =
    .imp (.all s (.iff (.mem s (Tm.var0 s) (.setVar s i))
                        (.mem s (Tm.var0 s) (.setVar s j))))
         (.eq (.set s) (.setVar s i) (.setVar s j)) := by
  have h (p q) : Tm.subst (.set s) p (.setVar s q) (Tm.var0 s) = Tm.var0 s := by
    cases s <;> simp [Tm.var0,Tm.subst,Ne.symm (apart _)]
  simp only [Fm.iff,Fm.subst,under,Tm.lift,apart s,Ne.symm (apart s),false_and,ite_false,h]
  simp [Tm.subst]

theorem sameSets (M : Henkin k) (b : s.level+1 < k) :
    ∀ i j : Nat, (∀ t, Member M s t i ↔ Member M s t j) → Same M (.set s) i j := by
  have l : (Ctx.empty k).length = k := by simp [Ctx.empty]
  have t : (Ctx.empty k).allows (.set s) = true := by
    simp only [Ctx.allows,l,SortTy.level,decide_eq_true_eq]; exact b
  have h : Says M (extFormula s)
      (∀ i j : Nat, (∀ t, Member M s t i ↔ Member M s t j) → Same M (.set s) i j) := by
    apply Says.everySet
    intro i
    apply Says.everySet
    intro j
    simp only [under,Tm.lift,Nat.zero_le,and_self,ite_true]
    change Says M (((Fm.imp
      (.all s (.iff (.mem s (Tm.var0 s) (.setVar s 1))
                     (.mem s (Tm.var0 s) (.setVar s 0))))
      (.eq (.set s) (.setVar s 1) (.setVar s 0))).subst
        (.set s) 1 (.setVar s (i+1))).subst (.set s) 0 (.setVar s j)) _
    rw [applyExt]
    apply Says.arr
    · apply everyOb
      intro z
      change Says M (.iff ((Fm.mem s (Tm.var0 s) (.setVar s i)).subst s 0 (termOf s z))
        ((Fm.mem s (Tm.var0 s) (.setVar s j)).subst s 0 (termOf s z))) _
      rw [substituteMem,substituteMem]
      exact saysIff (Says.same _) (Says.same _)
    · exact .same _
  exact (h ⟨_,l,extFits t⟩).mp ((M.laws l).ext t)

end Aperture.Names.Mixed

