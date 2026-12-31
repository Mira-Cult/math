import PRAL2BridgeMathlib436.LiteralFormulaScopeChild

/-! Literal scope invariance of implication and negation via the
strictly-smaller formula induction hypotheses. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def scopeNext (tag : Nat) (right : Bool) : PR 5 :=
  if tag=4 then scopeBodyCode else if right then scopeRight else scopeLeft

theorem scopeNextGuard (tag : Nat) (ht:tag=3∨tag=4) (right : Bool) (ts : Fin 5→Term)
    (ok:D T Γ (graph scopeMain ts (.num 1))) (te:D T Γ (graph (formTagTest scopeP tag) ts (.num 1))) :
    D T Γ (graph (scopeGuard (scopeNext tag right) scopeA scopeB scopeC scopeD) ts (.num 1)) := by
  apply graphFromModelPredicateImp2 _ _ _ ?_ ts ok te
  intro M _ _ xs hh dt
  apply (scopeGuardIff _ _ _ _ _ xs).mpr
  have s:=scopeMainRead xs hh
  have t:=scopeTagRead tag xs dt
  rcases ht with rfl|rfl
  · cases right
    · simp only [scopeNext,show (3:Nat)≠4 from by decide,ite_false,Bool.false_eq_true,scopeLeft,formLeft,formBody,oneE,scopeP,scopeA,scopeB,scopeC,scopeD,Equations.proj]
      exact scopeImpLeft _ _ _ _ _ s t
    · simp only [scopeNext,show (3:Nat)≠4 from by decide,ite_false,ite_true,scopeRight,formRight,formBody,oneE,scopeP,scopeA,scopeB,scopeC,scopeD,Equations.proj]
      exact scopeImpRight _ _ _ _ _ s t
  · simp only [scopeNext,ite_true,scopeBodyCode,formBody,oneE,scopeP,scopeA,scopeB,scopeC,scopeD,Equations.proj]
    exact scopeNeg _ _ _ _ _ s t

theorem scopeNextLess (tag : Nat) (ht:tag=3∨tag=4) (right : Bool) :
    ∀ (M : Type) [Ops M] [Model M],∀ xs : Fin 5→M,
      eval (formTagTest scopeP tag) xs=O → eval (scopeNext tag right) xs<ₚeval scopeP xs := by
  intro M _ _ xs dt
  have t:=scopeTagRead tag xs dt
  rcases ht with rfl|rfl
  · have eq:xs 4=codeTwoM 3 (F (G (xs 4))) (G (G (xs 4))):=by unfold codeTwoM;rw [decodePair,←t,decodePair]
    cases right
    · simp only [scopeNext,show (3:Nat)≠4 from by decide,ite_false,Bool.false_eq_true,scopeLeft,formLeft,formBody,oneE,scopeP,Equations.proj]
      change F (G (xs 4))<ₚxs 4
      conv_rhs=>rw [eq]
      exact codeTwoLeftSmall 3 (by decide) _ _
    · simp only [scopeNext,show (3:Nat)≠4 from by decide,ite_false,ite_true,scopeRight,formRight,formBody,oneE,scopeP,Equations.proj]
      change G (G (xs 4))<ₚxs 4
      conv_rhs=>rw [eq]
      exact codeTwoRightSmall 3 (by decide) _ _
  · have eq:xs 4=codeOneM 4 (G (xs 4)):=by unfold codeOneM;rw [←t,decodePair]
    simp only [scopeNext,ite_true,scopeBodyCode,formBody,oneE,scopeP,Equations.proj]
    change G (xs 4)<ₚxs 4
    conv_rhs=>rw [eq]
    exact codeOneSmall 4 (by decide) _

theorem scopeGuardValid {k : Nat} (p a b c d : PR k) (ts : Fin k→Term)
    (ok:D T Γ (graph (scopeGuard p a b c d) ts (.num 1))) : D T Γ ((formValid p).compile ts) := by
  apply graphFromModelPredicateImp _ _ ?_ ts ok
  intro M _ _ xs hh
  exact (formValidModel _ _).mpr ((scopeGuardIff _ _ _ _ _ xs).mp hh).1

theorem scopeNextIff (S x y : Nat) (xy:x≠y) (tag : Nat) (ht:tag=3∨tag=4) (right : Bool)
    (pref : D T Γ (indPrefix x y ((scopePredicate S).compile (scopeOne (.var x)))))
    (a b c d : Term)
    (ok:D T Γ (graph scopeMain (scopeArgs (.var y) a b c d) (.num 1)))
    (te:D T Γ (graph (formTagTest scopeP tag) (scopeArgs (.var y) a b c d) (.num 1))) :
    D T Γ ((satCode S (scopeNext tag right) scopeA scopeB).compile (scopeArgs (.var y) a b c d)) ↔
      D T Γ ((satCode S (scopeNext tag right) scopeC scopeD).compile (scopeArgs (.var y) a b c d)) :=
  scopeChildFromPrefix S x y xy pref (scopeNext tag right) scopeA scopeB scopeC scopeD scopeP
    (scopeArgs (.var y) a b c d) (eqRefl _) (formTagTest scopeP tag) te (scopeNextLess tag ht right) (scopeNextGuard tag ht right _ ok te)

theorem scopeImpForward {R S : Nat} (h:InstanceRules T Γ R S) (x y : Nat) (xy:x≠y)
    (pref:D T Γ (indPrefix x y ((scopePredicate S).compile (scopeOne (.var x)))))
    (a b c d : Term) (ok:D T Γ (graph scopeMain (scopeArgs (.var y) a b c d) (.num 1)))
    (te:D T Γ (graph (formTagTest scopeP 3) (scopeArgs (.var y) a b c d) (.num 1)))
    (input:D T Γ (satAt S (.var y) a b)) : D T Γ (satAt S (.var y) c d) := by
  let ts:=scopeArgs (.var y) a b c d
  let l:=scopeLeft;let r:=scopeRight
  have gl : D T Γ (graph (scopeGuard l scopeA scopeB scopeC scopeD) ts (.num 1)):=scopeNextGuard 3 (Or.inl rfl) false ts ok te
  have gr : D T Γ (graph (scopeGuard r scopeA scopeB scopeC scopeD) ts (.num 1)):=scopeNextGuard 3 (Or.inl rfl) true ts ok te
  have vl:=scopeGuardValid l scopeA scopeB scopeC scopeD ts gl
  have vr:=scopeGuardValid r scopeA scopeB scopeC scopeD ts gr
  have cv:=scopeCode2Value 3 (.var y) a b c d te
  apply (satValue S (code2 3 l r) scopeC scopeD ts (.var y) c d cv (eqRefl _) (eqRefl _)).mp
  apply computedImpIntro h l r scopeC scopeD ts vl vr
  apply introImp
  let Δ:=Γ++[(satCode S l scopeC scopeD).compile ts]
  have ext : ∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have li:=scopeNextIff S x y xy 3 (Or.inl rfl) false (weaken pref ext) a b c d (weaken ok ext) (weaken te ext)
  have ri:=scopeNextIff S x y xy 3 (Or.inl rfl) true (weaken pref ext) a b c d (weaken ok ext) (weaken te ext)
  have cv':=weaken cv ext
  have imp: D T Δ ((satCode S (code2 3 l r) scopeA scopeB).compile ts) :=
    (satValue S (code2 3 l r) scopeA scopeB ts (.var y) a b cv' (eqRefl _) (eqRefl _)).mpr (weaken input ext)
  have ant : D T Δ ((satCode S l scopeA scopeB).compile ts):=li.mpr (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
  exact ri.mp (computedMP (h.weaken ext) l r scopeA scopeB ts (weaken vl ext) (weaken vr ext) imp ant)

theorem scopeImpBackward {R S : Nat} (h:InstanceRules T Γ R S) (x y : Nat) (xy:x≠y)
    (pref:D T Γ (indPrefix x y ((scopePredicate S).compile (scopeOne (.var x)))))
    (a b c d : Term) (ok:D T Γ (graph scopeMain (scopeArgs (.var y) a b c d) (.num 1)))
    (te:D T Γ (graph (formTagTest scopeP 3) (scopeArgs (.var y) a b c d) (.num 1)))
    (input:D T Γ (satAt S (.var y) c d)) : D T Γ (satAt S (.var y) a b) := by
  let ts:=scopeArgs (.var y) a b c d
  let l:=scopeLeft;let r:=scopeRight
  have gl : D T Γ (graph (scopeGuard l scopeA scopeB scopeC scopeD) ts (.num 1)):=scopeNextGuard 3 (Or.inl rfl) false ts ok te
  have gr : D T Γ (graph (scopeGuard r scopeA scopeB scopeC scopeD) ts (.num 1)):=scopeNextGuard 3 (Or.inl rfl) true ts ok te
  have vl:=scopeGuardValid l scopeA scopeB scopeC scopeD ts gl
  have vr:=scopeGuardValid r scopeA scopeB scopeC scopeD ts gr
  have cv:=scopeCode2Value 3 (.var y) a b c d te
  apply (satValue S (code2 3 l r) scopeA scopeB ts (.var y) a b cv (eqRefl _) (eqRefl _)).mp
  apply computedImpIntro h l r scopeA scopeB ts vl vr
  apply introImp
  let Δ:=Γ++[(satCode S l scopeA scopeB).compile ts]
  have ext : ∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have li:=scopeNextIff S x y xy 3 (Or.inl rfl) false (weaken pref ext) a b c d (weaken ok ext) (weaken te ext)
  have ri:=scopeNextIff S x y xy 3 (Or.inl rfl) true (weaken pref ext) a b c d (weaken ok ext) (weaken te ext)
  have imp: D T Δ ((satCode S (code2 3 l r) scopeC scopeD).compile ts) :=
    (satValue S (code2 3 l r) scopeC scopeD ts (.var y) c d (weaken cv ext) (eqRefl _) (eqRefl _)).mpr (weaken input ext)
  have ant : D T Δ ((satCode S l scopeC scopeD).compile ts):=li.mp (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
  exact ri.mpr (computedMP (h.weaken ext) l r scopeC scopeD ts (weaken vl ext) (weaken vr ext) imp ant)

theorem scopeNegTruth {R S : Nat} (h:InstanceRules T Γ R S) (x y : Nat) (xy:x≠y)
    (pref:D T Γ (indPrefix x y ((scopePredicate S).compile (scopeOne (.var x)))))
    (a b c d : Term) (ok:D T Γ (graph scopeMain (scopeArgs (.var y) a b c d) (.num 1)))
    (te:D T Γ (graph (formTagTest scopeP 4) (scopeArgs (.var y) a b c d) (.num 1))) :
    D T Γ (satAt S (.var y) a b) ↔ D T Γ (satAt S (.var y) c d) := by
  let ts:=scopeArgs (.var y) a b c d
  let p:=scopeBodyCode
  have gd : D T Γ (graph (scopeGuard p scopeA scopeB scopeC scopeD) ts (.num 1)):=scopeNextGuard 4 (Or.inr rfl) false ts ok te
  have vp:=scopeGuardValid p scopeA scopeB scopeC scopeD ts gd
  have cv:=scopeCode1Value 4 (.var y) a b c d te
  have l:=satValue S (code1 4 p) scopeA scopeB ts (.var y) a b cv (eqRefl _) (eqRefl _)
  have r:=satValue S (code1 4 p) scopeC scopeD ts (.var y) c d cv (eqRefl _) (eqRefl _)
  have nl:=computedNeg h p scopeA scopeB ts vp
  have nr:=computedNeg h p scopeC scopeD ts vp
  let L:=(satCode S p scopeA scopeB).compile ts
  let R':=(satCode S p scopeC scopeD).compile ts
  have LR : D T Γ (.imp L R') := by
    apply introImp
    let Δ:=Γ++[L]
    have ext : ∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    exact (scopeNextIff S x y xy 4 (Or.inr rfl) false (weaken pref ext) a b c d (weaken ok ext) (weaken te ext)).mp (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
  have RL : D T Γ (.imp R' L) := by
    apply introImp
    let Δ:=Γ++[R']
    have ext : ∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    exact (scopeNextIff S x y xy 4 (Or.inr rfl) false (weaken pref ext) a b c d (weaken ok ext) (weaken te ext)).mpr (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
  let H:=under T Γ
  exact ⟨fun q=>r.mp (nr.mpr (H.mp (H.contrapos RL) (nl.mp (l.mpr q)))),
    fun q=>l.mp (nl.mpr (H.mp (H.contrapos LR) (nr.mp (r.mpr q))))⟩

#print axioms scopeNegTruth
#print axioms scopeImpForward
#print axioms scopeImpBackward
end L2Logic.CodedOmega.Literal.L2Transfer
