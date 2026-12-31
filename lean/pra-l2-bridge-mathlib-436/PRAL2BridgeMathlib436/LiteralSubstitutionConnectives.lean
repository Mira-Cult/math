import PRAL2BridgeMathlib436.LiteralSubstitutionAtomic

/-! The literal implication and negation cases of actual formula
substitution, using strict-smaller-code induction. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem subNextGuard (num : Bool) (tag : Nat) (ht:tag=3∨tag=4) (right : Bool) (ts : Fin 5→Term)
    (gg:D T Γ (graph (subTagGuard num tag) ts (.num 1))) :
    D T Γ (graph (subGuard num (scopeNext tag right) subX subT) ts (.num 1)) := by
  apply graphFromModelPredicateImp _ _ ?_ ts gg
  intro M _ _ xs hh
  apply (subGuardIff num _ _ _ xs).mpr
  obtain ⟨s,t⟩:=subTagGuardRead num tag xs hh
  rcases ht with rfl|rfl
  · have e:xs 4=codeTwoM 3 (F (G (xs 4))) (G (G (xs 4))):=by unfold codeTwoM;rw [decodePair,←t,decodePair]
    have s':subSafeInputs num (codeTwoM 3 (F (G (xs 4))) (G (G (xs 4)))) (xs 3) (xs 2):=e ▸ s
    cases right
    · simp only [scopeNext,show (3:Nat)≠4 from by decide,ite_false,Bool.false_eq_true,scopeLeft,formLeft,formBody,oneE,scopeP,subX,subT,Equations.proj]
      exact subSafeImpLeft num _ _ _ _ s'
    · simp only [scopeNext,show (3:Nat)≠4 from by decide,ite_false,ite_true,scopeRight,formRight,formBody,oneE,scopeP,subX,subT,Equations.proj]
      exact subSafeImpRight num _ _ _ _ s'
  · have e:xs 4=codeOneM 4 (G (xs 4)):=by unfold codeOneM;rw [←t,decodePair]
    simp only [scopeNext,ite_true,scopeBodyCode,formBody,oneE,scopeP,subX,subT,Equations.proj]
    exact subSafeNeg num _ _ _ (e ▸ s)

theorem subGuardValid {m : Nat} (num : Bool) (p x t : PR m) (ts : Fin m→Term)
    (gg:D T Γ (graph (subGuard num p x t) ts (.num 1))) :
    D T Γ ((formValid p).compile ts) ∧ D T Γ ((formValid (subResult num p x t)).compile ts) := by
  constructor
  · apply graphFromModelPredicateImp _ _ ?_ ts gg
    intro M _ _ xs hh
    exact (formValidModel _ _).mpr ((subGuardIff num p x t xs).mp hh).1
  · apply graphFromModelPredicateImp _ _ ?_ ts gg
    intro M _ _ xs hh
    apply (formValidModel _ _).mpr
    rw [subResultModel]
    have g:=(subGuardIff num p x t xs).mp hh
    exact subFormulaValid num _ _ _ g.1 g.2.1

theorem subNextIff (S : Nat) (num : Bool) (X Y : Nat) (xy:X≠Y) (tag : Nat) (ht:tag=3∨tag=4) (right : Bool)
    (pref:D T Γ (indPrefix X Y ((subPredicate S num).compile (scopeOne (.var X)))))
    (x t a b : Term) (ok:D T Γ (graph (subGuard num subP subX subT) (subArgs (.var Y) x t a b) (.num 1)))
    (te:D T Γ (graph (formTagTest subP tag) (subArgs (.var Y) x t a b) (.num 1))) :
    D T Γ ((satCode S (subResult num (scopeNext tag right) subX subT) subA subB).compile (subArgs (.var Y) x t a b)) ↔
      D T Γ ((satCode S (scopeNext tag right) (subAProg num subX subT subA) (subBProg num subX subT subB)).compile (subArgs (.var Y) x t a b)) :=
  subChildFromPrefix S num X Y xy pref (scopeNext tag right) subX subT subA subB subP (subArgs (.var Y) x t a b)
    (eqRefl _) (formTagTest subP tag) te (scopeNextLess tag ht right)
    (subNextGuard num tag ht right _ (subTagGuardProof num tag _ ok te))

theorem subImpCodeModel {M : Type} [Ops M] [Model M] (num : Bool) (xs : Fin 5→M)
    (hh:eval (subTagGuard num 3) xs=O) :
    eval (subResult num subP subX subT) xs=
      eval (code2 3 (subResult num subLeft subX subT) (subResult num subRight subX subT)) xs := by
  have t:=(subTagGuardRead num 3 xs hh).2
  have e:xs 4=codeTwoM 3 (F (G (xs 4))) (G (G (xs 4))):=by unfold codeTwoM;rw [decodePair,←t,decodePair]
  simp only [subResultModel,code2Model,subP,subX,subT,subLeft,subRight,formLeft,formRight,formBody,oneE,Equations.proj]
  change subFormM num (xs 3) (xs 2) (xs 4)=codeTwoM 3 (subFormM num (xs 3) (xs 2) (F (G (xs 4)))) (subFormM num (xs 3) (xs 2) (G (G (xs 4))))
  conv_lhs=>rw [e]
  rw [subFormImp]

theorem subNegCodeModel {M : Type} [Ops M] [Model M] (num : Bool) (xs : Fin 5→M)
    (hh:eval (subTagGuard num 4) xs=O) :
    eval (subResult num subP subX subT) xs=eval (code1 4 (subResult num (formBody subP) subX subT)) xs := by
  have t:=(subTagGuardRead num 4 xs hh).2
  have e:xs 4=codeOneM 4 (G (xs 4)):=by unfold codeOneM;rw [←t,decodePair]
  simp only [subResultModel,code1Model,subP,subX,subT,formBody,oneE,Equations.proj]
  change subFormM num (xs 3) (xs 2) (xs 4)=codeOneM 4 (subFormM num (xs 3) (xs 2) (G (xs 4)))
  conv_lhs=>rw [e]
  rw [subFormNeg]

theorem subImpTruth {R S : Nat} (h:InstanceRules T Γ R S) (num : Bool) (X Y : Nat) (xy:X≠Y)
    (pref:D T Γ (indPrefix X Y ((subPredicate S num).compile (scopeOne (.var X)))))
    (x t a b : Term) (ok:D T Γ (graph (subGuard num subP subX subT) (subArgs (.var Y) x t a b) (.num 1)))
    (te:D T Γ (graph (formTagTest subP 3) (subArgs (.var Y) x t a b) (.num 1))) :
    D T Γ ((satCode S (subResult num subP subX subT) subA subB).compile (subArgs (.var Y) x t a b)) ↔
      D T Γ ((satCode S subP (subAProg num subX subT subA) (subBProg num subX subT subB)).compile (subArgs (.var Y) x t a b)) := by
  let ts:=subArgs (.var Y) x t a b
  let l:=subLeft;let r:=subRight
  let ls:=subResult num l subX subT;let rs:=subResult num r subX subT
  let a':=subAProg num subX subT subA;let b':=subBProg num subX subT subB
  let g:=subTagGuard num 3
  have gg:=subTagGuardProof num 3 ts ok te
  have gl:=subNextGuard num 3 (Or.inl rfl) false ts gg
  have gr:=subNextGuard num 3 (Or.inl rfl) true ts gg
  obtain ⟨vl,vls⟩:=subGuardValid num l subX subT ts gl
  obtain ⟨vr,vrs⟩:=subGuardValid num r subX subT ts gr
  have lc:=satConditionalEq S g (subResult num subP subX subT) (code2 3 ls rs) subA subB ts gg (fun _ _ _ xs=>subImpCodeModel num xs)
  have rc:=satConditionalEq S g subP (code2 3 l r) a' b' ts gg (fun _ _ _ xs e=>subCodeRead2 3 xs (subTagGuardRead num 3 xs e).2)
  constructor
  · intro q
    apply rc.mpr
    apply computedImpIntro h l r a' b' ts vl vr
    apply introImp
    let Δ:=Γ++[(satCode S l a' b').compile ts]
    have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    have il:=subNextIff S num X Y xy 3 (Or.inl rfl) false (weaken pref ext) x t a b (weaken ok ext) (weaken te ext)
    have ir:=subNextIff S num X Y xy 3 (Or.inl rfl) true (weaken pref ext) x t a b (weaken ok ext) (weaken te ext)
    have lp:=satConditionalEq S g (subResult num subP subX subT) (code2 3 ls rs) subA subB ts (weaken gg ext) (fun _ _ _ xs=>subImpCodeModel num xs)
    have ant:D T Δ ((satCode S ls subA subB).compile ts):=il.mpr (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
    exact ir.mp (computedMP (h.weaken ext) ls rs subA subB ts (weaken vls ext) (weaken vrs ext) (lp.mp (weaken q ext)) ant)
  · intro q
    apply lc.mpr
    apply computedImpIntro h ls rs subA subB ts vls vrs
    apply introImp
    let Δ:=Γ++[(satCode S ls subA subB).compile ts]
    have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    have il:=subNextIff S num X Y xy 3 (Or.inl rfl) false (weaken pref ext) x t a b (weaken ok ext) (weaken te ext)
    have ir:=subNextIff S num X Y xy 3 (Or.inl rfl) true (weaken pref ext) x t a b (weaken ok ext) (weaken te ext)
    have rp:=satConditionalEq S g subP (code2 3 l r) a' b' ts (weaken gg ext) (fun _ _ _ xs e=>subCodeRead2 3 xs (subTagGuardRead num 3 xs e).2)
    have ant:D T Δ ((satCode S l a' b').compile ts):=il.mp (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
    exact ir.mpr (computedMP (h.weaken ext) l r a' b' ts (weaken vl ext) (weaken vr ext) (rp.mp (weaken q ext)) ant)

theorem subNegTruth {R S : Nat} (h:InstanceRules T Γ R S) (num : Bool) (X Y : Nat) (xy:X≠Y)
    (pref:D T Γ (indPrefix X Y ((subPredicate S num).compile (scopeOne (.var X)))))
    (x t a b : Term) (ok:D T Γ (graph (subGuard num subP subX subT) (subArgs (.var Y) x t a b) (.num 1)))
    (te:D T Γ (graph (formTagTest subP 4) (subArgs (.var Y) x t a b) (.num 1))) :
    D T Γ ((satCode S (subResult num subP subX subT) subA subB).compile (subArgs (.var Y) x t a b)) ↔
      D T Γ ((satCode S subP (subAProg num subX subT subA) (subBProg num subX subT subB)).compile (subArgs (.var Y) x t a b)) := by
  let ts:=subArgs (.var Y) x t a b
  let p:=formBody subP
  let ps:=subResult num p subX subT
  let a':=subAProg num subX subT subA;let b':=subBProg num subX subT subB
  let g:=subTagGuard num 4
  have gg:=subTagGuardProof num 4 ts ok te
  have gd:=subNextGuard num 4 (Or.inr rfl) false ts gg
  obtain ⟨vp,vps⟩:=subGuardValid num p subX subT ts gd
  have lc:=satConditionalEq S g (subResult num subP subX subT) (code1 4 ps) subA subB ts gg (fun _ _ _ xs=>subNegCodeModel num xs)
  have rc:=satConditionalEq S g subP (code1 4 p) a' b' ts gg (by
    intro M _ _ xs e
    have te:=(subTagGuardRead num 4 xs e).2
    simp only [subP,code1Model,p,formBody,oneE,Equations.proj]
    change xs 4=pairN (lit 4) (G (xs 4))
    rw [←te,decodePair])
  have nl:=computedNeg h ps subA subB ts vps
  have nr:=computedNeg h p a' b' ts vp
  let L:=(satCode S ps subA subB).compile ts
  let R':=(satCode S p a' b').compile ts
  have LR : D T Γ (.imp L R') := by
    apply introImp
    let Δ:=Γ++[L]
    have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    exact (subNextIff S num X Y xy 4 (Or.inr rfl) false (weaken pref ext) x t a b (weaken ok ext) (weaken te ext)).mp (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
  have RL : D T Γ (.imp R' L) := by
    apply introImp
    let Δ:=Γ++[R']
    have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    exact (subNextIff S num X Y xy 4 (Or.inr rfl) false (weaken pref ext) x t a b (weaken ok ext) (weaken te ext)).mpr (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
  let H:=under T Γ
  exact ⟨fun q=>rc.mpr (nr.mpr (H.mp (H.contrapos RL) (nl.mp (lc.mp q)))),
    fun q=>lc.mpr (nl.mpr (H.mp (H.contrapos LR) (nr.mp (rc.mp q))))⟩

#print axioms subNegTruth
#print axioms subImpTruth
end L2Logic.CodedOmega.Literal.L2Transfer
