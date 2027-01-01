import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateTermTransforms

/-! Total-recursive capture-safe type operations for a computable
variable substitution family, including arbitrary binder depth. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk
open scoped NativeQuery.NativeSyntaxPrimcodable

theorem tyRenStepGeneric {P : Type} (r : P→Nat→Nat) (a : (Nat×P)×Ty) :
    a.2.ren (liftRen r a.1) =
      rebuild (fun p i=>Ty.var (liftRen r p i)) a
        ((tyDeps renBinder a).map (fun b=>b.2.ren (liftRen r b.1))) := by
  rcases a with ⟨p,t⟩
  cases t <;> simp [Ty.ren,rebuild,tyDeps,fields,tySlot,liftRenUnder]

theorem tyRenGenericComputable {P : Type} [Primcodable P] {r : P→Nat→Nat}
    (hr : Computable₂ r) :
    Computable (fun a : (Nat×P)×Ty=>a.2.ren (liftRen r a.1)) :=
  typeStructuralComputable ((Primrec.succ.comp Primrec.fst).pair Primrec.snd).to_comp (.var 0)
    (rebuild (fun p i=>Ty.var (liftRen r p i)))
    (rebuildComputable (tyVarPrim.to_comp.comp (liftRenComputable hr))) _ (tyRenStepGeneric r)

def liftSub {P : Type} (r : P→Nat→Ty) (p : Nat×P) (i : Nat) : Ty :=
  if i<p.1 then .var i else (r p.2 (i-p.1)).ren (·+p.1)

theorem liftSubUnder {P : Type} (r : P→Nat→Ty) (p : Nat×P) :
    Ty.upSub (liftSub r p)=liftSub r (renBinder p) := by
  funext i
  cases i with
  | zero=>simp [Ty.upSub,liftSub,renBinder]
  | succ i=>
    unfold Ty.upSub liftSub renBinder
    simp only [Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub]
    split
    · rfl
    · rw [Ty.ren_comp]
      congr

theorem liftSubComputable {P : Type} [Primcodable P] {r : P→Nat→Ty}
    (hr : Computable₂ r) : Computable₂ (liftSub r) := by
  unfold liftSub
  exact computableIte (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).decide.to_comp
    (tyVarPrim.to_comp.comp Computable.snd)
    (liftTyComputable.comp
      ((Computable.fst.comp Computable.fst).pair
        (hr.comp (Computable.snd.comp Computable.fst)
          (Primrec.nat_sub.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).to_comp)))

theorem tySubStepGeneric {P : Type} (r : P→Nat→Ty) (a : (Nat×P)×Ty) :
    a.2.sub (liftSub r a.1) =
      rebuild (liftSub r) a ((tyDeps renBinder a).map (fun b=>b.2.sub (liftSub r b.1))) := by
  rcases a with ⟨p,t⟩
  cases t <;> simp [Ty.sub,rebuild,tyDeps,fields,tySlot,liftSubUnder]

theorem tySubGenericComputable {P : Type} [Primcodable P] {r : P→Nat→Ty}
    (hr : Computable₂ r) :
    Computable (fun a : (Nat×P)×Ty=>a.2.sub (liftSub r a.1)) :=
  typeStructuralComputable ((Primrec.succ.comp Primrec.fst).pair Primrec.snd).to_comp (.var 0)
    (rebuild (liftSub r)) (rebuildComputable (liftSubComputable hr)) _ (tySubStepGeneric r)

#print axioms tyRenGenericComputable
#print axioms tySubGenericComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis
