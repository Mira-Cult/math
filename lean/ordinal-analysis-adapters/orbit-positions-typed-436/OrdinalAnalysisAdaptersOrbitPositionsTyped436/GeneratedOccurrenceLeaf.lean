import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedOccurrenceCore
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed (MaskRep CmpRep)

variable {g : Nat} (valid : Tm g [] [] ValidTy) (before : Tm g [] [] BeforeTy)
variable (P : Nat→Nat) (R : Nat→Nat→Nat) (hp : MaskRep P valid.term) (hr : CmpRep R before.term)
include hp hr

omit hp hr in
theorem leafCorePrefix {g a : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {t u : Term} (h : Silent t u)
    (r : ∃ m child,Silent u (rawUPack m) ∧ NodeSeedOrigin g a P R m child (rawLSucc rawLZero)) :
    ∃ m child,Silent t (rawUPack m) ∧ NodeSeedOrigin g a P R m child (rawLSucc rawLZero) := by
  obtain ⟨m,c,e,hr⟩:=r; exact ⟨m,c,silentTrans h e,hr⟩

theorem generatedLeafOccurrence (a : Nat) (k : Term) (hk : NumRep a k) : TreeOccurrence g P R (.leaf a) (.app (generatedLeafHandler valid before).term k) := by
  refine ⟨generatedLeafIndex valid before P R hp hr a k hk,?_⟩
  obtain ⟨v,e,hv⟩:=hk
  unfold generatedLeafHandler
  apply leafCorePrefix (silentAppR e (.lam _ _))
  apply leafCorePrefix (silentBeta CN _ hv.1)
  unfold Term.plug
  rw [nodePackageRaw,rawUPackSub]
  refine ⟨_,_,.refl _,.intro (valid.weak CN) (before.weak CN) (Tm.var 0 rfl (cnGraded _ _)) _ _ _ _ hv.1 ⟨v,.refl _,hv⟩ ?_ ?_⟩
  · simpa only [Tm.weak,Tm.rename,termSubRen,closedTmSub] using hp
  · simpa only [Tm.weak,Tm.rename,termSubRen,closedTmSub] using hr


end NativeLongAsk.IterativeCollapseTerms
