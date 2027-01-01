import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedNodeWitness
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageIndexAnswer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed (MaskRep CmpRep)

/-- The exact generating node and its literal child function. The
numerical representative is part of a selected occurrence, so that the
chosen child package can retain its actual (possibly noncanonical)
syntax, not merely a matching ordinal label. -/
inductive NodeOrigin (g a : Nat) (P : Nat→Nat) (R : Nat→Nat→Nat) : Term→Term→Prop
  | intro {Δ : List Kind} {Γ : List Ty} (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
      (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
      (σ : Nat→Term) (hv : Value (tag.term.sub σ)) (ht : NumRep a (tag.term.sub σ))
      (hp : MaskRep P (valid.term.sub σ)) (hr : CmpRep R (before.term.sub σ)) :
      NodeOrigin g a P R (nodePayload valid before tag root seed child σ) (child.term.sub σ)

theorem NodeOrigin.witness {g a : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {m child : Term} (h : NodeOrigin g a P R m child) : NodeWitness g m := by
  cases h with
  | intro v c t r s f σ hv ht hp hr=>exact .intro v c t r s f σ hv


end NativeLongAsk.IterativeCollapseTerms
