import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedSeedField
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageIndexAnswer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed (MaskRep CmpRep)

/-- Structural occurrence certificate. At a successor the same child
is selected, at a limit the actual cover callback is used. Every
observational numeral is allowed in the child function. -/
def TreeOccurrence (g : Nat) (P : Nat→Nat) (R : Nat→Nat→Nat) : Decorated→Term→Prop := Decorated.rec (motive:=fun _=>Term→Prop)
  (fun a t=>IndexPackage g P R (.leaf a) t ∧ ∃ m child,Silent t (rawUPack m) ∧ NodeSeedOrigin g a P R m child (rawLSucc rawLZero))
  (fun a d rec t=>IndexPackage g P R (.succ a d) t ∧ ∃ m child u,Silent t (rawUPack m) ∧ NodeSeedOrigin g a P R m child (rawChildHighIdentity u) ∧
    rec u ∧ ∀ n k,NumRep n k→ rec (.app child k))
  (fun a cover ds rec t=>IndexPackage g P R (.limit a cover ds) t ∧ ∃ m child cs,Silent t (rawUPack m) ∧ NodeSeedOrigin g a P R m child (rawLNum (rawSeedChildren cs)) ∧
    (∀ n k,NumRep n k→ rec n (.app cs k)) ∧ ∀ n k,NumRep n k→ rec (cover n) (.app child k))

theorem TreeOccurrence.index {g : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {d : Decorated} {t : Term} (r : TreeOccurrence g P R d t) : IndexPackage g P R d t := by
  cases d <;> exact r.1

theorem TreeOccurrence.prefix {g : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {d : Decorated} {t u : Term} (h : Silent t u) (r : TreeOccurrence g P R d u) : TreeOccurrence g P R d t := by
  cases d with
  | leaf a=>obtain ⟨i,m,c,e,hr⟩:=r; exact ⟨i.prefix h,m,c,silentTrans h e,hr⟩
  | succ a d=>obtain ⟨i,m,c,u,e,hr,rr,k⟩:=r; exact ⟨i.prefix h,m,c,u,silentTrans h e,hr,rr,k⟩
  | limit a cover ds=>obtain ⟨i,m,c,u,e,hr,rr,k⟩:=r; exact ⟨i.prefix h,m,c,u,silentTrans h e,hr,rr,k⟩

theorem TreeOccurrence.after {g : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {d : Decorated} {t u : Term} (h : Silent t u) (r : TreeOccurrence g P R d t) : TreeOccurrence g P R d u := by
  cases d with
  | leaf a=>obtain ⟨i,m,c,e,hr⟩:=r; exact ⟨IndexPackage.after h i,m,c,silentCancel h e (rawUPackValue m),hr⟩
  | succ a d=>obtain ⟨i,m,c,u,e,hr,rr,k⟩:=r; exact ⟨IndexPackage.after h i,m,c,u,silentCancel h e (rawUPackValue m),hr,rr,k⟩
  | limit a cover ds=>obtain ⟨i,m,c,u,e,hr,rr,k⟩:=r; exact ⟨IndexPackage.after h i,m,c,u,silentCancel h e (rawUPackValue m),hr,rr,k⟩

theorem TreeOccurrence.normal {g : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {d : Decorated} {t : Term} (r : TreeOccurrence g P R d t) :
    ∃ m,Silent t (rawUPack m) ∧ TreeOccurrence g P R d (rawUPack m) ∧ NodeWitness g m := by
  cases d with
  | leaf a=>obtain ⟨i,m,c,e,hr⟩:=r; exact ⟨m,e,⟨IndexPackage.after e i,m,c,.refl _,hr⟩,hr.origin.witness⟩
  | succ a d=>obtain ⟨i,m,c,u,e,hr,rr,k⟩:=r; exact ⟨m,e,⟨IndexPackage.after e i,m,c,u,.refl _,hr,rr,k⟩,hr.origin.witness⟩
  | limit a cover ds=>obtain ⟨i,m,c,u,e,hr,rr,k⟩:=r; exact ⟨m,e,⟨IndexPackage.after e i,m,c,u,.refl _,hr,rr,k⟩,hr.origin.witness⟩

theorem TreeOccurrence.packed {g : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {d : Decorated} {t : Term} (r : TreeOccurrence g P R d t) : PackedEvaluation t := by
  obtain ⟨m,e,hr,w⟩:=r.normal
  exact ⟨m,w.value,e⟩

theorem TreeOccurrence.origin {g : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {d : Decorated} {t : Term} (r : TreeOccurrence g P R d t) :
    ∃ m child,Silent t (rawUPack m) ∧ NodeOrigin g d.tag P R m child := by
  cases d with
  | leaf a=>obtain ⟨m,c,e,h⟩:=r.2; exact ⟨m,c,e,h.origin⟩
  | succ a d=>obtain ⟨m,c,u,e,h,rr,k⟩:=r.2; exact ⟨m,c,e,h.origin⟩
  | limit a cover ds=>obtain ⟨m,c,u,e,h,rr,k⟩:=r.2; exact ⟨m,c,e,h.origin⟩

end NativeLongAsk.IterativeCollapseTerms
