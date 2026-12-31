import ArrowFloorUpper.PhysicalRealize
import ArrowFloorUpper.PhysicalTermBounds
import KBRankUpper
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.Graded.ArrowFloor
open Infinitary NativeQuery.TreeOrdinalInterpretation Ordinal
open scoped Ordinal
noncomputable section

/-- Direct structural upper bound for the original all-legal physical
arrow-only clock at each external fixed width. No comparison theorem
about the proof-theoretic ordinal of ACA0 is an assumption. -/
theorem physicalFloorStrict (d:Nat)(full:Bool):rank (cap d full)<ε₀:=by
  have h:rank (cap d true)<ε₀:=by rw [capFullExact];exact initialRank d
  exact (mono (capBound d full)).trans_lt h

/-- The exact all-N padded primitive recursive history order, including
invalid code padding, has order type strictly below epsilon-zero. -/
theorem historyFloorStrict (d:Nat):Ordinal.type (historyOrder d).lt<ε₀:=
  Aperture.KB.OrdinalUpper.rankStrict (cap d true) (physicalFloorStrict d true)

/-- The three exact ordinary ordinal suprema for the all-legal
arrow-only restriction. -/
theorem arrowFloorExact:
    (⨆ d:Nat,Ordinal.type (historyOrder d).lt)=ε₀ ∧
    ∀ full, (⨆ d:Nat,rank (cap d full))=ε₀:=
  calibratedFromHistory (fun d=>(historyFloorStrict d).le)

#print axioms physicalFloorStrict
#print axioms historyFloorStrict
#print axioms arrowFloorExact
end
end Aperture.Graded.ArrowFloor
