import SelectedTowerCalibration
set_option autoImplicit false
set_option maxHeartbeats 50000
namespace SelectedArithmetic
open Aperture Aperture.Bridge Aperture.Tier.Native.Ask
open Aperture.Pure.Online Subclock.FiniteType.Extract NativeQuery.TreeOrdinalInterpretation Ordinal
open scoped Ordinal
open OrdinalAnalysisAdaptersSelectedArithmeticSource436
theorem selectedReaderOneRank {p:PR 2}{c:Subclock.FiniteType.Extract.Limit}
    (r:Reader c p){d:Nat}(h:r.install.guard≤d)(full:Bool):
  rank (outcome (library p) r.source (Nat.le_trans r.install.covers h) full)<ε₀:=by
  have b:=@readerInstallRank p c r d h
  cases full
  · exact b.1.trans_lt b.2
  · exact b.2

theorem selectedReaderOneLower {p:PR 2}{c:Subclock.FiniteType.Extract.Limit}
    (r:Reader c p){d:Nat}(h:r.install.guard≤d)(a:Ordinal.{0})
    (e:a≤rank (outcome (library p) r.source (Nat.le_trans r.install.covers h) false))(full:Bool):
  a≤rank (outcome (library p) r.source (Nat.le_trans r.install.covers h) full):=by
  have b:=@readerInstallRank p c r d h
  cases full
  · exact e
  · exact e.trans b.1
#print axioms selectedReaderOneRank
#print axioms selectedReaderOneLower
end SelectedArithmetic
