import SelectedCompilerRank
import SelectedTowerOrder
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace SelectedArithmetic
open Aperture Aperture.Bridge Aperture.Tier.Native.Ask
open Aperture.Pure.Online Subclock.FiniteType.Extract NativeQuery.TreeOrdinalInterpretation Ordinal
open scoped Ordinal
open OrdinalAnalysisAdaptersSelectedArithmeticSource436
open Z3Source
theorem towerACAReaderExact (j:Nat){pf:Pf}{o:FiniteReader (towerComparator j)}
    (h:compileACAComputedChecked (towerComparator j) pf=some o){d:Nat}(legal:o.2.install.guard≤d):
  rank (outcome (library (towerComparator j)) o.2.source (Nat.le_trans o.2.install.covers legal) false)=Ordinal.type (towerLT j):=
  acaCompilerOrderRank h legal (towerOriginalOrder j) (towerOriginalExact j)
theorem towerPAReaderExact (j:Nat){l:Nat}{pf:Pf}{o:Reader (some l) (towerComparator j)}
    (_h:compileFirstOrderChecked l (towerComparator j) pf=some o){d:Nat}(legal:o.install.guard≤d):
  rank (outcome (library (towerComparator j)) o.source (Nat.le_trans o.install.covers legal) false)=Ordinal.type (towerLT j):=
  @readerPrintedOrderRank (towerComparator j) (some l) o d o.install legal (towerOriginalOrder j) (towerOriginalExact j)
#print axioms towerACAReaderExact
#print axioms towerPAReaderExact
end SelectedArithmetic
