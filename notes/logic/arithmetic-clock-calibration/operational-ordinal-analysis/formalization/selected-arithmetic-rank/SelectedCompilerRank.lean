import SelectedReaderRank
import PAStockTransport
import ModeAcaCompilerFinal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 200000
namespace SelectedArithmetic
open Aperture Aperture.Bridge Aperture.Tier.Native.Ask
open Aperture.Pure.Online Subclock.FiniteType.Extract NativeQuery.TreeOrdinalInterpretation Ordinal
open scoped Ordinal
set_option allowUnsafeReducibility true
attribute [local reducible] PAStock.SourceInput.embed PAStock.RawInput.output

theorem paCompilerCacheRank {x:PAStock.SourceInput}{o:Reader (some (x.proof.cap 0 2)) x.comparator}
 (_h:PAStock.transportedCompiler.compile x=some o):
 rank (Cache.reader (test x.comparator) o.source.tree [])<ε₀ :=
 @readerCacheRank x.comparator (some (x.proof.cap 0 2)) o

theorem acaCompilerCacheRank {p:PR 2}{pf:Z3Source.Pf}{o:FiniteReader p}
 (_h:compileACAComputedChecked p pf=some o):
 rank (Cache.reader (test p) o.2.source.tree [])<ε₀ :=
 @readerCacheRank p (some o.1) o.2

/-- Upper bound for the exact accepted output of the original PA graph-equation
compiler, at every legal width. The same output Reader and controller are used. -/
theorem paCompilerRank {x:PAStock.SourceInput}{o:Reader (some (x.proof.cap 0 2)) x.comparator}
 (_h:PAStock.transportedCompiler.compile x=some o){d:Nat}(hg:o.install.guard≤d):
 let Q:=outcome (library x.comparator) o.source (Nat.le_trans o.install.covers hg) false
 let P:=outcome (library x.comparator) o.source (Nat.le_trans o.install.covers hg) true
 rank Q≤rank P ∧ rank P<ε₀ :=
 @readerInstallRank x.comparator (some (x.proof.cap 0 2)) o d hg

/-- Upper bound for the actual arithmetic-comprehension compiler output. -/
theorem acaCompilerRank {p:PR 2}{pf:Z3Source.Pf}{o:FiniteReader p}
 (_h:compileACAComputedChecked p pf=some o){d:Nat}(hg:o.2.install.guard≤d):
 let Q:=outcome (library p) o.2.source (Nat.le_trans o.2.install.covers hg) false
 let P:=outcome (library p) o.2.source (Nat.le_trans o.2.install.covers hg) true
 rank Q≤rank P ∧ rank P<ε₀ :=
 @readerInstallRank p (some o.1) o.2 d hg

theorem paCompilerOrderRank {x:PAStock.SourceInput}{o:Reader (some (x.proof.cap 0 2)) x.comparator}
 (_h:PAStock.transportedCompiler.compile x=some o){d:Nat}(hg:o.install.guard≤d)
 (E:Descent.Order)(same:∀ y x',test x.comparator y x'=1↔E.lt y x'):
 rank (outcome (library x.comparator) o.source (Nat.le_trans o.install.covers hg) false)=Ordinal.type E.lt:=
 @readerPrintedOrderRank x.comparator (some (x.proof.cap 0 2)) o d o.install hg E same

theorem acaCompilerOrderRank {p:PR 2}{pf:Z3Source.Pf}{o:FiniteReader p}
 (_h:compileACAComputedChecked p pf=some o){d:Nat}(hg:o.2.install.guard≤d)
 (E:Descent.Order)(same:∀ y x,test p y x=1↔E.lt y x):
 rank (outcome (library p) o.2.source (Nat.le_trans o.2.install.covers hg) false)=Ordinal.type E.lt:=
 @readerPrintedOrderRank p (some o.1) o.2 d o.2.install hg E same

#print axioms paCompilerRank
#print axioms acaCompilerRank
#print axioms paCompilerOrderRank
#print axioms acaCompilerOrderRank
#print axioms paCompilerCacheRank
#print axioms acaCompilerCacheRank
end SelectedArithmetic
