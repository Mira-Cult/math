import SelectedSourceRank
import ModeArithmeticPrint
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000
namespace SelectedArithmetic
open Aperture Aperture.Bridge Aperture.Tier.Native.Ask
open Aperture.Pure.Online
open Subclock.FiniteType.Extract Subclock.FiniteType
open NativeQuery.TreeOrdinalInterpretation Ordinal
open scoped Ordinal

set_option allowUnsafeReducibility true
variable {p:PR 2}{c:Subclock.FiniteType.Extract.Limit}
noncomputable def Q (r:Reader c p){d:Nat}(h:r.install.guard≤d):Tree :=
 outcome (library p) r.source (Nat.le_trans r.install.covers h) false
noncomputable def P (r:Reader c p){d:Nat}(h:r.install.guard≤d):Tree :=
 outcome (library p) r.source (Nat.le_trans r.install.covers h) true

theorem readerCacheRank (r:Reader c p):
 rank (Cache.reader (test p) r.source.tree [])<ε₀ :=
 @cacheStrict (test p) r.source r.height r.good.least
theorem readerPrintedRank (r:Reader c p){d:Nat}
 (b:Aperture.Graded.Port.Service.Printed 0 p r.source)(h:b.guard≤d):
 let Q:=outcome (library p) r.source (Nat.le_trans b.covers h) false
 let P:=outcome (library p) r.source (Nat.le_trans b.covers h) true
 rank Q≤rank P ∧ rank P<ε₀ :=
 @printedSelectedRank p r.source r.height d r.good.least b h

theorem readerPrintedOrderRank (r:Reader c p){d:Nat}
 (b:Aperture.Graded.Port.Service.Printed 0 p r.source)(h:b.guard≤d)
 (E:Descent.Order)(same:∀ y x,test p y x=1↔E.lt y x):
 rank (outcome (library p) r.source (Nat.le_trans b.covers h) false)=Ordinal.type E.lt:=
 @printedOrderRank p r.source d b h r.correct E same

theorem readerInstallRank (r:Reader c p){d:Nat}(h:r.install.guard≤d):
 let Q:=outcome (library p) r.source (Nat.le_trans r.install.covers h) false
 let P:=outcome (library p) r.source (Nat.le_trans r.install.covers h) true
 rank Q≤rank P ∧ rank P<ε₀ :=
 @readerPrintedRank p c r d r.install h

#print axioms readerInstallRank
#print axioms readerPrintedRank
#print axioms readerPrintedOrderRank
#print axioms readerCacheRank
end SelectedArithmetic
