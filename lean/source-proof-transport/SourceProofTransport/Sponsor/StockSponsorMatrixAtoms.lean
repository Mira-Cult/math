import SourceProofTransport.Sponsor.StockSponsorMatrixHigh
/-!
**Search terms** · arithmetic atom dispatch | higher-order identity shortcut |
same actual matrix preparation | left to right and reversed orientation
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open StockIndexedUnifiedPRScaffold (vec nodeCode)

variable {X Y Z A B C : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}

open RichGentzen RichGentzen.Signed
open Z3Source (SortTy NumTm Tm Fm Pf Seq)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedFiniteWords (signWord)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open StockIndexedSourcePRScope (packVec)

open StockIndexedCutTree (Frame Row Role Read)
open StockIndexedCutTree.Full (ILine ITree)
open StockIndexedCutTree.Full.Lift (firstRead chooseRead annotateLine annotateTree rewriteLine)
open StockLogicalBase (embed)
open StockIndexedCutTree renaming bracket → rows

open StockTheoryLeafEnvelope (Root Sealed construct Reply Kit)
open StockLazyShellLocal (Handle Leaf)
open StockPreparedReady (prepareStart Installed)
open StockRetainedTheory (constructRetained constructExact)
open StockAllTheoryReadyUnified (policy)
variable {R : Root} {k : Nat} {F : Frame} {h : Handle R k F}

open Z3Source (Ctx)
open StockTheoryLeafEnvelope (nominal Binder)
open StockRetainedTheory (produce)
open StockPALeavesSymbolicThree (impF impT rightF leftT numberFrom)
open StockPALeavesSymbolicSix (rightT)
variable {path : List Nat}

open StockNatMatrixCov (NumPlan NatPair)
open StockTheoryNatCovKits (selfLayout)
open StockScopedLinkedNumber (Layout)
open StockNatPairHistorical (leftRoof rightRoof)

open StockNatMatrixCov (Cell selfBasis selfCell Basis)
open Relate (D)

open Matrix

namespace Matrix

variable {v : View} {C : Br} {i j : Nat}

section
variable {g : StockNatMatrixCov.Frame}
theorem Low.eq (h : Low v g) {s : SortTy} {a b : Tm} {p : Patch.Draft}
    (e : StockNatMatrixCov.prepare g (.eq s a b) C i j = some p) :
    Patch.render p = Matrix.eq v s a b C := by
  rw [StockNatMatrixCov.prepare.eq_def] at e
  dsimp only at e
  split at e
  case isTrue => contradiction
  simp only [Matrix.eq,h.flag,Bool.false_eq_true,ite_false]
  cases s <;> cases a <;> cases b
  case nat.num.num => exact h.eq_atom e
  all_goals
    dsimp only at e
    split at e
    case isFalse => contradiction
    cases e
    rw [h.left]
    rfl

theorem Low.mem (h : Low v g) {s : SortTy} {a b : Tm} {p : Patch.Draft}
    (e : StockNatMatrixCov.prepare g (.mem s a b) C i j = some p) :
    Patch.render p = Matrix.mem v s a b C := by
  rw [StockNatMatrixCov.prepare.eq_def] at e
  dsimp only at e
  split at e
  case isTrue => contradiction
  simp only [Matrix.mem,h.flag,Bool.false_eq_true,ite_false]
  cases s <;> cases a <;> cases b
  case' nat.num.setVar s i _ => cases s
  case nat.num.setVar.nat => exact h.mem_atom e
  all_goals
    dsimp only at e
    split at e
    case isFalse => contradiction
    cases e
    rw [h.left]
    rfl

end

section
variable {g : StockSetMatrixCov.Frame}
theorem High.eq (h : High v g) {s : SortTy} {a b : Tm} {p : StockSealedRelationTermSelf.Sketch}
    (e : StockSetMatrixCov.prepare g (.eq s a b) C i j = some p) :
    Relate.render (Relate.solve false) p = Matrix.eq v s a b C := by
  rw [StockSetMatrixCov.prepare.eq_def] at e
  dsimp only at e
  split at e
  case isTrue => contradiction
  simp only [Matrix.eq,h.flag,ite_true,highEq,Scope.expression,← h.left,← h.right]
  split at e
  · rename_i same
    cases e
    rw [ite_eq_left same]
    rfl
  · rename_i diff
    rw [ite_eq_right diff]
    cases s
    case nat => contradiction
    exact h.eq_atom e

theorem High.mem (h : High v g) {s : SortTy} {a b : Tm} {p : StockSealedRelationTermSelf.Sketch}
    (e : StockSetMatrixCov.prepare g (.mem s a b) C i j = some p) :
    Relate.render (Relate.solve false) p = Matrix.mem v s a b C := by
  rw [StockSetMatrixCov.prepare.eq_def] at e
  dsimp only at e
  split at e
  case isTrue => contradiction
  simp only [Matrix.mem,h.flag,ite_true,highMem,Scope.expression,← h.left,← h.right]
  split at e
  · rename_i same
    cases e
    rw [ite_eq_left same]
    rfl
  · rename_i diff
    rw [ite_eq_right diff]
    exact h.mem_atom e

end

#print axioms High.eq
#print axioms Low.mem
end Matrix
end StockSponsor.Static
