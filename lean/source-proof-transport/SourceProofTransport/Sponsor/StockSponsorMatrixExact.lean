import SourceProofTransport.Sponsor.StockSponsorMatrixFlow
import SourceProofTransport.Sponsor.StockSponsorTermAscent
/-!
**Search terms** · exact covariance tree | arbitrary authored matrix |
induction on open formula | preserved ordered roofs | nested higher input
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

theorem Low.build_eq {g : StockNatMatrixCov.Frame} {v : View} (ok : Low v g)
    {p : Patch.Draft}
    {f : Fm} {C : Br} {i j : Nat} (e : StockNatMatrixCov.prepare g f C i j = some p) :
    Patch.render p = build f (v,C) := by
  induction f generalizing g v C i j p with
  | bot =>
    rw [StockNatMatrixCov.prepare] at e
    split at e
    · contradiction
    · cases e; rfl
  | eq => exact ok.eq e
  | mem => exact ok.mem e
  | neg f ih =>
    rw [StockNatMatrixCov.prepare] at e
    split at e
    case isTrue => contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at e
    obtain ⟨_,a,rfl⟩ := e
    simp only [Patch.notT_eq,
      Patch.notF_eq]
    rw [ih ok.swap a]
    simp only [build,Scope.expression,ok.left,ok.right]
  | and f g l r =>
    rw [StockNatMatrixCov.prepare] at e
    split at e
    case isTrue => contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at e
    obtain ⟨_,a,_,b,rfl⟩ := e
    simp only [Patch.andT_eq,
      Patch.left_right]
    rw [l ok a,r ok b]
    simp only [build,Scope.expression,ok.left,ok.right]
  | imp f g l r =>
    rw [StockNatMatrixCov.prepare] at e
    split at e
    case isTrue => contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at e
    obtain ⟨_,a,_,b,rfl⟩ := e
    simp only [Patch.notT_eq,
      Patch.notF_eq,
      Patch.andT_eq,
      Patch.left_right]
    rw [l ok.swap a,r ok b]
    simp only [build,Scope.expression,ok.left,ok.right]
  | or f g l r =>
    rw [StockNatMatrixCov.prepare] at e
    split at e
    case isTrue => contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at e
    obtain ⟨_,a,_,b,rfl⟩ := e
    simp only [Patch.notT_eq,
      Patch.notF_eq,
      Patch.andT_eq,
      Patch.left_right]
    rw [l ok a,r ok b]
    simp only [build,Scope.expression,ok.left,ok.right]
  | all s f ih =>
    rw [StockNatMatrixCov.prepare] at e
    split at e
    case isTrue => contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at e
    obtain ⟨_,a,rfl⟩ := e
    simp only [Patch.fresh_eq,
      Patch.withImpF_eq,
      Patch.allT_eq,
      Patch.imply_T,
      Patch.literal]
    rw [ih (ok.fresh _ _ _ _) a]
    simp only [build,Scope.expression,Scope.bind_eq,ok.left,ok.right]
  | ex s f ih =>
    rw [StockNatMatrixCov.prepare] at e
    split at e
    case isTrue => contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at e
    obtain ⟨_,a,rfl⟩ := e
    simp only [Patch.notT_eq,
      Patch.fresh_eq,
      Patch.notF_eq,
      Patch.andT_eq,
      Patch.allT_eq,
      Patch.left_right,
      Patch.literal]
    rw [ih (ok.fresh _ _ _ _) a]
    simp only [build,Scope.expression,Scope.bind_eq,ok.left,ok.right]

theorem High.build_eq {g : StockSetMatrixCov.Frame} {v : View} (ok : High v g)
    {p : StockSealedRelationTermSelf.Sketch}
    {f : Fm} {C : Br} {i j : Nat} (e : StockSetMatrixCov.prepare g f C i j = some p) :
    Relate.render (Relate.solve false) p = build f (v,C) := by
  induction f generalizing g v C i j p with
  | bot =>
    rw [StockSetMatrixCov.prepare] at e
    split at e
    · contradiction
    · cases e; rfl
  | eq => exact ok.eq e
  | mem => exact ok.mem e
  | neg f ih =>
    rw [StockSetMatrixCov.prepare] at e
    split at e
    case isTrue => contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at e
    obtain ⟨_,a,rfl⟩ := e
    simp only [Relate.render,
      StockSetMatrixCov.notT,
      StockSetMatrixCov.notF]
    rw [ih ok.swap a]
    simp only [build,Scope.expression,ok.left,ok.right]
  | and f g l r =>
    rw [StockSetMatrixCov.prepare] at e
    split at e
    case isTrue => contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at e
    obtain ⟨_,a,_,b,rfl⟩ := e
    simp only [Relate.render,
      StockSetMatrixCov.andT,
      StockSetMatrixCov.andF]
    rw [l ok a,r ok b]
    simp only [build,Scope.expression,ok.left,ok.right]
  | imp f g l r =>
    rw [StockSetMatrixCov.prepare] at e
    split at e
    case isTrue => contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at e
    obtain ⟨_,a,_,b,rfl⟩ := e
    simp only [Relate.render,
      StockSetMatrixCov.notT,
      StockSetMatrixCov.notF,
      StockSetMatrixCov.andT,
      StockSetMatrixCov.andF]
    rw [l ok.swap a,r ok b]
    simp only [build,Scope.expression,ok.left,ok.right]
  | or f g l r =>
    rw [StockSetMatrixCov.prepare] at e
    split at e
    case isTrue => contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at e
    obtain ⟨_,a,_,b,rfl⟩ := e
    simp only [Relate.render,
      StockSetMatrixCov.notT,
      StockSetMatrixCov.notF,
      StockSetMatrixCov.andT,
      StockSetMatrixCov.andF]
    rw [l ok a,r ok b]
    simp only [build,Scope.expression,ok.left,ok.right]
  | all s f ih =>
    rw [StockSetMatrixCov.prepare] at e
    split at e
    case isTrue => contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at e
    obtain ⟨_,a,rfl⟩ := e
    simp only [Relate.render,
      StockSetMatrixCov.fresh,
      StockSetMatrixCov.withImpF,
      StockSetMatrixCov.allT,
      StockSetMatrixCov.withImpT,
      StockSetMatrixCov.ready,
      Relate.render_T,
      Relate.render_F]
    rw [ih (ok.fresh _ _ _ _) a]
    simp only [build,Scope.expression,Scope.bind_eq,ok.left,ok.right]
  | ex s f ih =>
    rw [StockSetMatrixCov.prepare] at e
    split at e
    case isTrue => contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at e
    obtain ⟨_,a,rfl⟩ := e
    simp only [Relate.render,
      StockSetMatrixCov.notT,
      StockSetMatrixCov.fresh,
      StockSetMatrixCov.notF,
      StockSetMatrixCov.andT,
      StockSetMatrixCov.allT,
      StockSetMatrixCov.andF,
      StockSetMatrixCov.ready]
    rw [ih (ok.fresh _ _ _ _) a]
    simp only [build,Scope.expression,Scope.bind_eq,ok.left,ok.right]

theorem Low.solve_eq {g : StockNatMatrixCov.Frame} {v : View} (ok : Low v g)
    {p : Patch.Draft} {f : Fm} {C : Br} {i j : Nat} {t : Tree}
    (e : StockNatMatrixCov.prepare g f C i j = some p)
    (finish : StockNatMatrixCov.solve k C p = some t) : t = build f (v,C) :=
  (Patch.exact finish).trans (ok.build_eq e)

theorem High.solve_eq {g : StockSetMatrixCov.Frame} {v : View} (ok : High v g)
    {p : StockSealedRelationTermSelf.Sketch} {f : Fm} {C : Br} {i j : Nat} {t : Tree}
    (e : StockSetMatrixCov.prepare g f C i j = some p)
    (finish : StockTermRelationBuckets.solveRootSketch k k C p = some t) :
    t = build f (v,C) :=
  (History.root finish).trans (ok.build_eq e)

#print axioms Low.solve_eq
#print axioms High.solve_eq
end Matrix
end StockSponsor.Static
