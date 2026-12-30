import SourceProofTransport.Sponsor.StockSponsorMatrixCells
/-!
**Search terms** · unbounded set EqSubst frame | ordered nominal methods |
actual start with shifted source coordinates | zero and positive sorts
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

open StockTheoryLeafEnvelope (Request Cursor guardPorts reserveAt)
open StockHigherSetInitialNat (keys)
open StockIndInitialNumbers renaming recipe → cellRecipe
open StockIndOriginalGuardTable (old)
open StockNatMatrixCov (GuardCell)

namespace Matrix

open StockHigherSetInitialNat (numSelector viewsAt oldView)
open StockSetMatrixCov (NatPort)

def more (l : Scope) (t : SortTy) (p : Key) : List Slot :=
  let s := p.1
  let i := p.2.1
  let x := Scope.names l s i
  let v : Slot := ⟨s,i,.read x x⟩
  if s = .nat then [] else [v.shift (.set t)]

def beginSet (l : Scope) (c : Ctx) (t : SortTy) (x y : E) : View :=
  let s := SortTy.set t
  let initial : Slot := ⟨s,0,.read x y⟩
  ⟨true,l.hold s x,l.hold s y,[],Provider.values l c,initial::(ordered c).flatMap (more l t)⟩

theorem earlier (r : Request) (C : Br) (t : SortTy) (xs : List Key) :
    (xs.filterMap (oldView r t C)).map project =
      xs.flatMap (more (Scope.trace r.scope) t) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨s,i,j⟩ := p
    cases s with
    | nat =>
      simp only [List.filterMap_cons,oldView,List.flatMap_cons,more,ite_true,List.nil_append,ih]
    | set u =>
      by_cases e : u = t
      · subst u
        simp [more,Slot.shift,oldView,Scope.trace_eq,project,Relate.project,
          ← ih]
      · simp [more,Slot.shift,oldView,Scope.trace_eq,project,Relate.project,e,
          ← ih]

theorem fromSet {r : Request} (e : keys r = ordered r.context)
    {t : SortTy} {x y : E} {C : Br} {i : Nat} {H : StockSetMatrixCov.Frame}
    (h : StockSetMatrixCov.start r (.set t) x y C i = some H) :
    High (beginSet (Scope.trace r.scope) r.context t x y) H := by
  unfold StockSetMatrixCov.start at h
  change (if C.drop (C.length-r.target.length) ≠ r.target ∨
      ¬ StockSealedRelationTermSelf.atPort C i (pos (.equality (.set t) x y)) then none else
    ((List.range (r.context.depth .nat)).mapM (numSelector r)).bind (fun ns => some
      (StockSetMatrixCov.Frame.mk (StockNominalShells.push (nominal r.scope) (.set t) x)
        (StockNominalShells.push (nominal r.scope) (.set t) y) (viewsAt r t x y C i) ns))) =
    some H at h
  split at h
  case isTrue => contradiction
  obtain ⟨ns,sel,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  constructor
  · rfl
  · simp only [beginSet,Scope.hold_eq,Scope.trace_eq]
  · simp only [beginSet,Scope.hold_eq,Scope.trace_eq]
  · simp only [beginSet,Provider.values,Scope.trace_eq]
    refine map_result sel ?_
    intro i p l
    simp only [numSelector,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at l
    obtain ⟨⟨_,_,_⟩,_,rfl⟩ := l
    rfl
  · simp only [viewsAt,List.map_cons,earlier,e,beginSet]
    rfl

end Matrix

def Rep.Matrix_more {l : X → Scope} {s : X → SortTy} {k : X → Key}
    (p : Rep u l) (q : Rep u s) (g : Rep u k) :
    Rep u (fun x => Matrix.more (l x) (s x) (k x)) := by
  simp only [Matrix.more]
  apply Rep.ifSort
  all_goals assemble_words

def Rep.Matrix_beginSet {l : X → Scope} {c : X → Ctx} {s : X → SortTy} {a b : X → E}
    (p : Rep u l) (q : Rep u c) (h : Rep u s) (g : Rep u a) (j : Rep u b) :
    Rep u (fun x => Matrix.beginSet (l x) (c x) (s x) (a x) (b x)) := by
  have slots := Rep.flatMap (fun x => Matrix.more (l x) (s x)) q.Matrix_ordered
    ((p.param Key).Matrix_more (h.param Key) (Rep.item u))
  simp only [Matrix.beginSet]
  apply Rep.View_mk
  all_goals assemble_words

#print axioms fromSet
#print axioms Rep.Matrix_beginSet
end StockSponsor.Static
