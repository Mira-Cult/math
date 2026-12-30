import SourceProofTransport.Sponsor.StockSponsorMatrixExact
/-!
**Search terms** · guard coordinates of any original sealed leaf |
source port indices | projected roster | total numerical map on success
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
open StockIndInitialNumbers (recipe)
open StockIndOriginalGuardTable (old)
open StockNatMatrixCov (GuardCell)

namespace Matrix

abbrev Key := SortTy × Nat × Nat

def ordered (c : Ctx) : List Key :=
  let ks := Scope.keys c
  (ks.zip (List.range ks.length)).map fun a => (a.1.1,a.1.2,a.2)

def origin (p : StockTheoryLeafEnvelope.Port) : Option Key :=
  match p.coordinate with
  | .guard s i => some (s,i,p.index)
  | _ => none

theorem guards (n : Cursor) : (guardPorts n).filterMap origin = ordered n.ctx := by
  rw [guardPorts,List.filterMap_map,ordered,Scope.keys]
  rw [← List.filterMap_eq_map (f:=fun a : (SortTy × Nat) × Nat => (a.1.1,a.1.2,a.2))]
  congr 1

theorem atCursor {N : Cursor} {q : Seq} {r : Request}
    (e : reserveAt R path N q = some r) : keys r = ordered r.context := by
  simp only [reserveAt,Option.bind_eq_bind,Option.bind_eq_some_iff] at e
  obtain ⟨rule,_,h⟩ := e
  split at h
  case h_2 => contradiction
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨rows,a,h⟩ := h
  split at h
  case isFalse => contradiction
  cases h
  change (guardPorts N ++ rows).filterMap origin = ordered N.ctx
  rw [List.filterMap_append,guards]
  suffices rows.filterMap origin = [] by rw [this,List.append_nil]
  split at a <;> first | contradiction | (cases a; rfl)

theorem roster (s : Sealed R path) : keys s.request = ordered s.request.context := by
  have h := s.issued
  simp only [StockTheoryLeafEnvelope.reserve,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,e⟩ := h
  exact atCursor e

theorem indexed {α : Type} (xs : List α) (a : α) :
    xs.zip (List.range xs.length) =
      (List.range xs.length).map (fun i => (xs.getD i a,i)) := by
  refine List.ext_getElem (by simp) ?_
  intro i l r
  rw [List.getElem_map,List.getElem_zip,List.getElem_range,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem]
  · rfl

theorem map_result {α β γ : Type} {f : α → Option β} {g : α → γ} {m : β → γ}
    {xs : List α} {ys : List β} (e : xs.mapM f = some ys)
    (q : ∀ x y, f x = some y → m y = g x) : ys.map m = xs.map g := by
  induction xs generalizing ys with
  | nil => cases e; rfl
  | cons a l ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at e
    obtain ⟨_,h,_,b,rfl⟩ := e
    rw [List.map_cons,List.map_cons,q _ _ h,ih b]

end Matrix

def Rep.indexed [Pack A] {xs : X → List A} (p : Rep u xs) (a : A) :
    Rep u (fun x => (xs x).zip (List.range (xs x).length)) := by
  let i := Rep.item (A:=Nat) u
  have q := Rep.tabulate (fun x i => ((xs x).getD i a,i)) p.length.List_range
    (((p.param Nat).List_getD i (Rep.fixed a)).pair i)
  exact q.change fun x => (Matrix.indexed _ _).symm

def Rep.Matrix_ordered {c : X → Ctx} (p : Rep u c) :
    Rep u (fun x => Matrix.ordered (c x)) := by
  let a := Rep.item (A:=(SortTy × Nat) × Nat) u
  exact Rep.tabulate _ (p.Scope_keys.indexed (.nat,0)) (a.first.first.pair (a.first.second.pair a.second))

#print axioms roster
#print axioms Rep.Matrix_ordered
end StockSponsor.Static
