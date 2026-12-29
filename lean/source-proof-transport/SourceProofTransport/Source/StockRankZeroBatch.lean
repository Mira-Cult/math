import SourceProofTransport.Source.StockRisingExactStore
import SourceProofTransport.Source.StockNatExposurePrepare

/-! Primitive finite allocator and rank-zero header sealing for an
arbitrary symbolic list, independent of any material output. -/
namespace StockRankZeroBatch
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf StockTermRelationBuckets StockBucketOrderedFill
open StockNatExposurePrepare

theorem allocateNat {A : Agenda} {r : Request} {old : List Job} {tail : List (List Job)}
    (hr : r.sort = .nat) (layout : A.pending = old::tail) :
    allocate A r = some ({A with next := A.next+1,pending := (old++[⟨A.next,r⟩])::tail},⟨A.next,r⟩) := by
  simp [allocate,push,StockTermRelationBuckets.put,hr,SortTy.level,layout]

theorem allocateManyNat {A : Agenda} {rs : List Request} {old : List Job} {tail : List (List Job)}
    (natRows : ∀ r ∈ rs, r.sort = .nat) (layout : A.pending = old::tail) :
    allocAll A rs = some ({A with next := past A.next rs,pending := (old++jobsFrom A.next rs)::tail},jobsFrom A.next rs) := by
  induction rs generalizing A old with
  | nil =>
    cases A
    simp [allocAll,past,jobsFrom] at layout ⊢
    exact layout
  | cons r rs ih =>
    let j := Job.mk A.next r
    let A' : Agenda := {A with next := A.next+1,pending := (old++[j])::tail}
    have issued : allocate A r = some (A',j) := allocateNat (natRows _ (List.Mem.head _)) layout
    have more : ∀ r ∈ rs, r.sort = .nat := fun a ha => natRows a (List.Mem.tail _ ha)
    have next := ih (A := A') (old := old++[j]) more rfl
    unfold allocAll
    change (allocate A r).bind _ = _
    rw [issued,Option.bind_some]
    change (allocAll A' rs).bind _ = _
    rw [next]
    cases A
    simp [A',past,jobsFrom,j,List.append_assoc]

def natCell (j : Job) : Cell := ⟨j,.nat,[]⟩

theorem markNat {k : Nat} {A : Agenda} {j : Job} {old : List Cell} {tail : List (List Cell)}
    (fit : 0 < k) (gate : header k j.request = true) (layout : A.sealed = old::tail) :
    prepareOne k 0 A j = some {A with sealed := (old++[natCell j])::tail} := by
  obtain ⟨sort,_,h⟩ := headerSound gate
  have existsEnds : ∃ x y : E, j.request.d.ends = some (x,y) := by
    unfold header at gate
    rcases Bool.and_eq_true_iff.mp gate with ⟨_,h⟩
    cases et : j.request.d.ends with
    | none => simp [et] at h
    | some val => exact ⟨val.1,val.2,by cases val; rfl⟩
  obtain ⟨x,y,ends⟩ := existsEnds
  obtain ⟨g,goalEq,port⟩ := h x y ends
  have atPort' : atPort j.request.roof j.request.negativePort (neg g) = true := decide_eq_true port
  have positive : ¬ k ≤ 0 := by omega
  simp [prepareOne,sort,SortTy.level,positive,ends,goalEq,atPort',push,StockTermRelationBuckets.put,natCell,layout]

theorem markManyNat {k : Nat} {A : Agenda} {js : List Job} {old : List Cell} {tail : List (List Cell)}
    (fit : 0 < k) (all : ∀ j ∈ js, header k j.request = true) (layout : A.sealed = old::tail) :
    js.foldlM (prepareOne k 0) A = some {A with sealed := (old++js.map natCell)::tail} := by
  induction js generalizing A old with
  | nil =>
    cases A
    simp at layout ⊢
    exact layout
  | cons j js ih =>
    let A' : Agenda := {A with sealed := (old++[natCell j])::tail}
    have head := markNat (A := A) fit (all j (List.Mem.head _)) layout
    have next := ih (A := A') (old := old++[natCell j]) (fun a ha => all a (List.Mem.tail _ ha)) rfl
    rw [List.foldlM_cons]
    change (prepareOne k 0 A j).bind _ = _
    rw [head,Option.bind_some,next]
    cases A
    simp [A',List.append_assoc]

end StockRankZeroBatch
