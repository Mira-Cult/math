import SourceProofTransport.Source.StockSetMovePass
import SourceProofTransport.Source.StockExtExteriorShape

/-! Factor the actual higher relation/Good dispatcher into its two
signed mixed-variance move corridors; close only the inert call images. -/
namespace StockSetRefutePass
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget
open StockSealedRelationTermSelf StockBucketOrderedFill
open StockSetMovePass StockDiagonalOpeningPoint StockLinkedNumberTotal
open StockPALeavesSymbolicThree (rightF)

structure CodeRoof where
  sort : SortTy
  x : E
  y : E
  C : Br

namespace CodeRoof

def m (j : CodeRoof) := relBody j.sort j.x j.y
def a (j : CodeRoof) := E.p j.sort.level (bound j.C)
def openA (j : CodeRoof) := E.plug j.a 1 j.m
def D (j : CodeRoof) : Br := neg (.all j.sort.level j.openA)::j.C
def b (j : CodeRoof) := E.p j.sort.level (bound j.D)
def fa (j : CodeRoof) := E.ap j.x j.a
def gb (j : CodeRoof) := E.ap j.y j.b
def z (j : CodeRoof) := E.equality j.sort j.a j.b
def f (j : CodeRoof) := E.arr j.fa j.gb
def g (j : CodeRoof) := E.arr j.gb j.fa
def I (j : CodeRoof) := E.conj j.f j.g
def F (j : CodeRoof) := rightF j.z j.I (neg (.arr j.z j.I)::j.D)
def L (j : CodeRoof) := rightF j.fa j.gb (neg j.f::j.F)
def R (j : CodeRoof) := rightF j.gb j.fa (neg j.g::j.F)
def readPair (j : CodeRoof) := Desc.read j.a j.b 6

theorem leftPrefix (j : CodeRoof) : ∃ p, j.L = p++j.C := by
  refine ⟨[neg j.gb,pos j.fa,pos (.neg j.gb),pos (.conj j.fa (.neg j.gb)),neg j.f,
    neg j.I,pos j.z,pos (.neg j.I),pos (.conj j.z (.neg j.I)),neg (.arr j.z j.I),neg (.all j.sort.level j.openA)],rfl⟩
theorem rightPrefix (j : CodeRoof) : ∃ p, j.R = p++j.C := by
  refine ⟨[neg j.fa,pos j.gb,pos (.neg j.fa),pos (.conj j.gb (.neg j.fa)),neg j.g,
    neg j.I,pos j.z,pos (.neg j.I),pos (.conj j.z (.neg j.I)),neg (.arr j.z j.I),neg (.all j.sort.level j.openA)],rfl⟩

theorem firstLeft (j : CodeRoof) : pos j.fa ∈ j.L := List.Mem.tail _ (List.Mem.head _)
theorem firstRight (j : CodeRoof) : pos j.gb ∈ j.R := List.Mem.tail _ (List.Mem.head _)

theorem keepL {p : Signed} {j : CodeRoof} (h : p ∈ j.C) : p ∈ j.L := by
  obtain ⟨P,he⟩ := j.leftPrefix
  rw [he]
  exact List.mem_append_right _ h

theorem keepR {p : Signed} {j : CodeRoof} (h : p ∈ j.C) : p ∈ j.R := by
  obtain ⟨P,he⟩ := j.rightPrefix
  rw [he]
  exact List.mem_append_right _ h

end CodeRoof

theorem actualShape {k : Nat} {r : Request} (J : CodeRoof) (rootEq : r.roof = J.C)
    (sortEq : r.sort = .set J.sort) (ends : r.d.ends = some (J.x,J.y))
    (goalEq : goal (.set J.sort) r.mode J.x J.y = some (.equality (.set J.sort) J.x J.y))
    (selected : r.roof[r.negativePort]? = some (neg (.equality (.set J.sort) J.x J.y)))
    (hx : ClosedAt 0 J.x) (hy : ClosedAt 0 J.y) (fit : J.sort.level < k)
    (l : Pass k (.set J.sort : SortTy).level J.sort r.d (J.L.length-J.C.length) J.x J.y J.a J.b J.readPair false J.L)
    (rr : Pass k (.set J.sort : SortTy).level J.sort r.d (J.R.length-J.C.length) J.x J.y J.a J.b J.readPair true J.R) :
    ∃ u, prepare k r = some u ∧ Shape k (.set J.sort : SortTy).level J.C u (l.jobs++rr.jobs) := by
  let s := J.sort
  let T := (.set s : SortTy).level
  have aOK : OK k [] J.a (.obj s.level) := .p fit
  have bOK : OK k [] J.b (.obj s.level) := .p fit
  have negL : neg J.gb ∈ l.roof := by
    obtain ⟨P,h⟩ := l.extendsRoof
    rw [h]
    exact List.mem_append_right _ (List.Mem.head _)
  have negR : neg J.fa ∈ rr.roof := by
    obtain ⟨P,h⟩ := rr.extendsRoof
    rw [h]
    exact List.mem_append_right _ (List.Mem.head _)
  let tL : Sketch := .ready (.clash J.y J.b)
  let tR : Sketch := .ready (.clash J.x J.a)
  have checkL : Shape k T l.roof tL [] :=
    .ready _ (Bool.and_eq_true_iff.mpr ⟨decide_eq_true l.returned,decide_eq_true negL⟩)
  have checkR : Shape k T rr.roof tR [] :=
    .ready _ (Bool.and_eq_true_iff.mpr ⟨decide_eq_true rr.returned,decide_eq_true negR⟩)
  obtain ⟨u,ul,us⟩ := l.finishShape (next := fun _ => some tL) rfl checkL
  obtain ⟨v,vl,vs⟩ := rr.finishShape (next := fun _ => some tR) rfl checkR
  let out := Sketch.fresh s.level (.all s.level J.m) (bound J.C)
    (.fresh s.level J.openA (bound J.D)
      (impF' J.z J.I (.andF J.f J.g (impF' J.fa J.gb u) (impF' J.gb J.fa v))))
  have ret : setRefute s r J.x J.y = some out := by
    unfold setRefute
    rw [rootEq]
    change (move s r.d (J.L.length-J.C.length) J.a J.b J.readPair false J.L (fun _ => some tL)).bind _ = _
    rw [ul]
    change (move s r.d (J.R.length-J.C.length) J.a J.b J.readPair true J.R (fun _ => some tR)).bind _ = _
    rw [vl]
    rfl
  refine ⟨out,?_,?_⟩
  · have loc : atPort r.roof r.negativePort (neg (.equality (.set s) J.x J.y)) = true :=
      decide_eq_true selected
    simp only [prepare,ends,sortEq,goalEq,bind,Option.bind_some]
    rw [show atPort r.roof r.negativePort (neg (.equality (.set s) J.x J.y)) = true from loc]
    exact ret
  · have loc : neg (.equality (.set s) J.x J.y) ∈ J.C := rootEq ▸ memAt selected
    unfold out
    apply Shape.fresh _ _ _ loc (Nat.le_refl _)
    apply Shape.fresh _ _ _ (List.Mem.head _) (Nat.le_refl _)
    change Shape k T (neg (E.plug J.b 0 J.openA)::J.D) _ _
    have opened : E.plug J.b 0 J.openA = E.arr J.z J.I := openPair hx hy (closedOfOK aOK) (closedOfOK bOK)
    rw [opened]
    apply StockExtExteriorShape.negImpShape (List.Mem.head _)
    refine .andF _ _ (List.Mem.head _) ?_ ?_
    · exact StockExtExteriorShape.negImpShape (List.Mem.head _) (by simpa only [List.append_nil,CodeRoof.L,CodeRoof.F] using us)
    · exact StockExtExteriorShape.negImpShape (List.Mem.head _) (by simpa only [List.append_nil,CodeRoof.R,CodeRoof.F] using vs)

end StockSetRefutePass
