import SourceProofTransport.Source.StockDiagonalMoveTwo
import SourceProofTransport.Source.StockExtExteriorShape

/-! The real canonical source Ext diagonal request, its two
directions and exact four lower relation/Good rows. No global solve. -/
namespace StockDiagonalSetRefuteShape
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf StockBucketOrderedFill StockGroundTarget
open StockDiagonalOpenIff StockDiagonalOpeningPoint StockDiagonalMoveTwo
open StockPALeavesSymbolicThree (rightF)
open StockExtPrepareOne (single headRows outer)

def X (s : SortTy) (C : Br) : E := .p (.set s : SortTy).level (bound C)
def Y (s : SortTy) (C : Br) : E := .p (.set s : SortTy).level (bound (outer s C))
def roof (s : SortTy) (C : Br) : Br := (single s C).roof
def a (s : SortTy) (C : Br) : E := .p s.level (bound (roof s C))
def body (s : SortTy) (C : Br) : E := relBody s (X s C) (Y s C)
def D (s : SortTy) (C : Br) : Br := neg (.all s.level (E.plug (a s C) 1 (body s C)))::roof s C
def b (s : SortTy) (C : Br) : E := .p s.level (bound (D s C))
def Eq0 (s : SortTy) (C : Br) : E := .equality s (a s C) (b s C)
def R0 (s : SortTy) (C : Br) : E := .ap (X s C) (a s C)
def R1 (s : SortTy) (C : Br) : E := .ap (Y s C) (b s C)
def f (s : SortTy) (C : Br) : E := .arr (R0 s C) (R1 s C)
def g (s : SortTy) (C : Br) : E := .arr (R1 s C) (R0 s C)
def I (s : SortTy) (C : Br) : E := .conj (f s C) (g s C)
def F (s : SortTy) (C : Br) : Br := rightF (Eq0 s C) (I s C) (neg (.arr (Eq0 s C) (I s C))::D s C)
def L (s : SortTy) (C : Br) : Br := rightF (R0 s C) (R1 s C) (neg (f s C)::F s C)
def R (s : SortTy) (C : Br) : Br := rightF (R1 s C) (R0 s C) (neg (g s C)::F s C)
def q (s : SortTy) (C : Br) : Desc := .read (a s C) (b s C) 6

def four (s : SortTy) (C : Br) : List Request :=
  jobs s (X s C) (Y s C) (a s C) (b s C) (q s C) false (L s C) ++
  jobs s (X s C) (Y s C) (a s C) (b s C) (q s C) true (R s C)

theorem shiftCount (s : SortTy) (C : Br) :
    (L s C).length-(roof s C).length = 11 := by
  simp [L,F,D,rightF] <;> omega

theorem shiftCountR (s : SortTy) (C : Br) : (R s C).length-(roof s C).length = 11 := by
  simp [R,F,D,rightF] <;> omega

theorem deltaL (s : SortTy) (C : Br) : Delta s (X s C) (Y s C) ((L s C).length-(roof s C).length) 10 1 (L s C) := by
  rw [shiftCount]
  exact ⟨(headRows s C).2.2,(headRows s C).2.1⟩

theorem deltaR (s : SortTy) (C : Br) : Delta s (X s C) (Y s C) ((R s C).length-(roof s C).length) 10 1 (R s C) := by
  rw [shiftCountR]
  exact ⟨(headRows s C).2.2,(headRows s C).2.1⟩

theorem afterKeep {s : SortTy} {x y a b : E} {C : Br} {m : Signed} (rev : Bool) (atC : m ∈ C) :
    m ∈ afterBoth s x y a b rev C := by
  cases rev
  · exact methodKeep false (afterPointKeep (methodKeep false (afterOpenKeep atC)))
  · exact methodKeep true (afterOpenKeep (methodKeep true (afterPointKeep atC)))

theorem closeF (k rank : Nat) (s : SortTy) (C : Br) :
    Shape k rank (afterBoth s (X s C) (Y s C) (a s C) (b s C) false (L s C))
      (.ready (.clash (Y s C) (b s C))) [] := by
  have plus : pos (R1 s C) ∈ afterBoth s (X s C) (Y s C) (a s C) (b s C) false (L s C) := List.Mem.head _
  have minus : neg (R1 s C) ∈ afterBoth s (X s C) (Y s C) (a s C) (b s C) false (L s C) :=
    afterKeep false (List.Mem.head _)
  exact .ready _ (Bool.and_eq_true_iff.mpr ⟨decide_eq_true plus,decide_eq_true minus⟩)

theorem closeR (k rank : Nat) (s : SortTy) (C : Br) :
    Shape k rank (afterBoth s (X s C) (Y s C) (a s C) (b s C) true (R s C))
      (.ready (.clash (X s C) (a s C))) [] := by
  have plus : pos (R0 s C) ∈ afterBoth s (X s C) (Y s C) (a s C) (b s C) true (R s C) := List.Mem.head _
  have minus : neg (R0 s C) ∈ afterBoth s (X s C) (Y s C) (a s C) (b s C) true (R s C) :=
    afterKeep true (List.Mem.head _)
  exact .ready _ (Bool.and_eq_true_iff.mpr ⟨decide_eq_true plus,decide_eq_true minus⟩)

theorem exactFour {k : Nat} (s : SortTy) (C : Br) (fit : s.level < k) :
    ∃ u, prepare k (single s C) = some u ∧ Shape k (.set s : SortTy).level (roof s C) u (four s C) := by
  let r := single s C
  let x := X s C
  let y := Y s C
  let a' := a s C
  let b' := b s C
  let j := (.set s : SortTy).level
  have below : s.level < j := Nat.lt_succ_self _
  have atA : OK k [] a' (.obj s.level) := .p fit
  have atB : OK k [] b' (.obj s.level) := .p fit
  obtain ⟨u,hu,hU⟩ := actualForward (q := q s C) (next := fun _ => some (.ready (.clash y b')))
    (deltaL s C) below (show ClosedAt 0 x from trivial) (show ClosedAt 0 y from trivial) atA atB
    (List.Mem.tail _ (List.Mem.head _)) rfl (closeF k j s C)
  obtain ⟨v,hv,hV⟩ := actualReverse (q := q s C) (next := fun _ => some (.ready (.clash x a')))
    (deltaR s C) below (show ClosedAt 0 x from trivial) (show ClosedAt 0 y from trivial) atA atB
    (List.Mem.tail _ (List.Mem.head _)) rfl (closeR k j s C)
  let out := Sketch.fresh s.level (.all s.level (body s C)) (bound (roof s C))
    (.fresh s.level (E.plug a' 1 (body s C)) (bound (D s C))
      (impF' (Eq0 s C) (I s C)
        (.andF (f s C) (g s C) (impF' (R0 s C) (R1 s C) u) (impF' (R1 s C) (R0 s C) v))))
  have ret : setRefute s r x y = some out := by
    unfold setRefute
    change (move s (.diagonal x y 10 1) ((L s C).length-(roof s C).length) a' b' (q s C) false
      (L s C) (fun _ => some (.ready (.clash y b')))).bind _ = _
    rw [hu]
    change (move s (.diagonal x y 10 1) ((R s C).length-(roof s C).length) a' b' (q s C) true
      (R s C) (fun _ => some (.ready (.clash x a')))).bind _ = _
    rw [hv]
    rfl
  refine ⟨out,?_,?_⟩
  · unfold prepare
    change (if !(atPort (roof s C) 0 (neg (.equality (.set s) x y))) then none else setRefute s r x y) = _
    have loc : atPort (roof s C) 0 (neg (.equality (.set s) x y)) = true := decide_eq_true (headRows s C).1
    simp [loc,ret]
  · have src : neg (.equality (.set s) x y) ∈ roof s C := StockLinkedNumberTotal.memAt (headRows s C).1
    unfold out
    apply Shape.fresh _ _ _ src (Nat.le_refl _)
    apply Shape.fresh _ _ _ (List.Mem.head _) (Nat.le_refl _)
    change Shape k j (neg (E.plug b' 0 (E.plug a' 1 (body s C)))::D s C) _ _
    have opened : E.plug b' 0 (E.plug a' 1 (body s C)) = E.arr (Eq0 s C) (I s C) :=
      openPair (show ClosedAt 0 x from trivial) (show ClosedAt 0 y from trivial)
        (closedOfOK atA) (closedOfOK atB)
    rw [opened]
    apply StockExtExteriorShape.negImpShape (List.Mem.head _)
    refine .andF _ _ (List.Mem.head _) ?_ ?_
    · exact StockExtExteriorShape.negImpShape (List.Mem.head _) (by simpa only [List.append_nil,L,F] using hU)
    · exact StockExtExteriorShape.negImpShape (List.Mem.head _) (by simpa only [List.append_nil,R,F] using hV)

end StockDiagonalSetRefuteShape
