import SourceProofTransport.Source.StockDiagonalOpenIff
import SourceProofTransport.Source.StockGroundTarget

/-! Exact lower relative relation/pointwise method scopes, before any
lower material is consumed. General over finite sort and directions. -/
namespace StockDiagonalOpeningPoint
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget
open StockSealedRelationTermSelf StockBucketOrderedFill StockDiagonalOpenIff

theorem openPair {s : SortTy} {x y a b : E}
    (hx : ClosedAt 0 x) (hy : ClosedAt 0 y) (ha : ClosedAt 0 a) (hb : ClosedAt 0 b) :
    E.plug b 0 (E.plug a 1 (relBody s x y)) =
      E.arr (.equality s a b) (E.iff (.ap x a) (.ap y b)) := by
  let M := plugAction a ha
  have xx : M.act 1 x = x := closedPlug (closedMono hx (by omega)) a
  have yy : M.act 1 y = y := closedPlug (closedMono hy (by omega)) a
  have ox : x.up2 = x := by simp [E.up2,closedUp hx]
  have oy : y.up2 = y := by simp [E.up2,closedUp hy]
  have lo : M.act 1 (.slot 0) = .slot 0 := M.slot_lt _ _ (by omega)
  have hi : M.act 1 (.slot 1) = a := rfl
  have prep : E.plug a 1 (relBody s x y) =
      E.arr (.equality s a (.slot 0)) (E.iff (.ap x a) (.ap y (.slot 0))) := by
    change M.act 1 (relBody s x y) = _
    simp only [relBody,E.arr,E.iff,M.neg,M.conj,M.ap,mapEquality,ox,oy,xx,yy,lo,hi]
  rw [prep]
  let N := plugAction b hb
  have nx : N.act 0 x = x := closedPlug hx b
  have ny : N.act 0 y = y := closedPlug hy b
  have na : N.act 0 a = a := closedPlug ha b
  have zero : N.act 0 (.slot 0) = b := rfl
  change N.act 0 (E.arr (.equality s a (.slot 0)) (E.iff (.ap x a) (.ap y (.slot 0)))) = _
  simp only [E.arr,E.iff,N.neg,N.conj,N.ap,mapEquality,nx,ny,na,zero]

def pointBody (s : SortTy) (x y : E) : E :=
  E.arr (.guard s (.slot 0)) (E.iff (.ap (x.up 0) (.slot 0)) (.ap (y.up 0) (.slot 0)))

theorem atPoint {s : SortTy} {x y b : E}
    (hx : ClosedAt 0 x) (hy : ClosedAt 0 y) (hb : ClosedAt 0 b) :
    E.plug b 0 (pointBody s x y) =
      E.arr (.guard s b) (E.iff (.ap x b) (.ap y b)) := by
  let M := plugAction b hb
  have xx : M.act 0 x = x := closedPlug hx b
  have yy : M.act 0 y = y := closedPlug hy b
  have z : M.act 0 (.slot 0) = b := rfl
  change M.act 0 (pointBody s x y) = _
  simp only [pointBody,E.arr,E.iff,M.neg,M.conj,M.ap,mapGuard,closedUp hx,closedUp hy,xx,yy,z]

def afterOpen (s : SortTy) (x y a b : E) (C : Br) : Br :=
  pos (.arr (.equality s a b) (E.iff (.ap x a) (.ap y b))) ::
  pos (.all s.level (E.plug a 1 (relBody s x y))) :: C

def afterPoint (s : SortTy) (x y b : E) (C : Br) : Br :=
  pos (.arr (.guard s b) (E.iff (.ap x b) (.ap y b))) :: C

theorem openingLegal {k rank : Nat} {s : SortTy} {x y a b : E} {C : Br} {q : Desc}
    {rev : Bool} {next : Continue} {p : Sketch} {rs : List Request}
    (lower : s.level < rank) (hx : ClosedAt 0 x) (hy : ClosedAt 0 y)
    (aOK : OK k [] a (.obj s.level)) (bOK : OK k [] b (.obj s.level))
    (root : pos (.equality (.set s) x y) ∈ C)
    (input : pos (if rev then .ap y b else .ap x a) ∈ C)
    (out : next (routeRoof (.equality s a b) x a y b rev (afterOpen s x y a b C)) = some p)
    (check : Shape k rank (routeRoof (.equality s a b) x a y b rev (afterOpen s x y a b C)) p rs) :
    ∃ u, opening s x y a b q rev C next = some u ∧
      Shape k rank C u (aperture (.equality s a b) s x a y b (q.raise 2) .relation (afterOpen s x y a b C)::rs) := by
  let D := afterOpen s x y a b C
  have ready : pos (.arr (.equality s a b) (E.iff (.ap x a) (.ap y b))) ∈ D := List.Mem.head _
  obtain ⟨v,hv,sv⟩ := actualOpenIff (d := q.raise 2) (s := s) (m := .relation) lower ready
    (List.Mem.tail _ (List.Mem.tail _ input)) out check
  let U := E.plug a 1 (relBody s x y)
  refine ⟨.allT s.level (.all s.level (relBody s x y)) a (.allT s.level U b v),?_,?_⟩
  · unfold opening
    change (openIff _ _ _ _ _ _ _ _ _ D next).bind _ = _
    rw [hv]
    rfl
  · refine .allT _ _ _ root aOK (.allT _ _ _ (List.Mem.head _) bOK ?_)
    change Shape k rank (pos (E.plug b 0 U)::pos (.all s.level U)::C) v _
    rw [show E.plug b 0 U = E.arr (.equality s a b) (E.iff (.ap x a) (.ap y b)) from
      openPair hx hy (closedOfOK aOK) (closedOfOK bOK)]
    exact sv

theorem pointLegal {k rank : Nat} {s : SortTy} {x y b : E} {C : Br} {q : Desc}
    {rev : Bool} {next : Continue} {p : Sketch} {rs : List Request}
    (lower : s.level < rank) (hx : ClosedAt 0 x) (hy : ClosedAt 0 y)
    (bOK : OK k [] b (.obj s.level))
    (root : pos (diagonal s x y) ∈ C)
    (input : pos (if rev then .ap y b else .ap x b) ∈ C)
    (out : next (routeRoof (.guard s b) x b y b rev (afterPoint s x y b C)) = some p)
    (check : Shape k rank (routeRoof (.guard s b) x b y b rev (afterPoint s x y b C)) p rs) :
    ∃ u, point s x y b q rev C next = some u ∧
      Shape k rank C u (aperture (.guard s b) s x b y b (q.raise 1) .good (afterPoint s x y b C)::rs) := by
  let D := afterPoint s x y b C
  have ready : pos (.arr (.guard s b) (E.iff (.ap x b) (.ap y b))) ∈ D := List.Mem.head _
  obtain ⟨v,hv,sv⟩ := actualOpenIff (d := q.raise 1) (s := s) (m := .good) lower ready
    (List.Mem.tail _ input) out check
  refine ⟨.allT s.level (pointBody s x y) b v,?_,?_⟩
  · unfold point
    change (openIff _ _ _ _ _ _ _ _ _ D next).bind _ = _
    rw [hv]
    rfl
  · refine .allT _ _ _ root bOK ?_
    rw [atPoint hx hy (closedOfOK bOK)]
    exact sv

end StockDiagonalOpeningPoint
