import SourceProofTransport.Source.StockBucketOrderedFill
import SourceProofTransport.Source.StockLowerNatDiagonal

/-! A typed local actual openIff corridor, one positional hole allocated
before material checking. -/
namespace StockDiagonalOpenIff
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf StockBucketOrderedFill
open StockPALeavesSymbolicThree (leftT)
open StockPALeavesSymbolicSix (rightT)

theorem impTShape {k rank : Nat} {C : Br} {a b : E} {p q : Sketch} {rs ss : List Request}
    (port : pos (.arr a b) ∈ C)
    (l : Shape k rank (leftT a b C) p rs) (r : Shape k rank (rightT a b C) q ss) :
    Shape k rank C (impT' a b p q) (rs++ss) :=
  .notT (.conj a (.neg b)) port
    (.andF a (.neg b) (List.Mem.head _) l (.notF b (List.Mem.head _) r))

theorem useMethodLegal {k rank : Nat} {X a Y b : E} {C : Br} {f : Continue}
    {p : Sketch} {rs : List Request}
    (present : pos (.ap X a) ∈ C) (method : pos (.arr (.ap X a) (.ap Y b)) ∈ C)
    (result : f (rightT (.ap X a) (.ap Y b) C) = some p)
    (h : Shape k rank (rightT (.ap X a) (.ap Y b) C) p rs) :
    ∃ u, useMethod X a Y b C f = some u ∧ Shape k rank C u rs := by
  let x := E.ap X a
  let y := E.ap Y b
  have cl : (Tree.clash X a).check k (leftT x y C) = true := by
    have ha : pos x ∈ leftT x y C := List.Mem.tail _ (List.Mem.tail _ present)
    change (decide (pos x ∈ leftT x y C) && decide (neg x ∈ leftT x y C)) = true
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ha,decide_eq_true (List.Mem.head _)⟩
  refine ⟨impT' x y (.ready (.clash X a)) p,?_,?_⟩
  · unfold useMethod
    change (f (rightT x y C)).bind _ = _
    rw [result]
    rfl
  · exact impTShape method (.ready _ cl) h

def routeRoof (z x a y b : E) (rev : Bool) (C : Br) : Br :=
  let A := E.ap x a
  let B := E.ap y b
  let f := E.arr A B
  let g := E.arr B A
  let F := pos f::pos g::rightT z (.conj f g) C
  if rev then rightT B A F else rightT A B F

def aperture (z : E) (s : SortTy) (x a y b : E) (d : Desc) (m : Mode) (C : Br) : Request :=
  ⟨s,m,d.raise 2,leftT z (E.iff (.ap x a) (.ap y b)) C,0⟩

theorem actualOpenIff {k rank : Nat} {z x a y b : E} {s : SortTy} {d : Desc}
    {m : Mode} {rev : Bool} {C : Br} {next : Continue} {p : Sketch} {rs : List Request}
    (rankDrop : s.level < rank)
    (entry : pos (.arr z (E.iff (.ap x a) (.ap y b))) ∈ C)
    (input : pos (if rev then .ap y b else .ap x a) ∈ C)
    (go : next (routeRoof z x a y b rev C) = some p)
    (hp : Shape k rank (routeRoof z x a y b rev C) p rs) :
    ∃ u, openIff z s x a y b d m rev C next = some u ∧
      Shape k rank C u (aperture z s x a y b d m C::rs) := by
  let A := E.ap x a
  let B := E.ap y b
  let f := E.arr A B
  let g := E.arr B A
  let I := E.conj f g
  let G := pos f::pos g::rightT z I C
  let q := aperture z s x a y b d m C
  have choose : ∃ u, (if rev then useMethod y b x a G next else useMethod x a y b G next) = some u ∧
      Shape k rank G u rs := by
    have sh : ∀ d ∈ C, d ∈ G := fun d hd => List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hd))))
    cases rev
    · exact useMethodLegal (sh _ input) (List.Mem.head _) go hp
    · exact useMethodLegal (sh _ input) (List.Mem.tail _ (List.Mem.head _)) go hp
  obtain ⟨u,hu,hs⟩ := choose
  let out := impT' z I (.hole q) (.andT f g u)
  refine ⟨out,?_,?_⟩
  · cases rev
    · have yes : useMethod x a y b G next = some u := hu
      change (useMethod x a y b G next).bind _ = _
      rw [yes]
      rfl
    · have yes : useMethod y b x a G next = some u := hu
      change (useMethod y b x a G next).bind _ = _
      rw [yes]
      rfl
  · exact impTShape entry (.hole q rankDrop) (.andT f g (List.Mem.head _) hs)

end StockDiagonalOpenIff
