import SourceProofTransport.Source.StockDiagonalOpeningPoint

/-! Exact early two-demand material schedule for a diagonal descriptor,
before any lower material exists. Relative signed scopes and request
rosters differ in the two directions. -/
namespace StockDiagonalMoveTwo
open Z3Source RichGentzen RichGentzen.Signed
open StockGroundTarget StockSealedRelationTermSelf StockBucketOrderedFill
open StockDiagonalOpenIff StockDiagonalOpeningPoint

theorem afterOpenKeep {t : SortTy} {x y a b : E} {C : Br} {p : Signed} (h : p ∈ C) :
    p ∈ afterOpen t x y a b C := List.Mem.tail _ (List.Mem.tail _ h)
theorem afterPointKeep {t : SortTy} {x y b : E} {C : Br} {p : Signed} (h : p ∈ C) :
    p ∈ afterPoint t x y b C := List.Mem.tail _ h

theorem methodKeep {z x a y b : E} {C : Br} {p : Signed} (rev : Bool) (h : p ∈ C) :
    p ∈ routeRoof z x a y b rev C := by
  cases rev <;> exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (h))))))))

theorem methodNew (z x a y b : E) (C : Br) (rev : Bool) :
    pos (if rev then .ap x a else .ap y b) ∈ routeRoof z x a y b rev C := by
  cases rev <;> exact List.Mem.head _

def there (q : Desc) : Desc := .trans (.sym q) q

def afterFirst (t : SortTy) (x y a b : E) (rev : Bool) (C : Br) : Br :=
  if rev then routeRoof (.guard t b) x b y b true (afterPoint t x y b C)
  else routeRoof (.equality t a b) x a x b false (afterOpen t x x a b C)

def afterBoth (t : SortTy) (x y a b : E) (rev : Bool) (C : Br) : Br :=
  let D := afterFirst t x y a b rev C
  if rev then routeRoof (.equality t a b) x a x b true (afterOpen t x x a b D)
  else routeRoof (.guard t b) x b y b false (afterPoint t x y b D)

def jobs (t : SortTy) (x y a b : E) (q : Desc) (rev : Bool) (C : Br) : List Request :=
  let D := afterFirst t x y a b rev C
  if rev then
    [aperture (.guard t b) t x b y b ((there q).raise 1) .good (afterPoint t x y b C),
     aperture (.equality t a b) t x a x b ((q.raise (D.length-C.length)).raise 2) .relation
       (afterOpen t x x a b D)]
  else
    [aperture (.equality t a b) t x a x b (q.raise 2) .relation (afterOpen t x x a b C),
     aperture (.guard t b) t x b y b (((there q).raise (D.length-C.length)).raise 1) .good
       (afterPoint t x y b D)]

structure Delta (t : SortTy) (x y : E) (offset gi di : Nat) (C : Br) : Prop where
  good : C[offset+gi]? = some (pos (.guard (.set t) x))
  pointwise : C[offset+di]? = some (pos (diagonal t x y))

theorem actualForward {k rank : Nat} {t : SortTy} {x y a b : E} {q : Desc} {C : Br}
    {offset gi di : Nat} {next : Continue} {p : Sketch} {rs : List Request}
    (ids : Delta t x y offset gi di C) (lower : t.level < rank)
    (hx : ClosedAt 0 x) (hy : ClosedAt 0 y)
    (aOK : OK k [] a (.obj t.level)) (bOK : OK k [] b (.obj t.level))
    (input : pos (.ap x a) ∈ C)
    (got : next (afterBoth t x y a b false C) = some p)
    (checked : Shape k rank (afterBoth t x y a b false C) p rs) :
    ∃ u, move t (.diagonal x y gi di) offset a b q false C next = some u ∧
      Shape k rank C u (jobs t x y a b q false C ++ rs) := by
  let D := afterFirst t x y a b false C
  have keep : pos (diagonal t x y) ∈ D :=
    methodKeep false (afterOpenKeep (StockLinkedNumberTotal.memAt ids.pointwise))
  have result : pos (.ap x b) ∈ D := methodNew _ _ _ _ _ _ false
  obtain ⟨v,hv,sv⟩ := pointLegal (rev := false) (q := (there q).raise (D.length-C.length)) lower hx hy bOK keep result got checked
  let follow : Continue := fun H => point t x y b ((there q).raise (H.length-C.length)) false H next
  have go : follow D = some v := hv
  obtain ⟨u,hu,su⟩ := openingLegal (rev := false) (q := q) lower hx hx aOK bOK
    (StockLinkedNumberTotal.memAt ids.good) input go sv
  refine ⟨u,?_,su⟩
  have hg : atPort C (offset+gi) (pos (.guard (.set t) x)) = true := decide_eq_true ids.good
  have hi : atPort C (offset+di) (pos (diagonal t x y)) = true := decide_eq_true ids.pointwise
  simp only [move,hg,hi,Bool.and_self,ite_true,Bool.false_eq_true,ite_false]
  exact hu

theorem actualReverse {k rank : Nat} {t : SortTy} {x y a b : E} {q : Desc} {C : Br}
    {offset gi di : Nat} {next : Continue} {p : Sketch} {rs : List Request}
    (ids : Delta t x y offset gi di C) (lower : t.level < rank)
    (hx : ClosedAt 0 x) (hy : ClosedAt 0 y)
    (aOK : OK k [] a (.obj t.level)) (bOK : OK k [] b (.obj t.level))
    (input : pos (.ap y b) ∈ C)
    (got : next (afterBoth t x y a b true C) = some p)
    (checked : Shape k rank (afterBoth t x y a b true C) p rs) :
    ∃ u, move t (.diagonal x y gi di) offset a b q true C next = some u ∧
      Shape k rank C u (jobs t x y a b q true C ++ rs) := by
  let D := afterFirst t x y a b true C
  have keep : pos (.guard (.set t) x) ∈ D :=
    methodKeep true (afterPointKeep (StockLinkedNumberTotal.memAt ids.good))
  have result : pos (.ap x b) ∈ D := methodNew _ _ _ _ _ _ true
  obtain ⟨v,hv,sv⟩ := openingLegal (rev := true) (q := q.raise (D.length-C.length)) lower hx hx aOK bOK keep result got checked
  let follow : Continue := fun H => opening t x x a b (q.raise (H.length-C.length)) true H next
  have go : follow D = some v := hv
  obtain ⟨u,hu,su⟩ := pointLegal (rev := true) (q := there q) lower hx hy bOK
    (StockLinkedNumberTotal.memAt ids.pointwise) input go sv
  refine ⟨u,?_,su⟩
  have hg : atPort C (offset+gi) (pos (.guard (.set t) x)) = true := decide_eq_true ids.good
  have hi : atPort C (offset+di) (pos (diagonal t x y)) = true := decide_eq_true ids.pointwise
  simp only [move,hg,hi,Bool.and_self,ite_true]
  exact hu

end StockDiagonalMoveTwo
