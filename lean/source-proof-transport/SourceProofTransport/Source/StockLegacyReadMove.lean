import SourceProofTransport.Source.StockLegacyOpening
import SourceProofTransport.Source.StockLinkedNumberTotal

/-! Scoped method descriptor normalization only. The visible finite
roster is constructed before a lower Tree is supplied. -/
namespace StockLegacyReadMove
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget
open StockSealedRelation StockLegacyBucketShape
open StockLegacyIff StockLegacyOpening
open StockLinkedNumberTotal

structure Pass (k rank : Nat) (t : SortTy) (d : Desc) (off : Nat)
    (x y a b : E) (q : Desc) (rev : Bool) (C : Br) where
  roof : Br
  jobs : List Request
  extendsRoof : ∃ P, roof = P++C
  returned : pos (if rev then .ap x a else .ap y b) ∈ roof
  finishShape : ∀ {next : Continue} {p : Sketch} {rs : List Request},
    next roof = some p → Shape k rank roof p rs →
    ∃ u, move t d off a b q rev C next = some u ∧ Shape k rank C u (jobs++rs)

theorem afterOpenPrefix (t : SortTy) (x y a b : E) (rev : Bool) (C : Br) :
    ∃ P, routeRoof (.equality t a b) x a y b rev (afterOpen t x y a b C) = P++C := by
  refine ⟨routeRoof (.equality t a b) x a y b rev (afterOpen t x y a b []),?_⟩
  cases rev <;> rfl

def read {k rank : Nat} {t : SortTy} {x y a b : E} {C : Br} {q : Desc} {i off : Nat} {rev : Bool}
    (lower : t.level < rank) (hx : ClosedAt 0 x) (hy : ClosedAt 0 y)
    (aOK : OK k [] a (.obj t.level)) (bOK : OK k [] b (.obj t.level))
    (hit : C[off+i]? = some (pos (.equality (.set t) x y)))
    (input : pos (if rev then .ap y b else .ap x a) ∈ C) :
    Pass k rank t (.read x y i) off x y a b q rev C where
  roof := routeRoof (.equality t a b) x a y b rev (afterOpen t x y a b C)
  jobs := [aperture (.equality t a b) t x a y b (q.raise 2) .relation (afterOpen t x y a b C)]
  extendsRoof := afterOpenPrefix t x y a b rev C
  returned := by cases rev <;> exact List.Mem.head _
  finishShape := by
    intro next p rs go cert
    obtain ⟨u,act,shape⟩ := openingLegal (q := q) lower hx hy aOK bOK (memAt hit) input go cert
    have port : atPort C (off+i) (pos (.equality (.set t) x y)) = true := decide_eq_true hit
    exact ⟨u,by simp [move,port,act],shape⟩

end StockLegacyReadMove
