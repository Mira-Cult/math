import SourceProofTransport.Source.StockLegacyBucketShape
namespace StockLegacyNegImp
open Z3Source RichGentzen RichGentzen.Signed StockLegacyBucketShape StockSealedRelation
open StockPALeavesSymbolicThree (rightF)
theorem negImpShape {k rank : Nat} {C : Br} {a b : E} {p : Sketch}
    {rs : List StockSealedRelation.Request} (h : neg (E.arr a b) ∈ C)
    (l : Shape k rank (rightF a b C) p rs) :
    Shape k rank C (impF' a b p) rs := by
  exact .notF (.conj a (.neg b)) h
    (.andT a (.neg b) (.head _) (.notT b (by simp) l))

end StockLegacyNegImp
