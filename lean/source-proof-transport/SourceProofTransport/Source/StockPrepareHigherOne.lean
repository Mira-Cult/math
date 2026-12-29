import SourceProofTransport.Source.StockBucketOrderedFill

/-! Single exact downward preparation edge. All child request syntax is
already determined by the dry Shape before any signed proof is filled. -/
namespace StockPrepareHigherOne
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf StockTermRelationBuckets StockBucketOrderedFill

theorem one {k rank : Nat} {J : Job} {t : SortTy} {A B : Agenda}
    {S : List (List Cell)} {s : Sketch} {rs : List Request} {ids : List Job}
    (sort : J.request.sort = .set t)
    (level : J.request.sort.level = rank) (fit : rank < k)
    (prep : prepare k J.request = some s)
    (shape : Shape k rank J.request.roof s rs)
    (alloc : allocAll A rs = some (B,ids))
    (installed : push rank ⟨J,.higher s,ids⟩ B.sealed = some S) :
    prepareOne k rank A J = some {B with sealed := S} := by
  have legal : ¬ k ≤ rank := by omega
  have tag : t.level+1 = rank := by simpa [sort,SortTy.level] using level
  have collected := StockBucketRosterProof.collectOfRoster (shapeRoster shape)
  simp [prepareOne,sort,SortTy.level,tag,legal,prep,collected,alloc,installed]

end StockPrepareHigherOne
