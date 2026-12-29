import SourceProofTransport.Source.StockNatExposurePass

/-! The additional base descriptor demanded by moved higher-set covariance:
a compound authored Nat argument is not required to have a pre-existing
Number sign. Its individual old Nat variable guard rows are checked. -/
namespace StockHigherCovNatTermBase
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf StockLowerNatSupport StockPreparedNatPair
open StockNatExposurePass

def termPass {k off : Nat} {C : Br} (p : NatTerm)
    (guard : Base k ⟨p.authored,p.values,(p.raise off).basis⟩ C)
    (typed : OK k [] p.value (.obj 0)) :
    Pass k C (.natTermSelf p) off p.value p.value where
  before := []
  view := ⟨.term (p.raise off),.term (p.raise off),.refl p.value⟩
  wrap := id
  well := id
  pl := .term (p.raise off) rfl guard
  pr := .term (p.raise off) rfl guard
  oriented := rfl
  line := decide_eq_true typed.check
  shape := fun _ h => h
  exact := fun f => by
    rw [expose.eq_3]
    let n := NumSupport.term (p.raise off)
    change f C ⟨n,n,.refl p.value⟩ = (f C ⟨n,n,.refl p.value⟩).bind some
    cases f C ⟨n,n,.refl p.value⟩ <;> rfl

theorem admitted {k : Nat} {r : Request} {p : NatTerm} {G : E}
    (hk : 1 < k) (s : r.sort = .nat) (d : r.d = .natTermSelf p)
    (fmt : goal .nat r.mode p.value p.value = some G)
    (wf : well k r.roof = true) (row : r.roof[r.negativePort]? = some (neg G))
    (guard : Base k ⟨p.authored,p.values,(p.raise 0).basis⟩ r.roof)
    (ty : OK k [] p.value (.obj 0)) :
    ∃ t, StockBucketTinyProof.NatPremises k r t := by
  have P : Pass k r.roof r.d 0 p.value p.value := by rw [d]; exact termPass p guard ty
  have en : r.d.ends = some (p.value,p.value) := by rw [d]; rfl
  exact (preparePass hk s en fmt wf row P ty ty).2

end StockHigherCovNatTermBase
