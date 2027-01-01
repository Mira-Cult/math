import OriginalSeedRecoder.Transport.DriverReady
import PrimitiveDescent.Internal.DriverTerminal

/-! Original paired 0=1 Stock driver: exact all-stage physical
readiness, actual encoded nontermination, and strict decrease of the
literal marks. The terminal predicate is the actual zero stack
register, not the adapter's empty proof-finished relation. -/
set_option autoImplicit false
namespace StockDriverReady
open Z3Source Aperture.Bridge Aperture.Graded Aperture.Graded.PrimitiveDescent DescentReview
open Aperture.Code (unary loop)

def originalRun (x n : Nat) := loop (unary Encoded.next) n
  (unary Encoded.init (unary DescentReview.Raw.run01 x))

theorem sourceBodyReady (x : Nat)
    (h : unary (Q.uniformFor DescentReview.Native.falseSeq) x = 1) :
    ∃ (g d : Nat) (b : Raw.Body g d), unary DescentReview.Raw.run01 x = Encoded.seed b ∧
      ∀ n, Ready b start n := by
  obtain ⟨g,p,rfl,ok⟩ := (Read.raw_ok _ _).mp ((Q.uniformFor_ok _ _).mp h)
  let b := Source.body g (close01 p) (Syntax.reserve g (close01 p))
  exact ⟨g,_,b,DescentReview.Raw.seed_ok ok,contradictionReady g p ok⟩

theorem originalLive (x n : Nat)
    (h : unary (Q.uniformFor DescentReview.Native.falseSeq) x = 1) :
    liveRegister (originalRun x n) := by
  obtain ⟨g,d,b,e,hb⟩ := sourceBodyReady x h
  rw [originalRun,e]
  exact liveAccumulator b n (hb (n+1))

theorem originalPhysical (x n : Nat)
    (h : unary (Q.uniformFor DescentReview.Native.falseSeq) x = 1) :
    ∃ (g d : Nat) (b : Raw.Body g d), Ready b start (n+1) ∧
      originalRun x n = Encoded.capture b (after b start n) (word b start n).reverse ∧
      originalRun x (n+1) =
        Encoded.capture b (after b start (n+1)) (word b start (n+1)).reverse := by
  obtain ⟨g,d,b,e,hb⟩ := sourceBodyReady x h
  refine ⟨g,d,b,hb _,?_,?_⟩
  all_goals rw [originalRun,e,Encoded.initSpec,Encoded.many _ _ _ _ (hb _),List.append_nil]

theorem originalMarkLegal (x n : Nat)
    (h : unary (Q.uniformFor DescentReview.Native.falseSeq) x = 1) :
    unary Wide.literalValid (test Encoded.allGrades n (unary DescentReview.Raw.run01 x)) = 1 := by
  obtain ⟨g,d,b,e,hb⟩ := sourceBodyReady x h
  rw [e,Encoded.allSpec b n (hb n)]
  exact doubleLegal (policyLegal b start n (hb n))

theorem originalMarkStrict (x n : Nat)
    (h : unary (Q.uniformFor DescentReview.Native.falseSeq) x = 1) :
    test Wide.literal (test Encoded.allGrades (n+1) (unary DescentReview.Raw.run01 x))
      (test Encoded.allGrades n (unary DescentReview.Raw.run01 x)) = 1 := by
  obtain ⟨g,d,b,e,hb⟩ := sourceBodyReady x h
  rw [e]
  exact (Encoded.descent b n (hb (n+1))).2

#print axioms sourceBodyReady
#print axioms originalLive
#print axioms originalPhysical
#print axioms originalMarkLegal
#print axioms originalMarkStrict
end StockDriverReady
