import OrdinalAnalysisAdaptersPAClockReflection436.DynamicHardyReceipt
import OrdinalAnalysisAdaptersPAClockReflection436.StackChallenge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
def boundaryTest :PR 2:=
  let a:=one first (.proj 1)
  let n:=one second (.proj 1)
  eqIf (two rawLess a (one rankPR (two runPR (.proj 0) n))) (constant 1) .zero (constant 1)
def entry (t a n:M):M:=at2 (selectWithin boundaryTest) t (pairN a n)
theorem boundaryExact (i a n:M):at2 boundaryTest i (pairN a n)=O↔lessM a (diagonalRank n i)≠O:=by
  unfold boundaryTest at2
  simp only [eqIfE',twoE,oneE,Equations.proj,fE,gE,constE,Equations.zero]
  change (if lessM (F (pairN a n)) (diagonalRank (G (pairN a n)) i)=O then Z else (O:M))=O↔_
  rw [fstPair,sndPair]
  split <;> simp_all [show (Z:M)≠(O:M) from fun e=>Equations.nz _ e.symm]
theorem entryBound (t a n:M)(h:lessM a (diagonalRank n t)≠O):
    entry t a n≤ₚt∧lessM a (diagonalRank n (entry t a n))≠O∧
    ∀i:M,i<ₚentry t a n→lessM a (diagonalRank n i)=O := by
  have ok:at2 boundaryTest t (pairN a n)=O:=(boundaryExact _ _ _).mpr h
  have sel:=selectWithinModel boundaryTest t (pairN a n) ok
  change at2 (leastAccept boundaryTest) (entry t a n) (pairN a n)=O at sel
  obtain ⟨good,early⟩:=(leastAcceptModelLocal _ _ _).mp sel
  refine ⟨?_,(boundaryExact _ _ _).mp good,?_⟩
  · rcases leOrLt (entry t a n) t with e|e
    · exact e
    · exact False.elim (earlierRejects _ _ _ _ ok e early)
  · intro i hi
    by_contra ne
    exact earlierRejects _ _ _ _ ((boundaryExact _ _ _).mpr ne) hi early
/-- Actual numerical entry into an arbitrary valid, norm-bounded initial
ordinal from a supplied terminating diagonal run. This is a bounded PR
first crossing of the literal comparison, and equals the target exactly. -/
theorem initialEntry (t a n:M)(ha:validM a=O)(norm:normM a≤ₚn)
    (initial:lessM a (diagonalRank n Z)=O)(term:at2 remainingPR n t=Z):
    entry t a n≤ₚt∧diagonalRank n (entry t a n)=a∧n≤ₚdiagonalValue n (entry t a n):=by
  have stop:diagonalRank n t=Z:=by
    rw [remainingModel] at term
    unfold diagonalRank;rw [rankExact,term,reverseZero]
  have h:=entryBound t a n (by rw [stop,lessZeroRight];exact fun e=>Equations.nz _ e.symm)
  let j:=entry t a n
  change j≤ₚt∧lessM a (diagonalRank n j)≠O∧_ at h
  rcases casesZS j with z|⟨i,z⟩
  · rw [z] at h;exact False.elim (h.2.1 initial)
  · have prev:=h.2.2 i (show i<ₚj from by rw [z];exact leR _)
    let s:=at2 runPR i n
    have live:F s≠Z:=by
      intro e
      change lessM a (rankM s)=O at prev
      rw [rankExact,e,reverseZero,lessZeroRight] at prev
      exact Equations.nz _ prev.symm
    have step:diagonalRank n (S i)=fundM (diagonalRank n i) (diagonalValue n i):=by
      unfold diagonalRank diagonalValue
      rw [runModelSucc,hardyRankStep _ live]
    have f:=fundBound (diagonalRank n i) a (diagonalValue n i) (diagonalRankValid n i) ha prev (leTrans norm (diagonalValueGe n i))
    have eq:diagonalRank n j=a:=by
      rw [z,step]
      rcases f with lt|e
      · have no:=h.2.1;rw [z,step] at no;exact False.elim (no lt)
      · exact e.2.symm
    exact ⟨h.1,eq,diagonalValueGe _ _⟩

/-- The exact existing challenge selector has a valid actual initial rank
entry on every terminal original run; no new challenge is substituted. -/
theorem challengeEntry (t a base:M)(ha:validM a=O)
    (term:at2 remainingPR (challengeFor a base) t=Z):
    let n:=challengeFor a base
    entry t a n≤ₚt∧diagonalRank n (entry t a n)=a∧base≤ₚdiagonalValue n (entry t a n):=by
  dsimp only
  have h:=initialEntry t a (challengeFor a base) ha (challengeNormLe _ _) (challengeInitial _ _ ha) term
  exact ⟨h.1,h.2.1,leTrans (challengeBaseLe _ _) h.2.2⟩
#print axioms initialEntry
#print axioms challengeEntry
end Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
