import OrdinalAnalysisAdaptersPAClockReflection436.StackControlledSelection
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- Literal fixed-base iteration of the same fundamental sequence, not
the changing-parameter Hardy machine. -/
def fundIterPR : PR 3:=.recN (.proj 0) (one second (two dataPR (.proj 0) (.proj 3)))
def fundIter (t a n:M):M:=at3 fundIterPR t a n
theorem fundIterZero (a n:M):fundIter Z a n=a := by
  unfold fundIter at3 fundIterPR
  rw [Equations.recZ,Equations.proj];rfl
theorem fundIterSucc (t a n:M):fundIter (S t) a n=fundM (fundIter t a n) n := by
  unfold fundIter at3 fundIterPR
  rw [Equations.recS,oneE,twoE,Equations.proj,Equations.proj,gE];rfl
theorem fundIterAdd (t u a n:M):fundIter (t⊕ₚu) a n=fundIter u (fundIter t a n) n := by
  apply Model.induction (fun u=>fundIter (t⊕ₚu) a n=fundIter u (fundIter t a n) n) (by unfold fundIter;pra_matrix)
  · rw [addZ,fundIterZero]
  · intro j ih;rw [addS,fundIterSucc,ih,fundIterSucc]
theorem fundIterLivePrior (t a n:M)(h:fundIter (S t) a n≠Z):fundIter t a n≠Z := by
  intro e;apply h;rw [fundIterSucc,e,fundZero]
theorem fundIterPrefixLive (t a p n:M)(h:fundIter t a n≠Z):
    fundIter t (appendM p a) n=appendM p (fundIter t a n) := by
  apply Model.induction (fun t=>fundIter t a n≠Z → fundIter t (appendM p a) n=appendM p (fundIter t a n))
    (by unfold fundIter appendM;pra_matrix) ?_ ?_ t h
  · intro _;rw [fundIterZero,fundIterZero]
  · intro i ih live
    have hp:=fundIterLivePrior i a n live
    rw [fundIterSucc,ih hp,fundAppend _ _ _ hp,fundIterSucc]

def zeroFundTest : PR 2:=eqIf (three fundIterPR (.proj 0) (one first (.proj 1)) (one second (.proj 1))) .zero (constant 1) .zero
theorem zeroFundTestExact (t a n:M):at2 zeroFundTest t (pairN a n)=O↔fundIter t a n=Z := by
  unfold zeroFundTest at2
  simp only [eqIfE',threeE,oneE,Equations.proj,Equations.zero,constE,fE,gE]
  change (if fundIter t (F (pairN a n)) (G (pairN a n))=Z then O else Z)=O↔_
  rw [fstPair,sndPair]
  by_cases h:fundIter t a n=Z <;> simp [h,show (Z:M)≠O from fun h=>Equations.nz _ h.symm]
def firstFundZero (t a n:M):M:=at2 (selectWithin zeroFundTest) t (pairN a n)
theorem firstFundZeroExact (t a n:M)(h:fundIter t a n=Z):
    let j:=firstFundZero t a n
    j≤ₚt∧fundIter j a n=Z∧(∀ i:M,i<ₚj→fundIter i a n≠Z) := by
  dsimp only
  have ok:at2 zeroFundTest t (pairN a n)=O:=(zeroFundTestExact _ _ _).mpr h
  have sel:=selectWithinModel zeroFundTest t (pairN a n) ok
  change at2 (leastAccept zeroFundTest) (firstFundZero t a n) (pairN a n)=O at sel
  obtain ⟨good,early⟩:=(leastAcceptModelLocal _ _ _).mp sel
  refine ⟨?_,(zeroFundTestExact _ _ _).mp good,?_⟩
  · rcases leOrLt (firstFundZero t a n) t with e|e
    · exact e
    · exact False.elim (earlierRejects _ _ _ _ ok e early)
  · intro i hi hz
    exact earlierRejects _ _ _ _ ((zeroFundTestExact _ _ _).mpr hz) hi early
/-- Appending a literal CNF prefix transports any known finite
fixed-base descent witness. At zero, stop at the first zero, rather
than erroneously step past the prefix. -/
theorem fundIterPrefixReceipt (t a b p n:M)(h:fundIter t a n=b):
    ∃ j:M,j≤ₚt∧fundIter j (appendM p a) n=appendM p b := by
  by_cases bz:b=Z
  · rw [bz] at h ⊢
    have e:=firstFundZeroExact t a n h
    dsimp only at e
    refine ⟨firstFundZero t a n,e.1,?_⟩
    rcases casesZS (firstFundZero t a n) with z|⟨i,z⟩
    · have az:a=Z:=by rw [z,fundIterZero] at e;exact e.2.1
      rw [z,fundIterZero,az]
    · have live:=e.2.2 i (z ▸ leR _)
      have hz:fundIter (S i) a n=Z:=z ▸ e.2.1
      rw [z,fundIterSucc,fundIterPrefixLive _ _ _ _ live,fundAppend _ _ _ live,←fundIterSucc,hz]
  · exact ⟨t,leR _,by rw [fundIterPrefixLive _ _ _ _ (h ▸ bz),h]⟩
#print axioms fundIterPrefixReceipt
end Aperture.PRA.LiteralDiagonal.Model
