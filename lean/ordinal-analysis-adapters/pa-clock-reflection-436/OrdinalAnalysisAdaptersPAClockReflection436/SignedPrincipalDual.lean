import OrdinalAnalysisAdaptersPAClockReflection436.SignedCutRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
theorem flipPos (a:M):flipM (rawPos a)=rawNeg a:=flipZero a
theorem flipNeg (a:M):flipM (rawNeg a)=rawPos a:=flipOne a
theorem flipValid (p:M)(h:signedValid p):signedValid (flipM p) := by
  rcases (signedValidExact p).mp h with ⟨z|o,hv⟩|z|z
  · rw [←decodePair p,z,flipZero]
    exact (validNeg _).mpr hv
  · rw [←decodePair p,o,flipOne]
    exact (validPos _).mpr hv
  · rw [←decodePair p,z,flipTwo,signedValidExact,fstPair]; exact .inr (.inr rfl)
  · rw [←decodePair p,z,flipThree,signedValidExact,fstPair]; exact .inr (.inl rfl)

def viewTag (p i:M):M:=F (principalM p i)
def viewLeft (p i:M):M:=F (G (principalM p i))
def viewRight (p i:M):M:=G (G (principalM p i))

/-- A principal proof redex for the actual signed implication:
the disjunctive proof adds both formulas; the conjunctive proof
supplies exactly their duals, at the same branch index. -/
theorem implicationPrincipalPair (a b i:M) :
    let p:=rawPos (pairN (lit 3) (pairN a b))
    viewTag p i=lit 2∧viewTag (flipM p) i=O∧
    viewLeft (flipM p) i=flipM (viewLeft p i)∧
    viewRight (flipM p) i=flipM (viewRight p i) := by
  dsimp only
  rw [flipPos]
  simp only [viewTag,viewLeft,viewRight,principalImpPos,principalImpNeg,pv,fstPair,sndPair,flipPos,flipNeg]
  repeat' first | rfl | constructor
theorem quantifierPrincipalPair (x a i:M) :
    let p:=rawNeg (pairN (lit 5) (pairN x a))
    viewTag p i=lit 4∧viewTag (flipM p) i=lit 3∧
    viewLeft (flipM p) i=flipM (viewLeft p i) := by
  dsimp only
  rw [flipNeg]
  simp only [viewTag,viewLeft,principalAllPos,principalAllNeg,pv,fstPair,sndPair,flipPos,flipNeg]
  repeat' first | rfl | constructor
theorem negationPrincipalPair (a i:M) :
    let p:=rawPos (pairN (lit 4) a)
    viewTag p i=lit 5∧viewTag (flipM p) i=lit 5∧
    viewLeft (flipM p) i=flipM (viewLeft p i) := by
  dsimp only
  rw [flipPos]
  simp only [viewTag,viewLeft,principalNegPos,principalNegNeg,pv,fstPair,sndPair,flipPos,flipNeg]
  repeat' first | rfl | constructor

#print axioms flipValid
#print axioms implicationPrincipalPair
#print axioms quantifierPrincipalPair
#print axioms negationPrincipalPair
end PALogic.Spec.PA.Signed
