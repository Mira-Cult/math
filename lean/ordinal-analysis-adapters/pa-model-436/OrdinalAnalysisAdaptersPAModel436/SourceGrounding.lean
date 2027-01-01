import OrdinalAnalysisAdaptersPAModel436.PAModelSubCommuteAbsent
import OrdinalAnalysisAdaptersPAModel436.PASafeNumeralsModel
import OrdinalAnalysisAdaptersPAModel436.PALogicalSize
import OrdinalAnalysisAdaptersPAModel436.PAModelFreePreserved
import OrdinalAnalysisAdaptersPAModel436.PAModelFreeRemoved
import PRALogic.ModelAutomation.WordIndex

/-! Ground the original PA formula by actual packed-environment numeral
substitution, without changing bound names or identifying distinct raw codes. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA.Packed.WordIndex Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.Spec.PA.NumericSyntax
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] formHeightPR formSubPR termHeightPR freePR numeralRaw wordGetDPR logicalSizePR

def groundRangeStep : PR 4 :=
  two formSubPR (.proj 0)
    (Aperture.Code.pair (.proj 1) (one numeralRaw (two wordGetDPR (.proj 1) (.proj 3))))

/-- Inputs: count, original raw formula, packed numerical environment. -/
def groundRangePR : PR 3 := .recN (.proj 0) groundRangeStep

def groundExceptStep : PR 4 :=
  eqIf (.proj 1) (one second (.proj 3)) (.proj 0)
    (two formSubPR (.proj 0)
      (Aperture.Code.pair (.proj 1)
        (one numeralRaw (two wordGetDPR (.proj 1) (one first (.proj 3))))))

/-- Inputs: count, original raw formula, pair(environment,excluded slot). -/
def groundExceptRangePR : PR 3 := .recN (.proj 0) groundExceptStep

abbrev groundRange (k a e:M) := at3 groundRangePR k a e
abbrev groundExceptRange (k a e x:M) := at3 groundExceptRangePR k a (pairN e x)
abbrev groundSub (i n a:M) := at2 formSubPR a (pairN i (at1 numeralRaw n))

theorem groundRangeZero (a e:M):groundRange Z a e=a:=by
  unfold groundRange groundRangePR at3
  rw [Equations.recZ,Equations.proj]
  rfl

theorem groundExceptZero (a e x:M):groundExceptRange Z a e x=a:=by
  unfold groundExceptRange groundExceptRangePR at3
  rw [Equations.recZ,Equations.proj]
  rfl

theorem groundRangeSucc (k a e:M):groundRange (S k) a e=
    groundSub k (at2 wordGetDPR k e) (groundRange k a e):=by
  change eval groundRangePR (push (S k) (push a (push e Fin.elim0)))=_
  unfold groundRangePR
  rw [Equations.recS]
  unfold groundRangeStep
  simp only [twoE,pairE,oneE,Equations.proj]
  rfl

theorem groundExceptSucc (k a e x:M):groundExceptRange (S k) a e x=
    if k=x then groundExceptRange k a e x else
      groundSub k (at2 wordGetDPR k e) (groundExceptRange k a e x):=by
  change eval groundExceptRangePR (push (S k) (push a (push (pairN e x) Fin.elim0)))=_
  unfold groundExceptRangePR
  rw [Equations.recS]
  unfold groundExceptStep
  simp only [eqIfE',oneE,twoE,pairE,Equations.proj]
  change (if k=G (pairN e x) then groundExceptRange k a e x else
    groundSub k (at2 wordGetDPR k (F (pairN e x))) (groundExceptRange k a e x))=_
  rw [sndPair,fstPair]

theorem groundSubValid (i n a:M) (h:at1 formHeightPR a≠Z):
    at1 formHeightPR (groundSub i n a)≠Z :=
  formSubHeight i _ (by rw [numeralHeight];exact Equations.nz _) a h

theorem groundRangeValid (a e:M)(h:at1 formHeightPR a≠Z):
    ∀ k:M,at1 formHeightPR (groundRange k a e)≠Z:=by
  apply Aperture.PRA.Model.induction (fun k:M=>at1 formHeightPR (groundRange k a e)≠Z) (by pra_matrix)
  · rw [groundRangeZero];exact h
  · intro k ih;rw [groundRangeSucc];exact groundSubValid _ _ _ ih

theorem groundExceptValid (a e x:M)(h:at1 formHeightPR a≠Z):
    ∀ k:M,at1 formHeightPR (groundExceptRange k a e x)≠Z:=by
  apply Aperture.PRA.Model.induction (fun k:M=>at1 formHeightPR (groundExceptRange k a e x)≠Z) (by pra_matrix)
  · rw [groundExceptZero];exact h
  · intro k ih;rw [groundExceptSucc];split
    · exact ih
    · exact groundSubValid _ _ _ ih

theorem groundRangeSize (a e:M)(h:at1 formHeightPR a≠Z):
    ∀ k:M,at1 logicalSizePR (groundRange k a e)=at1 logicalSizePR a:=by
  apply Aperture.PRA.Model.induction (fun k:M=>at1 logicalSizePR (groundRange k a e)=at1 logicalSizePR a) (by pra_matrix)
  · rw [groundRangeZero]
  · intro k ih;rw [groundRangeSucc,logicalSizeSub _ _ _ (groundRangeValid a e h k),ih]

theorem groundExceptSize (a e x:M)(h:at1 formHeightPR a≠Z):
    ∀ k:M,at1 logicalSizePR (groundExceptRange k a e x)=at1 logicalSizePR a:=by
  apply Aperture.PRA.Model.induction (fun k:M=>at1 logicalSizePR (groundExceptRange k a e x)=at1 logicalSizePR a) (by pra_matrix)
  · rw [groundExceptZero]
  · intro k ih;rw [groundExceptSucc];split
    · exact ih
    · rw [logicalSizeSub _ _ _ (groundExceptValid a e x h k),ih]

#print axioms groundRangeSize
#print axioms groundExceptSize
end PALogic.Spec.PA.NumericSyntax.Model
