import OrdinalAnalysisAdaptersPAModel436.PALeafProofConstructorModel
import OrdinalAnalysisAdaptersPAModel436.PASafeNumeralsModel
import PRALogic.ModelAutomation.StandardNumerals

/-! Literal proof-code specialization at arbitrary model numerals.
The output is the original checked all-elimination leaf followed by
the original checked modus ponens constructor. The formula is exactly
the original capture-safe numeric substitution. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option warningAsError true
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
variable {M : Type} [Ops M] [Aperture.PRA.Model M] {k : Nat}

def numeralAt (n : PR k) : PR k := one numeralCanonical n

def instNumeralForm (x p n : PR k) := mkSubst p x (numeralAt n)

def instNumeralProof (x p c n : PR k) : PR k :=
  mpProof (mkAll x p) (instNumeralForm x p n)
    (allElimProof x (numeralAt n) p) c

theorem numeralAtValid (n : PR k) (v : Fin k→M) :
    VTerm (Aperture.PRA.eval (numeralAt n) v) := by
  rw [numeralAt,oneE]
  exact numeralValid _

theorem numeralAtRaw (n : PR k) (v : Fin k→M) :
    G (Aperture.PRA.eval (numeralAt n) v) = at1 numeralRaw (Aperture.PRA.eval n v) := by
  rw [numeralAt,oneE]
  change G (at1 numeralCanonical (Aperture.PRA.eval n v)) = _
  unfold numeralCanonical at1
  rw [canonTE,sndPair,oneE,Equations.proj]
  rfl

theorem instNumeralValid (x p c n : PR k) (v : Fin k→M)
    (hp : VForm (Aperture.PRA.eval p v))
    (hc : VProof (Aperture.PRA.eval c v) (Aperture.PRA.eval (mkAll x p) v)) :
    VProof (Aperture.PRA.eval (instNumeralProof x p c n) v)
      (Aperture.PRA.eval (instNumeralForm x p n) v) := by
  have ht := numeralAtValid n v
  have hs : at2 safePR (G (Aperture.PRA.eval p v))
      (pairN (Aperture.PRA.eval x v) (G (Aperture.PRA.eval (numeralAt n) v))) ≠ Z := by
    rw [numeralAtRaw,safeNumeral _ _ _ ((vFormIff _).mp hp).2]
    exact Equations.nz _
  exact mpProofValid _ _ _ _ v (allElimProofValid x (numeralAt n) p v ht hp hs)
    hc (validSubst p x (numeralAt n) v hp ht)

theorem instNumeralFormRaw (x p n : PR k) (v : Fin k→M) :
    G (Aperture.PRA.eval (instNumeralForm x p n) v) =
    at2 formSubPR (G (Aperture.PRA.eval p v))
      (pairN (Aperture.PRA.eval x v) (at1 numeralRaw (Aperture.PRA.eval n v))) := by
  rw [instNumeralForm,mkSubst,canonFE,sndPair,subst,twoE,pairE,rawModel,rawModel,numeralAtRaw]

#print axioms numeralAtValid
#print axioms instNumeralValid
#print axioms instNumeralFormRaw
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
