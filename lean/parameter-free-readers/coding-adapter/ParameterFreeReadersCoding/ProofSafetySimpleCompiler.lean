import ParameterFreeReadersCoding.ProofSafetyEnvironment
import ParameterFreeReadersCoding.ProofSafetyPrimitive
import ParameterFreeReadersCoding.ProofSafetyGroundSource
import ParameterFreeReadersCoding.SimpleReaderConfig
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 512
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives)
variable {B : Bank}
/-- The only remaining generic source-support lemma is the literal
runtime numerical Rec fundamental builder. -/
def RecSupport (B : Bank) : Prop :=
  ∀ (history : PR 2) (p : PR 3) (i n z st : Nat) (A : Formula) (e : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (allow : Nat→Bool),
    (recFundamentalCore history p i n z st A e ρ hB hi).leastAllowed allow=true
theorem SimpleTyped.source_safe (hRec : RecSupport B) (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    {Γ : List SimpleTy} {t : ParameterFreeReaders.Term} {A : SimpleTy} (d : SimpleTyped Γ t A)
    (e : NTerm) (ρ : Nat→NTerm) (allow : Nat→Bool) :
    (SimpleTyped.source history p i hB hi d e ρ).leastAllowed allow=true := by
  induction d generalizing e ρ with
  | var =>
    simp only [SimpleTyped.source]
    apply ND.weaken_safe
    apply variableFundamentalCore_safe
  | num =>
    simp only [SimpleTyped.source]
    apply ND.weaken_safe
    apply numeralFundamental_safe
  | draw =>
    simp only [SimpleTyped.source]
    apply ND.weaken_safe
    apply drawCompFundamental_safe
  | lam d ih=>
    simp only [SimpleTyped.source]
    apply useSequent_safe
    · apply lambdaFundamentalCore_safe
    · intro a ha
      singleton_roster_eq
      apply bodyHypFrom_safe
      exact ih
  | app d₁ d₂ ih₁ ih₂=>
    simp only [SimpleTyped.source]
    apply useSequent_safe
    · apply appFundamentalCore_safe
    · intro a ha
      split
      · subst a; exact ih₁ e ρ
      · singleton_roster_eq; exact ih₂ e ρ
  | prim d₁ d₂ ih₁ ih₂=>
    simp only [SimpleTyped.source]
    apply useSequent_safe
    · apply primFundamentalCore_safe
    · intro a ha
      split
      · subst a; exact ih₁ e ρ
      · singleton_roster_eq; exact ih₂ e ρ
  | recur dn dz ds ihn ihz ihs=>
    simp only [SimpleTyped.source]
    apply useSequent_safe
    · apply hRec
    · intro a ha
      split
      · subst a; exact ihn e ρ
      · split
        · subst a; exact ihz e ρ
        · singleton_roster_eq; exact ihs e ρ
attribute [simp] SimpleTyped.source_safe

theorem SimpleTyped.configSource_safe (hRec : RecSupport B) (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    {t : ParameterFreeReaders.Term} {A : SimpleTy} (d : SimpleTyped [] t A) (allow : Nat→Bool) :
    (d.configSource history p i hB hi).leastAllowed allow=true := by
  unfold SimpleTyped.configSource
  simp only [id]
  apply ND.impElim_safe
  · apply ND.allElim_safe
    apply compElim_safe
    · apply SimpleTyped.source_safe hRec
    · apply terminalGood_safe
  · apply ND.theoremIn_safe
    rfl
#print axioms SimpleTyped.configSource_safe
end ParameterFreeReaders.Buchholz.ID.Candidates
