import PRAL2BridgeMathlib436.LiteralArithBooleanModel

/-! Inversion of the actual validity testers in arbitrary PRA models.
This works at nonstandard codes; it does not decode into host syntax ASTs. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.ModelArithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

inductive TermCase (n : M) : Prop where
  | var (x : M) : n=codeOneM 0 x → TermCase n
  | zero : n=codeOneM 1 Z → TermCase n
  | succ (x : M) : n=codeOneM 2 x → termHeightM x≠Z → TermCase n
  | bin (tag : Nat) (x y : M) : (tag=3∨tag=4) → n=codeTwoM tag x y →
      termHeightM x≠Z → termHeightM y≠Z → TermCase n

theorem termCase (n : M) (h:termHeightM n≠Z) : TermCase n := by
  have decode : n=pairN (F n) (G n):=(decodePair n).symm
  have dec2 : G n=pairN (F (G n)) (G (G n)):=(decodePair (G n)).symm
  by_cases t0:F n=lit 0
  · exact .var (G n) (decode.trans (by rw [t0];rfl))
  by_cases t1:F n=lit 1
  · have eq : G n=Z := by
      by_contra ne
      rw [termHeightUnfold] at h
      simp only [termHeightStepPR,isTagValue,t1,show (lit 1:M)≠lit 0 from fun e=>by have :=litInjective 1 0 e;omega,ite_false,ite_true,chooseE,bodyValue,constE,Equations.zero,condNZ ne] at h
      exact h rfl
    exact .zero (decode.trans (by rw [t1,eq];rfl))
  by_cases t2:F n=lit 2
  · have eq : n=codeOneM 2 (G n):=decode.trans (by rw [t2];rfl)
    exact .succ (G n) eq ((termSuccValid _).mp (eq ▸ h))
  by_cases t3:F n=lit 3
  · have eq : n=codeTwoM 3 (F (G n)) (G (G n)) := decode.trans (by rw [t3];exact congrArg (pairN (lit 3)) dec2)
    obtain ⟨a,b⟩:=(termBinaryValid 3 (Or.inl rfl) _ _).mp (eq ▸ h)
    exact .bin 3 _ _ (Or.inl rfl) eq a b
  by_cases t4:F n=lit 4
  · have eq : n=codeTwoM 4 (F (G n)) (G (G n)) := decode.trans (by rw [t4];exact congrArg (pairN (lit 4)) dec2)
    obtain ⟨a,b⟩:=(termBinaryValid 4 (Or.inr rfl) _ _).mp (eq ▸ h)
    exact .bin 4 _ _ (Or.inr rfl) eq a b
  rw [termHeightUnfold] at h
  simp only [termHeightStepPR,isTagValue,t0,t1,t2,t3,t4,ite_false,Equations.zero] at h
  exact False.elim (h rfl)

inductive FormulaCase (n : M) : Prop where
  | atomic (tag : Nat) (x y : M) : (tag=0∨tag=1) → n=codeTwoM tag x y →
      termHeightM x≠Z → termHeightM y≠Z → FormulaCase n
  | mem (x X : M) : n=codeTwoM 2 x X → termHeightM x≠Z → FormulaCase n
  | imp (x y : M) : n=codeTwoM 3 x y → formHeightM x≠Z → formHeightM y≠Z → FormulaCase n
  | neg (x : M) : n=codeOneM 4 x → formHeightM x≠Z → FormulaCase n
  | all (tag : Nat) (X p : M) : (tag=5∨tag=6) → n=codeTwoM tag X p → formHeightM p≠Z → FormulaCase n

theorem formulaCase (n : M) (h:formHeightM n≠Z) : FormulaCase n := by
  have decode : n=pairN (F n) (G n):=(decodePair n).symm
  have dec2 : G n=pairN (F (G n)) (G (G n)):=(decodePair (G n)).symm
  have codeEq (tag : Nat) (te:F n=lit tag) : n=codeTwoM tag (F (G n)) (G (G n)) :=
    decode.trans (by rw [te];exact congrArg (pairN (lit tag)) dec2)
  by_cases t0:F n=lit 0
  · obtain ⟨a,b⟩:=(formAtomicValid 0 (Or.inl rfl) _ _).mp (codeEq 0 t0 ▸ h)
    exact .atomic 0 _ _ (Or.inl rfl) (codeEq 0 t0) a b
  by_cases t1:F n=lit 1
  · obtain ⟨a,b⟩:=(formAtomicValid 1 (Or.inr rfl) _ _).mp (codeEq 1 t1 ▸ h)
    exact .atomic 1 _ _ (Or.inr rfl) (codeEq 1 t1) a b
  by_cases t2:F n=lit 2
  · exact .mem _ _ (codeEq 2 t2) ((formMemValid _ _).mp (codeEq 2 t2 ▸ h))
  by_cases t3:F n=lit 3
  · obtain ⟨a,b⟩:=(formImpValid _ _).mp (codeEq 3 t3 ▸ h)
    exact .imp _ _ (codeEq 3 t3) a b
  by_cases t4:F n=lit 4
  · have eq:n=codeOneM 4 (G n):=decode.trans (by rw [t4];rfl)
    exact .neg _ eq ((formNegValid _).mp (eq ▸ h))
  by_cases t5:F n=lit 5
  · exact .all 5 _ _ (Or.inl rfl) (codeEq 5 t5) ((formAllValid 5 (Or.inl rfl) _ _).mp (codeEq 5 t5 ▸ h))
  by_cases t6:F n=lit 6
  · exact .all 6 _ _ (Or.inr rfl) (codeEq 6 t6) ((formAllValid 6 (Or.inr rfl) _ _).mp (codeEq 6 t6 ▸ h))
  rw [formHeightUnfold] at h
  simp only [formHeightStepPR,isTagValue,t0,t1,t2,t3,t4,t5,t6,ite_false,Equations.zero] at h
  exact False.elim (h rfl)

#print axioms formulaCase
#print axioms termCase
end L2Logic.CodedOmega.Literal.ModelArithmetic
