import PRALogic.ModelAutomation.StandardNumerals
import PRAL2BridgeMathlib436.LiteralNumeralModel
import PRAL2BridgeMathlib436.LiteralFormulaSubstitutionModel
import PRAL2BridgeMathlib436.LiteralTermSubstitutionModel

/-! Standard syntax codes denote precisely the associated constructor
codes in arbitrary PRA models. The replacement numeral may itself be
nonstandard. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.ModelArithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open PALogic.Spec.PA L2Logic.L2
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem litPair (x y : Nat) : (lit (L2Logic.CodedOmega.pair x y):M)=pairN (lit x) (lit y) := by
  have h:=evalStandard (M:=M) (Aperture.Code.pair (.proj 0 : PR 2) (.proj 1)) (cons x (cons y Fin.elim0))
  rw [pairE,Equations.proj,Equations.proj] at h
  rw [Aperture.Code.runPair,PR.eval,PR.eval] at h
  exact h.symm

theorem litCodeOne (tag x : Nat) : (lit (L2Logic.CodedOmega.pair tag x):M)=codeOneM tag (lit x) :=
  litPair _ _

theorem litCodeTwo (tag x y : Nat) : (lit (L2Logic.CodedOmega.pair tag (L2Logic.CodedOmega.pair x y)):M)=codeTwoM tag (lit x) (lit y) := by
  rw [litPair,litPair]
  rfl

theorem fixedTermValid (t : PALogic.Spec.PA.Term) : termHeightM (lit (termCode t):M)≠Z := by
  induction t with
  | var x=>rw [termCode,litCodeOne];exact termVarValid _
  | zero=>rw [termCode,litCodeOne];exact termZeroValid
  | succ t ih=>rw [termCode,litCodeOne];exact (termSuccValid _).mpr ih
  | add t u ih jh=>rw [termCode,litCodeTwo];exact (termBinaryValid 3 (Or.inl rfl) _ _).mpr ⟨ih,jh⟩
  | mul t u ih jh=>rw [termCode,litCodeTwo];exact (termBinaryValid 4 (Or.inr rfl) _ _).mpr ⟨ih,jh⟩

theorem fixedFormValid (p : L2.Form) : formHeightM (lit (formCode p):M)≠Z := by
  induction p with
  | eq t u=>rw [formCode,litCodeTwo];exact (formAtomicValid 0 (Or.inl rfl) _ _).mpr ⟨fixedTermValid _,fixedTermValid _⟩
  | lt t u=>rw [formCode,litCodeTwo];exact (formAtomicValid 1 (Or.inr rfl) _ _).mpr ⟨fixedTermValid _,fixedTermValid _⟩
  | mem t X=>rw [formCode,litCodeTwo];exact (formMemValid _ _).mpr (fixedTermValid _)
  | imp p q ih jh=>rw [formCode,litCodeTwo];exact (formImpValid _ _).mpr ⟨ih,jh⟩
  | neg p ih=>rw [formCode,litCodeOne];exact (formNegValid _).mpr ih
  | all0 x p ih=>rw [formCode,litCodeTwo];exact (formAllValid 5 (Or.inl rfl) _ _).mpr ih
  | all1 x p ih=>rw [formCode,litCodeTwo];exact (formAllValid 6 (Or.inr rfl) _ _).mpr ih

theorem numeralOccursM (x n : M) : occursM x (numeralM n)=Z := by
  apply Model.induction (fun i=>occursM x (numeralM i)=Z)
  · unfold occursM numeralM;pra_matrix
  · rw [numeralZeroM,occursZero]
  · intro i ih
    rw [numeralSuccM,occursSucc,ih]

theorem fixedTermSubNoVar (t : PALogic.Spec.PA.Term) (x : Nat) (v : M) (h:x∉t.vars) :
    subTermM (lit x) v (lit (termCode t))=lit (termCode t) := by
  induction t with
  | var i=>
    have ne:x≠i:=by simpa [PALogic.Spec.PA.Term.vars] using h
    rw [termCode,litCodeOne,subTermVar]
    have neq:(lit x:M)≠lit i:=fun e=>ne (litInjective _ _ e)
    rw [ite_eq_right neq]
  | zero=>rw [termCode,litCodeOne];exact subTermZero _ _
  | succ t ih=>rw [termCode,litCodeOne,subTermSucc,ih h]
  | add t u ih jh=>
    simp only [PALogic.Spec.PA.Term.vars,List.mem_append,not_or] at h
    rw [termCode,litCodeTwo,subTermBin 3 (Or.inl rfl),ih h.1,jh h.2]
  | mul t u ih jh=>
    simp only [PALogic.Spec.PA.Term.vars,List.mem_append,not_or] at h
    rw [termCode,litCodeTwo,subTermBin 4 (Or.inr rfl),ih h.1,jh h.2]

theorem fixedFormulaSafeNumeral (p : L2.Form) (x : Nat) (n : M) :
    safeM true (lit x) (numeralM n) (lit (formCode p))=O := by
  induction p with
  | eq t u=>rw [formCode,litCodeTwo];exact safeAtomic true 0 (by decide) _ _ _ _
  | lt t u=>rw [formCode,litCodeTwo];exact safeAtomic true 1 (by decide) _ _ _ _
  | mem t X=>rw [formCode,litCodeTwo];exact safeAtomic true 2 (by decide) _ _ _ _
  | imp p q ih jh=>
    rw [formCode,litCodeTwo,safeImp,ih,ite_eq_right (show (O:M)≠Z from Equations.nz Z),jh]
  | neg p ih=>rw [formCode,litCodeOne,safeNeg,ih]
  | all0 y p ih=>
    rw [formCode,litCodeTwo,safeAll true 5 (Or.inl rfl)]
    simp [numeralOccursM,ih]
  | all1 y p ih=>
    rw [formCode,litCodeTwo,safeAll true 6 (Or.inr rfl)]
    simp [ih]

#print axioms fixedFormValid
#print axioms numeralOccursM
#print axioms fixedTermSubNoVar
#print axioms fixedFormulaSafeNumeral
end L2Logic.CodedOmega.Literal.ModelArithmetic
