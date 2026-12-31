import PRAL2BridgeMathlib436.LiteralFixedSyntaxModel
import PRAL2BridgeMathlib436.LiteralFormulaScopeGuard

/-! Exact occurrence bounds for standard syntax codes in arbitrary PRA
models, including a possibly nonstandard queried variable index. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.ModelArithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open PALogic.Spec.PA L2Logic.L2
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem fixedTermOccurs (t : PALogic.Spec.PA.Term) (x : M) :
    occursM x (lit (termCode t))≠Z→∃ i∈t.vars,x=lit i := by
  induction t with
  | var i=>
    rw [termCode,litCodeOne,occursVar]
    by_cases h:x=lit i
    · exact fun _=>⟨i,by simp [PALogic.Spec.PA.Term.vars],h⟩
    · simp [h]
  | zero=>rw [termCode,litCodeOne]; change occursM x (codeOneM 1 Z)≠Z→_; rw [occursZero];simp
  | succ t ih=>rw [termCode,litCodeOne,occursSucc];exact ih
  | add t u ih jh=>
    rw [termCode,litCodeTwo,occursBin 3 (Or.inl rfl)]
    by_cases h:occursM x (lit (termCode t))=Z
    · rw [ite_eq_left h];intro q;obtain ⟨i,hi,e⟩:=jh q;exact ⟨i,List.mem_append_right _ hi,e⟩
    · intro _;obtain ⟨i,hi,e⟩:=ih h;exact ⟨i,List.mem_append_left _ hi,e⟩
  | mul t u ih jh=>
    rw [termCode,litCodeTwo,occursBin 4 (Or.inr rfl)]
    by_cases h:occursM x (lit (termCode t))=Z
    · rw [ite_eq_left h];intro q;obtain ⟨i,hi,e⟩:=jh q;exact ⟨i,List.mem_append_right _ hi,e⟩
    · intro _;obtain ⟨i,hi,e⟩:=ih h;exact ⟨i,List.mem_append_left _ hi,e⟩

theorem fixedNumFree (p : L2.Form) (x : M) :
    freeM true x (lit (formCode p))≠Z→∃ i∈p.freeNumVars,x=lit i := by
  induction p with
  | eq t u=>
    rw [formCode,litCodeTwo,freeAtomic true 0 (Or.inl rfl),ite_eq_left rfl]
    by_cases h:occursM x (lit (termCode t))=Z
    · rw [ite_eq_left h];intro q;obtain ⟨i,hi,e⟩:=fixedTermOccurs u x q;exact ⟨i,List.mem_append_right _ hi,e⟩
    · intro _;obtain ⟨i,hi,e⟩:=fixedTermOccurs t x h;exact ⟨i,List.mem_append_left _ hi,e⟩
  | lt t u=>
    rw [formCode,litCodeTwo,freeAtomic true 1 (Or.inr rfl),ite_eq_left rfl]
    by_cases h:occursM x (lit (termCode t))=Z
    · rw [ite_eq_left h];intro q;obtain ⟨i,hi,e⟩:=fixedTermOccurs u x q;exact ⟨i,List.mem_append_right _ hi,e⟩
    · intro _;obtain ⟨i,hi,e⟩:=fixedTermOccurs t x h;exact ⟨i,List.mem_append_left _ hi,e⟩
  | mem t X=>
    rw [formCode,litCodeTwo,freeMem true,ite_eq_left rfl]
    by_cases h:occursM x (lit (termCode t))=Z
    · simp [h]
    · intro _;exact fixedTermOccurs t x h
  | imp p q ih jh=>
    rw [formCode,litCodeTwo,freeImp]
    by_cases h:freeM true x (lit (formCode p))=Z
    · rw [ite_eq_left h];intro q;obtain ⟨i,hi,e⟩:=jh q;exact ⟨i,List.mem_append_right _ hi,e⟩
    · intro _;obtain ⟨i,hi,e⟩:=ih h;exact ⟨i,List.mem_append_left _ hi,e⟩
  | neg p ih=>rw [formCode,litCodeOne,freeNeg];exact ih
  | all0 y p ih=>
    rw [formCode,litCodeTwo,freeAll true 5 (Or.inl rfl)]
    simp only [Bool.true_eq_false,false_and,or_false,true_and]
    by_cases h:x=lit y
    · simp [h]
    · rw [ite_eq_right h];intro q;obtain ⟨i,hi,e⟩:=ih q
      have nei:i≠y:=fun a=>h (a ▸ e)
      exact ⟨i,by simp [L2.Form.freeNumVars,hi,nei],e⟩
  | all1 y p ih=>
    rw [formCode,litCodeTwo,freeAll true 6 (Or.inr rfl)]
    simp only [Bool.true_eq_false,false_and,or_false,true_and]
    rw [ite_eq_right (by omega : ¬(6=5 ∧ x=lit y))]
    exact ih

theorem fixedPASetFree (p : PALogic.Spec.PA.Form) (x : M) :
    freeM false x (lit (formCode (ofPA p)))=Z := by
  induction p with
  | eq t u=>rw [ofPA,formCode,litCodeTwo,freeAtomic false 0 (Or.inl rfl)];rfl
  | lt t u=>rw [ofPA,formCode,litCodeTwo,freeAtomic false 1 (Or.inr rfl)];rfl
  | imp p q ih jh=>rw [ofPA,formCode,litCodeTwo,freeImp,ih,ite_eq_left rfl,jh]
  | neg p ih=>rw [ofPA,formCode,litCodeOne,freeNeg,ih]
  | all y p ih=>
    rw [ofPA,formCode,litCodeTwo,freeAll false 5 (Or.inl rfl)]
    rw [ite_eq_right (by simp : ¬((false=true ∧ 5=5 ∨ false=false ∧ 5=6) ∧ x=lit y))]
    exact ih

#print axioms fixedNumFree
#print axioms fixedPASetFree
end L2Logic.CodedOmega.Literal.ModelArithmetic
