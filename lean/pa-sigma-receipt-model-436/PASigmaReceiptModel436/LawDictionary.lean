import PASigmaReceiptModel436.UniformTermTemplates
set_option warningAsError true
set_option autoImplicit false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open _root_.PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open Aperture.Code Aperture.Bridge Aperture.KB
open Certificate.NumericalCheck
/-- Finite roster of actual source proofs used as arithmetic lemmas by
a structural receipt introduction compiler. This is a dictionary of
fourteen fixed theorems, not a proof enumeration. -/
inductive ReceiptLaw where
  | dynamicSet
  | atom (lt neg:Bool)
  | binary (disj:Bool)
  | existential
  | universal
  | termVar | termZero | termSucc | termAdd | termMul
  deriving DecidableEq

def ReceiptLaw.relation : ReceiptLaw→Relation 0
  | .dynamicSet => .all dynamicSetProperty
  | .atom l n => atomConstructorRel l n
  | .binary d => binSelectiveRel d
  | .existential => exConstructorRel
  | .universal => allConstructorRel
  | .termVar => termVarRel
  | .termZero => termZeroRel
  | .termSucc => termSuccRel
  | .termAdd => termAddRel
  | .termMul => termMulRel

def ReceiptLaw.form (l:ReceiptLaw) : Form := L2Logic.PAOnly.erase (l.relation.compile Fin.elim0)

theorem ReceiptLaw.derives (l:ReceiptLaw) : Derives l.form := by
  cases l with
  | dynamicSet=>exact dynamicSetDerives
  | atom a b=>exact atomConstructorDerives a b
  | binary d=>exact binSelectiveDerives d
  | existential=>exact exConstructorDerives
  | universal=>exact allConstructorDerives
  | termVar=>exact termVarDerives
  | termZero=>exact termZeroDerives
  | termSucc=>exact termSuccDerives
  | termAdd=>exact termAddDerives
  | termMul=>exact termMulDerives

theorem ReceiptLaw.certificate (l:ReceiptLaw) : ∃ c:Nat,test checkedPR c (encodeFormula l.form)=1 := by
  obtain ⟨d,dv,dc⟩:=Certificate.complete l.derives
  exact ⟨d.encode,(checkedExactRaw _ _).mpr ⟨d,l.form,rfl,rfl,dv,dc⟩⟩

def receiptLaws : List ReceiptLaw := [.dynamicSet,.atom false false,.atom true false,.atom false true,.atom true true,.binary false,.binary true,.existential,.universal,.termVar,.termZero,.termSucc,.termAdd,.termMul]

theorem receiptLawsComplete (l:ReceiptLaw) : l∈receiptLaws := by cases l <;> simp [receiptLaws] <;> rename_i x <;> cases x <;> simp <;> rename_i y <;> cases y <;> simp

def ReceiptDictionary (cs:List Nat) : Prop := cs.length=receiptLaws.length ∧ ∀ i:Nat,i<cs.length→test checkedPR (cs[i]?.getD 0) (encodeFormula ((receiptLaws[i]?.getD .termZero).form))=1

/-- Existence of a finite accepted raw source-proof dictionary. This
theorem supplies no computationally selected witness for the dictionary. -/
theorem receiptDictionaryExists : ∃ cs:List Nat,ReceiptDictionary cs := by
  have aux (ls:List ReceiptLaw) : ∃ cs:List Nat, cs.length=ls.length ∧ ∀ i:Nat,i<cs.length→test checkedPR (cs[i]?.getD 0) (encodeFormula ((ls[i]?.getD .termZero).form))=1 := by
    induction ls with
    | nil=>exact ⟨[],rfl,fun _ h=>False.elim (Nat.not_lt_zero _ h)⟩
    | cons l ls ih=>
      obtain ⟨c,hc⟩:=l.certificate
      obtain ⟨cs,len,h⟩:=ih
      refine ⟨c::cs,by simp [len],?_⟩
      intro i hi
      cases i with
      | zero=>exact hc
      | succ i=>exact h i (Nat.lt_of_succ_lt_succ hi)
  exact aux receiptLaws
#print axioms receiptDictionaryExists
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt
