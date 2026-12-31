import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RelativeWordHostValid
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RelativeLabelNumeric
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ClassicalBuchholz.RelativeWordHost
open ParameterFreeReaders.Buchholz.Relative
open Aperture.Bridge Aperture.Batch Aperture.Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open ClassicalBuchholz.FullNumeric.ModelSyntax (at4 threeE)
open ClassicalBuchholz.RelativeNumeric.ModelSyntax (validPair supportPair labelBeforePair boundCheckM compare)
open FiniteOrderAnalysis.HenkinRelativeWordOrder.Literal
open FiniteOrderAnalysis.HenkinBoundedPR
open scoped Aperture.PRA.Packed
noncomputable section

theorem boundedWord (i : Nat) (w : Word Nat) (hw : positive w) :
    at2 boundedPR i (wordCode w)=1↔∀ j∈indices w,j ≤ i := by
  let args : Fin 2→Nat := cons i (cons (wordCode w) Fin.elim0)
  have e : at2 boundedPR i (wordCode w)=hostAll boundCheck (wordCode w) args := by
    unfold boundedPR at2
    rw [threeE]
    rfl
  rw [e,(hostAllExact boundCheck args (wordCode w)).2]
  have c (q : Nat) : hostVal boundCheck q args=1↔¬(q∈indices w∧i < q) := by
    change at3 boundCheck q i (wordCode w)=1↔_
    rw [boundCheckM,natZ,natO]
    by_cases h:at3 boundPR (wordCode w) i q=1
    · simp [h,(boundWord w hw i q).mp h]
    · have ne:¬(q∈indices w∧i < q):=fun e=>h ((boundWord w hw i q).mpr e)
      simp [h,ne]
  constructor
  · intro h j hj
    exact Nat.le_of_not_gt (fun lt=>(c j).mp (h j (indicesBound w j hj)) ⟨hj,lt⟩)
  · intro h q _
    exact (c q).mpr (fun e=>Nat.not_lt_of_ge (h q e.1) e.2)

def optionCode : Option (Word Nat)→Nat
  | none=>0
  | some w=>wordCode w+1
def labelCode (i : Nat) (w : Option (Word Nat)) := pairN i (optionCode w)

theorem validLabelNone (r : PR 3) (p i : Nat) :
    at2 (validPR r) p (labelCode i none)=1↔0 < i := by
  rw [labelCode,optionCode,validPair,natZ,natO]
  by_cases e:i=0
  · simp [e]
  · simp [e,Nat.pos_of_ne_zero e]
theorem validLabelSome (r : PR 3) (p i : Nat) (w : Word Nat) (hw : positive w)
    (irr : ∀ a,¬baseRel r p a a) :
    at2 (validPR r) p (labelCode i (some w))=1↔0 < i∧Legal i (baseRel r p) w := by
  rw [labelCode,optionCode,validPair,natZ,natO,show P (wordCode w+1)=wordCode w from rfl]
  have a:=orderedExact r p irr w hw
  have b:=boundedWord i w hw
  rw [legalOrdered i _ w hw,←a,←b]
  by_cases h:i=0
  · simp [h]
  · have ht:0 < i:=Nat.pos_of_ne_zero h
    by_cases e:at2 (legalPR r) p (wordCode w)=1 <;> simp only [h,ite_false,Nat.succ_ne_zero,Nat.zero_ne_one,e,ite_true,ht,true_and,false_and]

theorem supportLabelNone (i a : Nat) : ¬at2 supportPR a (labelCode i none)=1 := by
  rw [labelCode,optionCode,supportPair,natZ,ite_eq_left rfl]
  decide
theorem supportLabelSome (i a : Nat) (w : Word Nat) (hw : positive w) :
    at2 supportPR a (labelCode i (some w))=1↔a∈Support w := by
  rw [labelCode,optionCode,supportPair,natZ,ite_eq_right (Nat.succ_ne_zero _),
    show P (wordCode w+1)=wordCode w from rfl]
  exact externalWord w hw a

theorem labelCompare (r : PR 3) (p i j : Nat) (u v : Option (Word Nat))
    (hu : ∀ w,u=some w→positive w) (hv : ∀ w,v=some w→positive w)
    (irr : ∀ a,¬baseRel r p a a) :
    at3 (labelBeforePR r) p (labelCode i u) (labelCode j v)=1↔
      i < j∨i=j∧((∃ w,u=some w∧v=none)∨
        ∃ a b,u=some a∧v=some b∧Before (baseRel r p) a b) := by
  rw [labelCode,labelCode,labelBeforePair,natPackedLT,natZ,natO]
  by_cases h:i < j
  · simp [h]
  · by_cases e:i=j
    · subst j
      cases u with
      | none=>cases v <;> simp [h,optionCode]
      | some a=>
        cases v with
        | none=>simp [h,optionCode]
        | some b=>
          simp only [h,ite_false,eq_self,true_and,false_or,ite_true,optionCode,Nat.succ_ne_zero,
            show P (wordCode a+1)=wordCode a from rfl,show P (wordCode b+1)=wordCode b from rfl,
            reduceCtorEq,and_false,false_or,Option.some.injEq]
          rw [compareWord r p irr a b (hu a rfl) (hv b rfl)]
          constructor
          · intro h;exact .inr ⟨a,b,rfl,rfl,h⟩
          · rintro (⟨x,h⟩|⟨x,y,rfl,rfl,h⟩)
            · exact h.elim
            · exact h
    · simp [h,e]

/-- Actual decoder for every numerical label, using the original pairing
    and positive-index word syntax. -/
def decodeLabel (t : Nat) : Nat × Option (Word Nat) :=
  ((decode t).1, if (decode t).2=0 then none else some (readWord ((decode t).2-1)))

theorem decodeLabelPositive (t : Nat) : ∀ w,(decodeLabel t).2=some w→positive w := by
  intro w h
  unfold decodeLabel at h
  dsimp only at h
  split at h
  · contradiction
  · cases h;exact readPositive _

theorem codeLabelDecode (t : Nat) : labelCode (decodeLabel t).1 (decodeLabel t).2=t := by
  unfold decodeLabel labelCode
  rw [pairNat]
  dsimp only
  by_cases h:(decode t).2=0
  · rw [ite_eq_left h,optionCode,←h,encoded]
  · rw [ite_eq_right h,optionCode,codeRead]
    have e : (decode t).2-1+1=(decode t).2:=by omega
    rw [e,encoded]

theorem decodeLabelCode (i : Nat) (w : Option (Word Nat)) (h : ∀ a,w=some a→positive a) :
    decodeLabel (labelCode i w)=(i,w) := by
  unfold decodeLabel labelCode
  rw [pairNat,decoded]
  cases w with
  | none=>simp [optionCode]
  | some a=>simp [optionCode,readCode a (h a rfl)]

#print axioms validLabelSome
#print axioms labelCompare
#print axioms codeLabelDecode
end
end ClassicalBuchholz.RelativeWordHost
