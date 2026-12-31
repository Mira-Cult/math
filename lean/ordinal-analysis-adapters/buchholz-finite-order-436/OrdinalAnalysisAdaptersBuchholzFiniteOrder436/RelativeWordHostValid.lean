import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RelativeWordHostLegal
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RelativeLegalNode
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinUNumeric
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ClassicalBuchholz.RelativeWordHost
open ParameterFreeReaders.Buchholz.Relative
open Aperture.Bridge Aperture.Batch Aperture.Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open ClassicalBuchholz.FullNumeric.ModelSyntax (node rawCases at4 threeE fourE)
open ClassicalBuchholz.RelativeNumeric.ModelSyntax (headZero headNode legalZero legalNode compare)
open FiniteOrderAnalysis.HenkinRelativeWordOrder.Literal
open FiniteOrderAnalysis.HenkinBoundedPR
open scoped Aperture.PRA.Packed
noncomputable section

theorem headAtomExact (r : PR 3) (p a : Nat) (t : Word Nat) (ht : positive t) :
    at4 (headPR r) p 0 a (wordCode t)=1↔tailBelow (baseRel r p) (.atom a .zero) t := by
  cases t with
  | zero=>rw [wordCode,←natZ,headZero,natO];simp [tailBelow]
  | atom b t=>
    rw [wordCode,headNode,natPackedLT,natO,natZ]
    simp only [Nat.lt_irrefl,ite_false,ite_true,eq_self,tailBelow,ParameterFreeReaders.Buchholz.Relative.head]
    have c: Before (baseRel r p) (.atom b .zero) (.atom a .zero)↔baseRel r p b a := by
      constructor
      · intro h;cases h with
        | atom h=>exact h
        | atomTail h=>cases h
      · exact Before.atom
    rw [c]
    simp only [reduceCtorEq,false_or,Word.atom.injEq,and_true]
    by_cases e:a=b
    · simp [e]
    · have ne:b≠a:=Ne.symm e
      simp [e,ne,baseRel]
  | pos j b t=>
    rw [wordCode,headNode,natPackedLT,natO,natZ]
    have ne:j≠0:=Nat.ne_of_gt ht.1
    simp only [Nat.not_lt_zero,ite_false,ne,tailBelow,ParameterFreeReaders.Buchholz.Relative.head,reduceCtorEq,false_or]
    exact ⟨by intro h;contradiction,by intro h;cases h⟩

theorem headPosExact (r : PR 3) (p i : Nat) (a t : Word Nat) (hi : 0 < i) (ha : positive a) (ht : positive t)
    (irr : ∀ x,¬baseRel r p x x) :
    at4 (headPR r) p i (wordCode a) (wordCode t)=1↔tailBelow (baseRel r p) (.pos i a .zero) t := by
  cases t with
  | zero=>rw [wordCode,←natZ,headZero,natO];simp [tailBelow]
  | atom b t=>
    rw [wordCode,headNode,natPackedLT,natO,natZ,ite_eq_left hi]
    exact ⟨fun _=>.inr (.inr Before.atomPos),fun _=>rfl⟩
  | pos j b t=>
    rw [wordCode,headNode,natPackedLT,natO,natZ]
    have ne:j≠0:=Nat.ne_of_gt ht.1
    have c: Before (baseRel r p) (.pos j b .zero) (.pos i a .zero)↔j < i∨j=i∧Before (baseRel r p) b a := by
      constructor
      · intro h;cases h with
        | index h=>exact .inl h
        | arg h=>exact .inr ⟨rfl,h⟩
        | tail h=>cases h
      · rintro (h|⟨rfl,h⟩)
        · exact Before.index h
        · exact Before.arg h
    have e:wordCode a=wordCode b↔a=b := ⟨codeInjective ha ht.2.1,fun h=>congrArg wordCode h⟩
    have cmp:=compareWord r p irr b a ht.2.1 ha
    simp only [tailBelow,ParameterFreeReaders.Buchholz.Relative.head,reduceCtorEq,false_or,Word.pos.injEq,and_true,c]
    by_cases h:j < i
    · simp [h]
    · by_cases k:j=i
      · subst i
        by_cases eq:a=b
        · simp [eq,ne]
        · have neq:b≠a:=Ne.symm eq
          simp only [h,ite_false,eq_self,ite_true,ne,eq,neq,e,cmp,or_false,false_or,true_and]
      · simp [h,k]

/-- The literal unbounded legal-word check, with the positive index cutoff
    checked separately by the actual bounded scan. -/
def ordered (r : Nat→Nat→Prop) : Word Nat→Prop
  | .zero=>True
  | .atom a t=>ordered r t ∧ tailBelow r (.atom a .zero) t
  | .pos i a t=>ordered r a ∧ ordered r t ∧
    (∀ q∈gen i a,Before r q a) ∧ tailBelow r (.pos i a .zero) t

theorem orderedExact (r : PR 3) (p : Nat) (irr : ∀ a,¬baseRel r p a a) (w : Word Nat) (h : positive w) :
    at2 (legalPR r) p (wordCode w)=1↔ordered (baseRel r p) w := by
  induction w with
  | zero=>rw [wordCode,←natZ,legalZero,natO];simp [ordered]
  | atom a t ih=>
    rw [wordCode,legalNode,natO,natZ]
    simp only [ite_true,eq_self]
    have tE:=ih h
    have hd:=headAtomExact r p a t h
    by_cases ht:at2 (legalPR r) p (wordCode t)=1 <;>
      by_cases hh:at4 (headPR r) p 0 a (wordCode t)=1 <;>
      simp only [ht,hh,ite_true,ite_false,Nat.zero_ne_one,eq_self,ordered,←tE,←hd, true_and,false_and,and_false]
  | pos i a t ia it=>
    rw [wordCode,legalNode,natO,natZ,ite_eq_right (Nat.ne_of_gt h.1)]
    have tE:=it h.2.2
    have aE:=ia h.2.1
    have hd:=headPosExact r p i a t h.1 h.2.1 h.2.2 irr
    have gE:=allGenWord r p i a h.2.1 irr
    by_cases ht:at2 (legalPR r) p (wordCode t)=1 <;>
      by_cases ha:at2 (legalPR r) p (wordCode a)=1 <;>
      by_cases hh:at4 (headPR r) p i (wordCode a) (wordCode t)=1 <;>
      simp only [ht,ha,hh,ite_true,ite_false,Nat.zero_ne_one,eq_self,ordered,←tE,←aE,←hd,←gE,true_and,false_and,and_false,and_true]

theorem indicesBound (w : Word Nat) : ∀ i∈indices w,i<wordCode w := by
  induction w with
  | zero=>simp [indices]
  | atom a t it=>
    intro i hi
    exact Nat.lt_trans (it i hi) (childBound 0 a (wordCode t)).2
  | pos i a t ia it=>
    intro j hj
    simp only [indices,List.mem_cons,List.mem_append] at hj
    rcases hj with (rfl|hj)|hj
    · rw [wordCode,nodeNat]
      exact Nat.lt_succ_of_le (encode_leLeft _ _)
    · exact Nat.lt_trans (ia _ hj) (childBound i (wordCode a) (wordCode t)).1
    · exact Nat.lt_trans (it _ hj) (childBound i (wordCode a) (wordCode t)).2

theorem legalOrdered (n : Nat) (r : Nat→Nat→Prop) (w : Word Nat) (h : positive w) :
    Legal n r w↔ordered r w ∧ ∀ i∈indices w,i≤n := by
  induction w with
  | zero=>simp [Legal,ordered,indices]
  | atom a t ih=>
    simp only [Legal,ordered,indices,ih h]
    tauto
  | pos i a t ia it=>
    simp only [Legal,ordered,indices,ia h.2.1,it h.2.2,List.mem_cons,List.mem_append]
    have pos:=h.1
    constructor
    · rintro ⟨⟨_,le⟩,⟨oa,ba⟩,⟨ot,bt⟩,g,tail⟩
      exact ⟨⟨oa,ot,g,tail⟩,fun j hj=>by rcases hj with (rfl|ha)|ht;exact le;exact ba j ha;exact bt j ht⟩
    · rintro ⟨⟨oa,ot,g,tail⟩,b⟩
      exact ⟨⟨pos,b i (.inl (.inl rfl))⟩,⟨oa,fun j h=>b j (.inl (.inr h))⟩,⟨ot,fun j h=>b j (.inr h)⟩,g,tail⟩

#print axioms orderedExact
#print axioms legalOrdered
end
end ClassicalBuchholz.RelativeWordHost
