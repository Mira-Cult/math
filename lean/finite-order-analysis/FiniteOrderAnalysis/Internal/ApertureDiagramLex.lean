import FiniteOrderAnalysis.Internal.ApertureDiagramConcatenation

/-! The concrete PR history comparison strips arbitrary internally coded common prefixes. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

theorem skip_pair (y x : Q B) : one Code.skip (encode y x) =
    if y=0 then encode y x else if x=0 then encode y x else
    if head y = head x then encode (tail y) (tail x) else encode y x := by
  unfold one Code.skip
  simp only [choose,eqIf,evPair,evHd,evTl,evOne,evProj,slot0,viewF,viewS,
    first_pair,second_pair]

theorem final_pair (y x : Q B) : one Code.finalTest (encode y x) =
    if y=0 then 0 else if x=0 then S 0 else
    if head y < head x then S 0 else 0 := by
  unfold one Code.finalTest
  simp only [choose,ltIf,evInc,evHd,evOne,evProj,evZero,slot0,viewF,viewS,
    first_pair,second_pair]

theorem skip_short (B : Base) : Shortens B Code.skip := by
  intro w s
  rcases word w with rfl|⟨i,v,rfl⟩
  · exact Or.inl (by simp [skip_pair])
  rcases word s with rfl|⟨j,t,rfl⟩
  · exact Or.inl (by simp [skip_pair])
  by_cases e : i=j
  · exact Or.inr ⟨v,t,tail_lt _ _,by simp [skip_pair,e]⟩
  · exact Or.inl (by simp [skip_pair,e])

def lex (y x : Q B) := two Code.compareWords y x = S 0

theorem seenLex {Y : Type} {a : Y → Assign.Map} {f g : Y → Q B}
    (h : Rich a) (u : Term a f) (v : Term a g) :
    Form B.table a (fun y => lex (f y) (g y)) :=
  same (Term.two Code.compareWords u v) (Term.fixed h _)

theorem compare (y x : Q B) :
    two Code.compareWords y x = one Code.finalTest (scan Code.skip y x) := by
  unfold two Code.compareWords
  simp only [evOne,evTwo,evPair,evProj,slot0,slot1]
  rfl

@[simp] theorem lex_zero (x : Q B) : ¬ lex 0 x := by
  rw [lex,compare,scan,loop_zero,final_pair,ite_eq_left rfl]
  exact (S_ne_zero _).symm

@[simp] theorem lex_push_zero (i y : Q B) : lex (push i y) 0 := by
  have e : one Code.skip (encode (push i y) 0) = encode (push i y) 0 := by simp [skip_pair]
  rw [lex,compare,scan,frozen e,final_pair,ite_eq_right (push_ne _ _),ite_eq_left rfl]

theorem lex_push (i y j x : Q B) :
    lex (push i y) (push j x) ↔ if i=j then lex y x else i<j := by
  by_cases e : i=j
  · have v : one Code.skip (encode (push i y) (push j x))=encode y x := by simp [skip_pair,e]
    rw [ite_eq_left e,lex,lex,compare,compare,scan_step (skip_short B) v]
  · have v : one Code.skip (encode (push i y) (push j x)) =
        encode (push i y) (push j x) := by simp [skip_pair,e]
    rw [ite_eq_right e,lex,compare,scan,frozen v,final_pair]
    by_cases l : i<j <;> simp [l,Ne.symm (S_ne_zero (0 : Q B))]

theorem lex_cat (w y x : Q B) : lex (cat w y) (cat w x) ↔ lex y x := by
  have r : (lex (cat w y) (cat w x) → lex y x) ∧ (lex y x → lex (cat w y) (cat w x)) := by
    refine wordInd (P := fun t => (lex (cat t y) (cat t x) → lex y x) ∧
      (lex y x → lex (cat t y) (cat t x))) ?_ ?_ ?_ w
    · apply Form.conj <;> apply Form.arr <;> apply seenLex <;> word_expr
    · simp
    · intro i t h; simpa only [cat_push,lex_push,ite_true] using h
  exact ⟨r.1,r.2⟩

end
end Aperture.Names.Mixed.Numerics
