import ParameterFreeReadersCoding.BuchholzEnumeration
import ParameterFreeReaders.BuchholzFiniteUnion

/-! Actual PR code decision and executable limit approximants for the
complete countable finite-index union. No ordinal-analysis interface
dependency. -/
namespace ParameterFreeReaders.Buchholz
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code

def countableValidPR : PR 1 :=
  eqIf (one legalPR (.proj 0)) (inc .zero)
    (two comparePR (.proj 0) (constant (code (D 1 .zero)))) .zero

theorem countableValidExact (n : Nat) :
    unary countableValidPR n=1 ↔ CountableWord (uncode n) := by
  unfold unary countableValidPR
  simp only [runEq,runOne,runInc,runTwo,runConstant]
  change (if unary legalPR n=1 then test comparePR n (code (D 1 .zero)) else 0)=1 ↔ _
  rw [comparePRExact]
  simp only [beforeCode,uncode_code,CountableWord]
  by_cases h : unary legalPR n=1
  · simp [h,(legalPRExact n).mp h,before_iff]
  · have h' : ¬Legal (uncode n) := fun h' => h ((legalPRExact n).mpr h')
    simp [h,h']

theorem countableValidBit (n : Nat) :
    unary countableValidPR n=0 ∨ unary countableValidPR n=1 := by
  unfold unary countableValidPR
  simp only [runEq,runOne,runInc,runTwo,runConstant]
  change (if unary legalPR n=1 then test comparePR n (code (D 1 .zero)) else 0)=0 ∨
    (if unary legalPR n=1 then test comparePR n (code (D 1 .zero)) else 0)=1
  rw [comparePRExact]
  by_cases h : unary legalPR n=1 <;> cases beforeCode n (code (D 1 .zero)) <;> simp [h]

def countableCompareRawPR : PR 1 :=
  let a := one first (.proj 0 : PR 1)
  let b := one second (.proj 0 : PR 1)
  chooseZero (one countableValidPR a) .zero
    (chooseZero (one countableValidPR b) .zero (two comparePR a b))

theorem countableCompareRawEval (n : Nat) :
    unary countableCompareRawPR n=
      if unary countableValidPR (Aperture.Batch.decode n).1=0 then 0
      else if unary countableValidPR (Aperture.Batch.decode n).2=0 then 0
      else test comparePR (Aperture.Batch.decode n).1 (Aperture.Batch.decode n).2 := by
  unfold unary countableCompareRawPR
  simp only [runChoose,runOne,runFirst,runSecond,runTwo]
  rfl

theorem countableCompareRawBit (n : Nat) :
    unary countableCompareRawPR n=0 ∨ unary countableCompareRawPR n=1 := by
  rw [countableCompareRawEval,comparePRExact]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · cases beforeCode (Aperture.Batch.decode n).1 (Aperture.Batch.decode n).2 <;> simp

theorem countableCompareRawExact (n : Nat) :
    unary countableCompareRawPR n=1 ↔
    unary countableValidPR (Aperture.Batch.decode n).1=1 ∧
    unary countableValidPR (Aperture.Batch.decode n).2=1 ∧
    test comparePR (Aperture.Batch.decode n).1 (Aperture.Batch.decode n).2=1 := by
  rw [countableCompareRawEval]
  rcases countableValidBit (Aperture.Batch.decode n).1 with ha|ha <;>
    rcases countableValidBit (Aperture.Batch.decode n).2 with hb|hb <;> simp [ha,hb]

/-- Coding-dependent fundamental sequences of all countable limit words.
This scans finite *terms*, not proofs. It is not the original Buchholz
fundamental-sequence convention; the structural tower sequence at each
fresh marker is given independently by fresh_sequence. -/
def candidate (t : Term) (n : Nat) : Term :=
  if unary legalPR n=1 ∧ before (uncode n) t=true then uncode n else .zero

def maxTerm (a b : Term) : Term :=
  if before a b then b else a

theorem maxTerm_left (a b : Term) :
    a=maxTerm a b ∨ LT a (maxTerm a b) := by
  unfold maxTerm
  split
  · exact Or.inr ((before_iff _ _).1 ‹before a b=true›)
  · exact Or.inl rfl

theorem maxTerm_right (a b : Term) :
    b=maxTerm a b ∨ LT b (maxTerm a b) := by
  unfold maxTerm
  split
  · exact Or.inl rfl
  · rename_i hn
    rcases trichotomy a b with h|h|h
    · exact False.elim (hn ((before_iff _ _).2 h))
    · exact Or.inl h.symm
    · exact Or.inr h

theorem candidate_good {t : Term} (ht : CountableWord t)
    (hl : limitWord t=true) (n : Nat) :
    CountableWord (candidate t n) ∧ LT (candidate t n) t := by
  unfold candidate
  split
  · rename_i h
    have hlt := (before_iff _ _).1 h.2
    exact ⟨⟨(legalPRExact n).1 h.1,trans hlt ht.2⟩,hlt⟩
  · refine ⟨⟨trivial,.zero⟩,?_⟩
    cases t with
    | zero => cases hl
    | cons => exact .zero

def approximant (t : Term) : Nat → Term
  | 0 => .zero
  | n+1 => appendOne (maxTerm (approximant t n) (candidate t n))

theorem approximant_good {t : Term} (ht : CountableWord t)
    (hl : limitWord t=true) (n : Nat) :
    CountableWord (approximant t n) ∧ LT (approximant t n) t := by
  induction n with
  | zero =>
    refine ⟨⟨trivial,.zero⟩,?_⟩
    cases t with
    | zero => cases hl
    | cons => exact .zero
  | succ n ih =>
    have hc := candidate_good ht hl n
    have hmax : CountableWord (maxTerm (approximant t n) (candidate t n)) ∧
        LT (maxTerm (approximant t n) (candidate t n)) t := by
      unfold maxTerm
      split
      · exact hc
      · exact ih
    exact ⟨appendOne_countable hmax.1,appendOne_below_limit hmax.2 hl⟩

theorem approximant_step (t : Term) (n : Nat) :
    LT (approximant t n) (approximant t (n+1)) := by
  cases maxTerm_left (approximant t n) (candidate t n) with
  | inl h => exact h ▸ appendOne_gt _
  | inr h => exact trans h (appendOne_gt _)

theorem approximant_increasing (t : Term) {m n : Nat} (h : m<n) :
    LT (approximant t m) (approximant t n) := by
  induction h with
  | refl => exact approximant_step t m
  | step _ ih => exact trans ih (approximant_step t _)

theorem approximant_cofinal {b t : Term} (hb : CountableWord b) (hlt : LT b t) :
    LT b (approximant t (code b+1)) := by
  have hc : candidate t (code b)=b := by
    unfold candidate
    have hl : unary legalPR (code b)=1 := (legalPRExact _).2 (by simpa [uncode_code] using hb.1)
    have ht : before b t=true := (before_iff _ _).2 hlt
    simp [hl,ht,uncode_code]
  let a := maxTerm (approximant t (code b)) (candidate t (code b))
  have hm : b=a ∨ LT b a := by
    unfold a
    have hh := maxTerm_right (approximant t (code b)) (candidate t (code b))
    conv at hh => lhs; lhs; rw [hc]
    conv at hh => rhs; lhs; rw [hc]
    exact hh
  have hstep : LT a (approximant t (code b+1)) := appendOne_gt a
  rcases hm with h|h
  · exact Eq.mp (congrArg (fun x => LT x (approximant t (code b+1))) h.symm) hstep
  · exact ParameterFreeReaders.Buchholz.trans h hstep

#print axioms countableValidExact
#print axioms countableCompareRawExact
#print axioms approximant_good
#print axioms approximant_cofinal
end ParameterFreeReaders.Buchholz
