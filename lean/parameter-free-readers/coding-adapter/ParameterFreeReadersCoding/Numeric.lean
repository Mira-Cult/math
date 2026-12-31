import ParameterFreeReaders.Positive
import ArithmeticCoding.Word

namespace ParameterFreeReaders.Numeric
open Aperture.KB

/-- Literal public word coding; all numbers decode, and exactly valid
words denote executable histories. -/
def decode (op : Op) (t : Term) (n : Nat) : Option (LegalHistory op t) :=
  decodeLegal op t (unpack n)

theorem decode_some {op t n p} (h : decode op t n = some p) :
    pack p.val=n := by
  rw [decodeLegal_some h,pack_unpack]

theorem decode_injective {op t n m p} (h : decode op t n=some p)
    (h' : decode op t m=some p) : n=m :=
  (decode_some h).symm.trans (decode_some h')

def rel (op : Op) (t : Term) : Nat → Nat → Prop :=
  Padded (decode op t) (fun x y => ParameterFreeReaders.KB x.val y.val)

def compare (op : Op) (t : Term) (n m : Nat) : Bool :=
  match decode op t n, decode op t m with
  | none, none => decide (n<m)
  | none, some _ => true
  | some _, none => false
  | some x, some y => ParameterFreeReaders.KB.lt x.val y.val

theorem compare_iff (op : Op) (t : Term) (n m : Nat) :
    compare op t n m=true ↔ rel op t n m := by
  cases hn : decode op t n with
  | none =>
    cases hm : decode op t m with
    | none =>
      simp only [compare,hn,hm,decide_eq_true_eq]
      constructor
      · exact Padded.invalid hn hm
      · intro h
        cases h with
        | invalid _ _ hlt => exact hlt
        | before _ h => rw [hm] at h; contradiction
        | valid h _ _ => rw [hn] at h; contradiction
    | some y =>
      simp only [compare,hn,hm,true_iff]
      exact Padded.before hn hm
  | some x =>
    cases hm : decode op t m with
    | none =>
      simp only [compare,hn,hm,Bool.false_eq_true,false_iff]
      intro h
      cases h with
      | invalid h _ _ => rw [hn] at h; contradiction
      | before h _ => rw [hn] at h; contradiction
      | valid _ h _ => rw [hm] at h; contradiction
    | some y =>
      simp only [compare,hn,hm,ParameterFreeReaders.KB.lt_iff]
      constructor
      · intro h
        exact Padded.valid hn hm h
      · intro h
        cases h with
        | invalid h _ _ => rw [hn] at h; contradiction
        | before h _ => rw [hn] at h; contradiction
        | valid h h' hlt =>
          rw [hn] at h
          rw [hm] at h'
          cases h; cases h'; exact hlt

theorem compare_linear (op : Op) (t : Term) (n m : Nat) :
    compare op t n m=true ∨ n=m ∨ compare op t m n=true := by
  simp only [compare_iff]
  apply Padded.trichotomy
  · intro x y
    rcases ParameterFreeReaders.KB.trichotomy x.val y.val with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr h)
  · intro i j v hi hj
    exact decode_injective hi hj

theorem compare_irrefl (op : Op) (t : Term) (n : Nat) : compare op t n n≠true :=
  fun h => Padded.irrefl (fun x => ParameterFreeReaders.KB.irrefl x.val) n
    ((compare_iff op t n n).mp h)

theorem compare_trans (op : Op) (t : Term) {n m k : Nat}
    (h : compare op t n m=true) (h' : compare op t m k=true) :
    compare op t n k=true :=
  (compare_iff op t n k).mpr (Padded.trans (decode := decode op t) (r := fun x y => ParameterFreeReaders.KB x.val y.val) (fun h h' => ParameterFreeReaders.KB.trans h h')
    ((compare_iff op t n m).mp h) ((compare_iff op t m k).mp h'))

theorem compare_wf {t a} (h : Typed [] t a) (op : Op) :
    WellFounded (fun n m => compare op t n m=true) := by
  apply Subrelation.wf (r := rel op t) _ (Padded.wellFounded (closedReader_history_wf h op))
  intro n m h
  exact (compare_iff op t n m).mp h

theorem positive_compare_wf {D t a} (bank : Acyclic D)
    (h : PositiveTyped D [] t a) (op : Op) :
    WellFounded (fun n m => compare op t n m=true) := by
  apply Subrelation.wf (r := rel op t) _ (Padded.wellFounded (positiveReader_history_wf bank h op))
  intro n m h
  exact (compare_iff op t n m).mp h

/-- Interpret numerically keyed binary primitives by the actual shared PR AST. -/
def primitives (p : Nat → Aperture.Bridge.PR 2) : Op :=
  fun c x y => Aperture.Bridge.test (p c) x y

#print axioms decode_some
#print axioms compare_iff
#print axioms compare_linear
#print axioms compare_wf
#print axioms positive_compare_wf

end ParameterFreeReaders.Numeric
