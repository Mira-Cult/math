import GradedClocks.Internal.ApertureKB
set_option autoImplicit false
namespace Aperture.KB

theorem triStrict {a b : Nat} (h : a<b) : Batch.tri a < Batch.tri b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases e : a=b
    · subst a; simp [Batch.tri]; omega
    · have h' : a<b := by omega
      have q := ih h'
      simp [Batch.tri]; omega

theorem encodeStrictLeft {a b : Nat} (h : a<b) (j : Nat) :
    Batch.encode a j < Batch.encode b j := by
  unfold Batch.encode
  have q := triStrict (Nat.add_lt_add_right h j)
  omega

theorem encodeStrictRight {a b : Nat} (h : a<b) (i : Nat) :
    Batch.encode i a < Batch.encode i b := by
  unfold Batch.encode
  have q := triStrict (Nat.add_lt_add_left h i)
  omega

theorem packAppendStrict (p : Word) {a b : Nat} (h : a<b) :
    pack (p++[a]) < pack (p++[b]) := by
  induction p with
  | nil =>
    change Batch.encode a 0+1 < Batch.encode b 0+1
    have q := encodeStrictLeft h 0
    omega
  | cons i p ih =>
    change Batch.encode i (pack (p++[a]))+1 < Batch.encode i (pack (p++[b]))+1
    have q := encodeStrictRight ih i
    omega

theorem packAppendEq (p : Word) (a b : Nat) :
    pack (p++[a]) = pack (p++[b]) ↔ a=b := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy a b with h'|rfl|h'
    · have q := packAppendStrict p h'
      omega
    · rfl
    · have q := packAppendStrict p h'
      omega
  · rintro rfl; rfl

theorem packAppendLt (p : Word) (a b : Nat) :
    pack (p++[a]) < pack (p++[b]) ↔ a<b := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy a b with h'|rfl|h'
    · exact h'
    · omega
    · have q := packAppendStrict p h'
      omega
  · exact packAppendStrict p

/-- The actual chronological numerical history given to the reader.
It uses precisely the existing Cantor word coding, not a surrogate. -/
def prefixTail (p : Word) : Word → List Nat
  | [] => []
  | i::w => pack (p++[i]) :: prefixTail (p++[i]) w

def prefixTrace (w : Word) : List Nat := 0 :: prefixTail [] w

theorem prefixTailBefore (p u v : Word) :
    before (prefixTail p u) (prefixTail p v) = before u v := by
  induction u generalizing p v with
  | nil => cases v <;> rfl
  | cons a u ih =>
    cases v with
    | nil => rfl
    | cons b v =>
      by_cases h : a=b
      · subst b; simp [prefixTail,before,ih]
      · have hp : (pack (p++[a]) == pack (p++[b])) = false := by
          apply beq_eq_false_iff_ne.mpr
          exact fun e=>h ((packAppendEq p a b).mp e)
        have h' : (a == b)=false := beq_eq_false_iff_ne.mpr h
        simp [prefixTail,before,packAppendLt,hp,h']

theorem prefixTraceBefore (u v : Word) : before (prefixTrace u) (prefixTrace v)=before u v := by
  simp [prefixTrace,before,prefixTailBefore]

theorem prefixTraceInjective {u v : Word} (h : prefixTrace u=prefixTrace v) : u=v := by
  rcases linear u v with h'|h'|h'
  · exact h'
  · rw [←prefixTraceBefore] at h'
    rw [h,irr] at h'
    contradiction
  · rw [←prefixTraceBefore] at h'
    rw [h,irr] at h'
    contradiction

theorem validPrefix (t : Aperture.Tree Nat) (p w : Word)
    (h : valid t (p++w)=true) : valid t p=true := by
  induction p generalizing t with
  | nil => cases t <;> rfl
  | cons a p ih =>
    cases t with
    | leaf => simp [valid] at h
    | node k => exact ih (k a) h

/-- Adjacent chronological codes are strict descents in the very
same padded history order. -/
inductive DescChain (t : Aperture.Tree Nat) : List Nat → Prop where
  | nil : DescChain t []
  | single (a : Nat) : DescChain t [a]
  | step {a b : Nat} {w : List Nat} :
      earlier t b a=true → DescChain t (b::w) → DescChain t (a::b::w)

theorem prefixTailDesc (t : Aperture.Tree Nat) (p w : Word)
    (h : valid t (p++w)=true) : DescChain t (pack p :: prefixTail p w) := by
  induction w generalizing p with
  | nil => exact .single _
  | cons i w ih =>
    have hp := validPrefix t p (i::w) h
    have hw : valid t ((p++[i])++w)=true := by simpa [List.append_assoc] using h
    have hq := validPrefix t (p++[i]) w hw
    exact .step (by simp [earlier,unpack_pack,hp,hq,earlierExtension]) (ih _ hw)

theorem prefixTraceDesc (t : Aperture.Tree Nat) (w : Word)
    (h : valid t w=true) : DescChain t (prefixTrace w) :=
  prefixTailDesc t [] w h

/-- The exact padded order, with invalid source codes in the initial
ordinary-natural block and valid histories in the chronological block. -/
def paddedTrace (t : Aperture.Tree Nat) (n : Nat) : Sum Nat (List Nat) :=
  if valid t (unpack n) then .inr (prefixTrace (unpack n)) else .inl n

def traceLess : Sum Nat (List Nat) → Sum Nat (List Nat) → Bool
  | .inl i,.inl j => decide (i<j)
  | .inl _,.inr _ => true
  | .inr _,.inl _ => false
  | .inr u,.inr v => before u v

theorem paddedTraceExact (t : Aperture.Tree Nat) (i j : Nat) :
    traceLess (paddedTrace t i) (paddedTrace t j) = earlier t i j := by
  cases hi : valid t (unpack i) <;> cases hj : valid t (unpack j) <;>
    simp [traceLess,paddedTrace,earlier,hi,hj,prefixTraceBefore]

theorem paddedTraceInjective (t : Aperture.Tree Nat) {i j : Nat}
    (h : paddedTrace t i=paddedTrace t j) : i=j := by
  cases hi : valid t (unpack i) <;> cases hj : valid t (unpack j) <;>
    simp [paddedTrace,hi,hj] at h
  · exact h
  · have e := prefixTraceInjective h
    simpa [pack_unpack] using congrArg pack e

theorem validTrace (t : Aperture.Tree Nat) (n : Nat) (h : valid t (unpack n)=true) :
    paddedTrace t n = .inr (prefixTrace (unpack n)) ∧ DescChain t (prefixTrace (unpack n)) :=
  ⟨by simp [paddedTrace,h],prefixTraceDesc t _ h⟩

theorem DescChain.adjacent {t : Aperture.Tree Nat} {xs : List Nat} (h : DescChain t xs)
    {i : Nat} (hi : i+1<xs.length) :
    earlier t ((xs[i+1]?).getD 0) ((xs[i]?).getD 0)=true := by
  induction h generalizing i with
  | nil => simp at hi
  | single a => simp at hi
  | step h htail ih =>
    cases i with
    | zero => exact h
    | succ i => exact ih (by simp at hi; simp; omega)

#print axioms DescChain.adjacent
#print axioms paddedTraceExact
#print axioms paddedTraceInjective
#print axioms prefixTraceBefore
#print axioms prefixTraceInjective
#print axioms prefixTraceDesc
end Aperture.KB