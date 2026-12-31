import ParameterFreeReaders.BuchholzIDInitialCompiler

namespace ParameterFreeReaders.Buchholz.ID
open ParameterFreeReaders.Buchholz

def EIter : Nat → Proof → Proof
  | 0,h => h
  | n+1,h => .E (EIter n h)

theorem EIterGrade (n : Nat) (h : Proof) : (EIter n h).grade=h.grade := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem EIterDegree (n : Nat) (h : Proof) : (EIter n h).degree=h.degree-n := by
  induction n with
  | zero => simp [EIter]
  | succ n ih =>
    change (EIter n h).degree-1=h.degree-(n+1)
    rw [ih]
    omega

def degreeWitnessIter (B : Bank) (truth : Nat → List Nat → Bool) (ν : Nat)
    (h : Proof) (hg : h.grade≤ν) (a : Term)
    (w : Majorizer Proof (Proof.head B truth) a h) :
    (n : Nat) → Majorizer Proof (Proof.head B truth) (wrapIter ν n a) (EIter n h)
  | 0 => w
  | n+1 =>
    degreeMajorizer (degreeSource B truth ν) _ (EIter n h)
      (by change (EIter n h).grade≤ν; rw [EIterGrade]; exact hg) (degreeWitnessIter B truth ν h hg a w n)

structure NormalizedState (B : Bank) (truth : Nat → List Nat → Bool) where
  proof : Proof
  isD0 : RawIndex 0 proof
  term : Term
  witness : Majorizer Proof (Proof.head B truth) term proof

/-- Literal raw root compiler into the countable conventional
D₀Dν^d(B^k) notation. Logical validity of a standard source derivation
and preservation of legality along paths remain separate theorems. -/
def compileRaw (B : Bank) (truth : Nat → List Nat → Bool) (ν : Nat) (hν : 0<ν)
    (h : Proof) (hi : h.initial) (hg : h.grade≤ν) : NormalizedState B truth where
  proof := .D 0 (EIter h.degree h)
  isD0 := ⟨_,rfl⟩
  term := D 0 (wrapIter ν h.degree (stockWord ν (2^h.depth)))
  witness := collapseMajorizer (collapseSource B truth) _ 0 _ trivial
    (degreeWitnessIter B truth ν h hg _ (initialWitness B truth ν hν h.depth h hi (Nat.le_refl _) hg) h.degree)

theorem compileRawRootLegal (B : Bank) (truth : Nat → List Nat → Bool) (ν : Nat) (hν : 0<ν)
    (h : Proof) (hi : h.initial) (hg : h.grade≤ν) :
    Legal (compileRaw B truth ν hν h hi hg).term :=
  stockRootLegal ν (2^h.depth) h.degree

theorem compileRawRootBound (B : Bank) (truth : Nat → List Nat → Bool) (ν : Nat) (hν : 0<ν)
    (h : Proof) (hi : h.initial) (hg : h.grade≤ν) :
    LT (compileRaw B truth ν hν h hi hg).term
      (D 0 (wrapIter ν h.degree (D ν (D ν (D ν .zero))))) :=
  stockRootBound ν (2^h.depth) h.degree

theorem compileRawDegreeZero (B : Bank) (truth : Nat → List Nat → Bool) (ν : Nat) (hν : 0<ν)
    (h : Proof) (hi : h.initial) (hg : h.grade≤ν) :
    (compileRaw B truth ν hν h hi hg).proof.degree=0 := by
  change (EIter h.degree h).degree=0
  rw [EIterDegree]
  omega

/-- A normalized raw state has only axioms, repetition or ordinary
numerical heads. The high-domain case is excluded by literal outer D₀,
not by an assumed positivity or proof validity statement. -/
def NormalizedState.step {B : Bank} {truth : Nat → List Nat → Bool}
    (s : NormalizedState B truth) (n : Nat) :
    Option {t : NormalizedState B truth // LT t.term s.term} := by
  have hc : HeadChildren (RawIndex 0) (s.proof.head B truth) := by
    obtain ⟨q,hq⟩ := s.isD0
    rw [hq]
    exact Proof.Dchildren B truth 0 q
  cases he : s.proof.head B truth with
  | «axiom» => exact none
  | repetition q =>
    if hn : n=0 then
      let child := repetitionChild he s.witness
      have hq : RawIndex 0 q := by rw [he] at hc; exact hc
      exact some ⟨⟨q,hq,child.b,child.witness⟩,child.strict⟩
    else exact none
  | ordinary p =>
    cases hp : p n with
    | none => exact none
    | some q =>
      let child := ordinaryChild he n hp s.witness
      have hq : RawIndex 0 q := by rw [he] at hc; exact hc n q hp
      exact some ⟨⟨q,hq,child.b,child.witness⟩,child.strict⟩
  | high μ special eligible p =>
    exfalso
    obtain ⟨q,hq⟩ := s.isD0
    rw [hq] at he
    have hh := Proof.DheadBound B truth he
    omega

def NormalizedState.walk {B : Bank} {truth : Nat → List Nat → Bool}
    (s : NormalizedState B truth) : List Nat → Option (NormalizedState B truth)
  | [] => some s
  | n::ns =>
    match s.step n with
    | none => none
    | some child => child.val.walk ns

theorem NormalizedState.walkAppend {B : Bank} {truth : Nat → List Nat → Bool}
    (s : NormalizedState B truth) (xs ys : List Nat) :
    s.walk (xs++ys)=(s.walk xs).bind (fun t=>t.walk ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons n xs ih =>
    simp only [List.cons_append,walk]
    cases hs : s.step n with
    | none => rfl
    | some child => exact ih child.val

/-- Exact strict descent of the returned literal conventional term when
one actual source proof child is added to a successful path. -/
theorem NormalizedState.walkExtendStrict {B : Bank} {truth : Nat → List Nat → Bool}
    {s u v : NormalizedState B truth} {xs : List Nat} {n : Nat}
    (hu : s.walk xs=some u) (hv : s.walk (xs++[n])=some v) :
    LT v.term u.term := by
  rw [walkAppend,hu] at hv
  cases h : u.step n with
  | none => simp [walk,h] at hv
  | some child =>
    simp [walk,h] at hv
    subst v
    exact child.property

#print axioms compileRawRootLegal
#print axioms compileRawRootBound
#print axioms NormalizedState.walkExtendStrict

end ParameterFreeReaders.Buchholz.ID
