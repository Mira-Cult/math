import ParameterFreeReaders.BuchholzIDCompiler

namespace ParameterFreeReaders.Buchholz

/-- Direct decidable legality test on literal finite terms, used to
display the concrete compiler examples (not a general preservation
theorem for subsequent proof labels). -/
def headLEBool (i : Nat) (a : Term) : Term → Bool
  | .zero => true
  | .cons j b _ => decide (j<i) || (decide (j=i) && (before b a || decide (b=a)))

theorem headLEBool_iff (i : Nat) (a t : Term) :
    headLEBool i a t=true ↔ headLE i a t := by
  cases t <;> simp [headLEBool,headLE,before_iff]

def legalBool : Term → Bool
  | .zero => true
  | .cons i a t => legalBool a && legalBool t &&
      (G i a).all (fun b=>before b a) && headLEBool i a t

theorem legalBool_iff (t : Term) : legalBool t=true ↔ Legal t := by
  induction t with
  | zero => simp [legalBool,Legal]
  | cons i a t ia it =>
    simp [legalBool,Legal,ia,it,headLEBool_iff,List.all_eq_true,before_iff,O, and_assoc]

def Term.render : Term → String
  | .zero => "0"
  | .cons i a .zero => s!"D_{i}({a.render})"
  | .cons i a t => s!"D_{i}({a.render})+{t.render}"

namespace ID

/-- A legal checked state is a genuine conventional notation together
with the executable source proof witness. The runtime guard checks
legality of each returned term, not just the initial term. -/
structure CheckedState (B : Bank) (truth : Nat → List Nat → Bool) where
  raw : NormalizedState B truth
  legal : Legal raw.term

def compileChecked (B : Bank) (truth : Nat → List Nat → Bool) (ν : Nat) (hν : 0<ν)
    (h : Proof) (hi : h.initial) (hg : h.grade≤ν) : CheckedState B truth :=
  ⟨compileRaw B truth ν hν h hi hg,compileRawRootLegal B truth ν hν h hi hg⟩

/-- Legal return values and strict descent are enforced by the type.
Failure can mean an absent actual proof child or a failed legal-branch
guard. This does not assert that the latter cannot occur for all valid
source proofs. -/
def CheckedState.step {B : Bank} {truth : Nat → List Nat → Bool}
    (s : CheckedState B truth) (n : Nat) :
    Option {t : CheckedState B truth // LT t.raw.term s.raw.term} :=
  match s.raw.step n with
  | none => none
  | some t =>
    if h : legalBool t.val.term=true then
      some ⟨⟨t.val,(legalBool_iff _).mp h⟩,t.property⟩
    else none

def CheckedState.walk {B : Bank} {truth : Nat → List Nat → Bool}
    (s : CheckedState B truth) : List Nat → Option (CheckedState B truth)
  | [] => some s
  | n::ns =>
    match s.step n with
    | none => none
    | some child => child.val.walk ns

theorem CheckedState.walkAppend {B : Bank} {truth : Nat → List Nat → Bool}
    (s : CheckedState B truth) (xs ys : List Nat) :
    s.walk (xs++ys)=(s.walk xs).bind (fun t=>t.walk ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons n xs ih =>
    simp only [List.cons_append,walk]
    cases hs : s.step n with
    | none => rfl
    | some child => exact ih child.val

/-- Every successfully emitted label is legal and every successful
one-child extension of the actual proof path strictly decreases. -/
theorem CheckedState.walkExtendStrict {B : Bank} {truth : Nat → List Nat → Bool}
    {s u v : CheckedState B truth} {xs : List Nat} {n : Nat}
    (hu : s.walk xs=some u) (hv : s.walk (xs++[n])=some v) :
    Legal v.raw.term ∧ LT v.raw.term u.raw.term := by
  refine ⟨v.legal,?_⟩
  rw [walkAppend,hu] at hv
  cases h : u.step n with
  | none => simp [walk,h] at hv
  | some child =>
    simp [walk,h] at hv
    subst v
    exact child.property

#print axioms CheckedState.walkExtendStrict

end ID
end ParameterFreeReaders.Buchholz
