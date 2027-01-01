import OrdinalAnalysis.IndexedOrdinal

/-! An unbounded-arity negative control: all labels have their numerical
arity, and an application denotes its label provided every operand
denotes zero. This is exact canonical syntax for ordinary natural
ordinals, but the structural semantics contract does not assert why
one selected primitive alphabet is mathematically informative. -/
set_option autoImplicit false
namespace OrdinalAnalysis.IndexedOrdinalExample

def sig : IndexedOrdinalSignature := ⟨id, fun _ => True⟩
abbrev Term := IndexedOrdinalTerm sig

def interpret : IndexedOrdinalInterpretation sig Nat where
  apply r v := if ∀ i, v i = 0 then some r else none

def zero : Term := .app 0 (fun i => nomatch i)
def canonical (n : Nat) : Term := .app n (fun _ => zero)

theorem zeroDenotes : interpret.Denotes (fun x : Empty => nomatch x) zero 0 := by
  refine .app 0 _ (fun i => nomatch i) 0 trivial (fun i => nomatch i) ?_
  rfl

theorem canonicalDenotes (n : Nat) :
    interpret.Denotes (fun x : Empty => nomatch x) (canonical n) n := by
  refine .app n _ (fun _ => 0) n trivial (fun _ => zeroDenotes) ?_
  simp [interpret]

theorem denotesCanonical {t : Term} {n : Nat}
    (h : interpret.Denotes (fun x : Empty => nomatch x) t n) :
    t = canonical n := by
  induction h with
  | var x => nomatch x
  | app r args values value legal children equation ih =>
    change (if ∀ i, values i = 0 then some r else none) = some value at equation
    split at equation
    next hv =>
      have e := Option.some.inj equation
      subst value
      change OpenIndexedOrdinalTerm.app r args = OpenIndexedOrdinalTerm.app r _
      congr
      funext i
      have hi := ih i
      rw [hv i] at hi
      have z : canonical 0 = zero := by
        unfold canonical zero
        congr
        funext j
        nomatch j
      exact hi.trans z
    next => contradiction

def top : Term → Nat
  | .var x => nomatch x
  | .app r _ => r

@[simp] theorem topCanonical (n : Nat) : top (canonical n) = n := rfl

def notationOrder : Order Term where
  legal t := t = canonical (top t)
  before a b := top a < top b

theorem indexedGeneration : Capability.Notation.IndexedOrdinalGeneration
    interpret notationOrder (fun t => top t.val) where
  domain t := by
    constructor
    · intro h
      change t = canonical (top t) at h
      refine ⟨top t,?_⟩
      have ht := canonicalDenotes (top t)
      conv at ht => lhs; rw [←h]
      exact ht
    · rintro ⟨n,h⟩
      have ht := denotesCanonical h
      change t = canonical (top t)
      rw [ht,topCanonical]
  valueExact t := by
    have ht := canonicalDenotes (top t.val)
    have h : t.val=canonical (top t.val) := t.property
    conv at ht => lhs; rw [←h]
    exact ht

end OrdinalAnalysis.IndexedOrdinalExample
#print axioms OrdinalAnalysis.IndexedOrdinalExample.indexedGeneration
