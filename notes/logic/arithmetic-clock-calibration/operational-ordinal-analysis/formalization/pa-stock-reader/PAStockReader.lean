import PAStockImport
import ModeAcaFirstChecked

/-! Data-valued proof embedding from the first-order PA predicate calculus
into the checked finite-recursor reader. The accepted end sequent has an
arbitrary total stream graph and the canonical numerical computation
equations of the input PR comparator, both as free predicate parameters.
No source set quantifier, comprehension or output-dependent admission. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PAStock
open Z3Source
open Subclock.Deduction Subclock.Deduction.Aca
open Subclock.FiniteType.Extract
open Aperture.Bridge (PR)

def Proof.cap (n r : Nat) : Proof → Nat
  | .ind a => recipeLevel (decoded (n:=n+1) (r:=r) a.raw)
  | .cut _ p q | .impL p q | .andR p q | .orL p q => max (p.cap n r) (q.cap n r)
  | .wkL _ p | .wkR _ p | .ctrL p | .ctrR p | .unfocusL _ p | .unfocusR _ p |
    .negL p | .negR p | .impR p | .andL1 _ p | .andL2 _ p | .orR1 _ p | .orR2 _ p |
    .allL _ _ p | .exR _ _ p => p.cap n r
  | .allR _ _ p | .exL _ _ p => p.cap (n+1) r
  | _ => 0

theorem Proof.gate {l n r : Nat} (p : Proof) (h : p.cap n r ≤ l) :
    FirstOrderGate l n r p.raw := by
  induction p generalizing n r <;>
    simp_all [Proof.raw,Proof.cap,FirstOrderGate,Nat.max_le]

theorem Proof.cap_gate (n r : Nat) (p : Proof) :
    FirstOrderGate (p.cap n r) n r p.raw := p.gate (Nat.le_refl _)

def Input (p : PR 2) (pf : Proof) : Prop :=
  pf.infer 0 2 = some (firstOrderSentence p)

instance (p : PR 2) (pf : Proof) : Decidable (Input p pf) :=
  inferInstanceAs (Decidable (pf.infer 0 2 = some (firstOrderSentence p)))

abbrev Output (p : PR 2) := (l : Nat) × Reader (some l) p

def compile (p : PR 2) (pf : Proof) (h : Input p pf) : Output p :=
  ⟨pf.cap 0 2,compileFirstOrder _ p pf.raw ⟨pf.cap_gate 0 2,h⟩⟩

def compileChecked (p : PR 2) (pf : Proof) : Option (Output p) :=
  if h : Input p pf then some (compile p pf h) else none

theorem compileChecked_spec (p : PR 2) (pf : Proof) :
    (compileChecked p pf).isSome = true ↔ Input p pf := by
  unfold compileChecked
  by_cases h : Input p pf <;> simp [h]

theorem compile_bound (p : PR 2) (pf : Proof) (h : Input p pf) :
    (compile p pf h).2.height ≤ (compile p pf h).1 :=
  Reader.bound _

theorem compileChecked_bound {p : PR 2} {pf : Proof} {out : Output p}
    (_h : compileChecked p pf = some out) : out.2.height ≤ out.1 :=
  Reader.bound _

theorem compileChecked_cap {p : PR 2} {pf : Proof} {out : Output p}
    (h : compileChecked p pf = some out) : out.1 = pf.cap 0 2 := by
  unfold compileChecked at h
  split at h
  · injection h with e
    subst out
    rfl
  · cases h

/-- Accept exact legacy raw proof trees in the independently delimited
first-order grammar, and reject everything else before compilation. -/
def compileRawChecked (p : PR 2) (pf : Pf) : Option (Output p) :=
  match Proof.importChecked pf with
  | none => none
  | some q => compileChecked p q

theorem compileRawChecked_spec (p : PR 2) (pf : Pf) :
    (compileRawChecked p pf).isSome = true ↔
      ∃ q : Proof, q.raw = pf ∧ Input p q := by
  unfold compileRawChecked
  cases h : Proof.importChecked pf with
  | none =>
    constructor
    · simp
    · rintro ⟨q,e,_⟩
      have j : Proof.importChecked pf = some q := e ▸ Proof.import_readback q
      rw [h] at j
      contradiction
  | some q =>
    rw [compileChecked_spec]
    refine ⟨fun a => ⟨q,Proof.import_exact h,a⟩,?_⟩
    rintro ⟨r,e,a⟩
    have hr : r.raw = q.raw := e.trans (Proof.import_exact h).symm
    have := Proof.raw_injective hr
    subst r
    exact a

#print axioms compileRawChecked_spec
#print axioms Proof.gate
#print axioms compileChecked_spec
#print axioms compileChecked_bound
#print axioms compileChecked_cap
end PAStock
