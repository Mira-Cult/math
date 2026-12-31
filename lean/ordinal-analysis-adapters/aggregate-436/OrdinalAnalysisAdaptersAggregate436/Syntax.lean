import OrdinalAnalysis.Aggregate
import OrderPotentialFormation

/-! Concrete finite-kind instance of the neutral aggregate formation.
This module verifies syntax/type correctness, not the semantic order
majorization or internal finite-order arithmetic WO proofs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk
namespace OrderFormation
open OrderPotential OrdinalAnalysis

def formation (g : Nat) : Aggregate.Formation Signature where
  Rule := Rule g
  arity {s} r := (premises s r.val).length
  premise {s} r i := (premises s r.val).get i
  alternatives := alternatives g

theorem ruleResult {g : Nat} {s : Signature} (r : Rule g s) :
    signatureOK g s = true := by
  have h := r.property
  simp [ruleCheck] at h
  exact h.1.1

structure SourceSyntax (g : Nat) (s : Signature) where
  term : Term
  admitted : signatureOK g s = true
  typed : Typed s.kinds s.context term s.result
  pure : Pure term

structure PotentialSyntax (g : Nat) (s : Signature) where
  term : Term
  admitted : signatureOK g s = true
  typed : Typed s.kinds (targetContext s) term (potential s.result)
  pure : Pure term

def sourceRule (g : Nat) {s : Signature} (r : Rule g s)
    (args : (i : Fin (premises s r.val).length) → SourceSyntax g ((premises s r.val).get i)) :
    SourceSyntax g s :=
  ⟨assemble s r.val (fun i=> (args i).term),
    ruleResult r, assembleTyped r _ (fun i=> (args i).typed),
    assemblePure s r.val _ (fun i=> (args i).pure)⟩

def potentialRule (g : Nat) {s : Signature} (r : Rule g s)
    (args : (i : Fin (premises s r.val).length) → PotentialSyntax g ((premises s r.val).get i)) :
    PotentialSyntax g s :=
  ⟨assemblePotential s r.val (fun i=> (args i).term),
    ruleResult r, assemblePotentialTyped r _ (fun i=> (args i).typed),
    assemblePotentialPure s r.val _ (fun i=> (args i).pure)⟩

def joinSyntax (g : Nat) (s : Signature) (p q : PotentialSyntax g s) :
    PotentialSyntax g s :=
  ⟨joinAt s p.term q.term, p.admitted,
    joinAtTyped p.admitted p.typed q.typed, joinAtPure s p.pure q.pure⟩

/-- The unit relation here deliberately records only type-safe syntax
formation. It is not the semantic embedding relation of the paper.
The separate semantic adapter must instantiate that relation rather
than reuse this unit witness as an order certificate. -/
def syntaxAlgebra (g : Nat) : Aggregate.Algebra.{0,0,0,0,0} (formation g) where
  Source := SourceSyntax g
  Potential := PotentialSyntax g
  source r a := sourceRule g r a
  potential r a := potentialRule g r a
  join := joinSyntax g
  Related _ _ _ := _root_.Unit
  relatedRule _ _ _ _ := _root_.Unit.unit
  relatedLeft _ _ _ _ _ := _root_.Unit.unit
  relatedRight _ _ _ _ _ := _root_.Unit.unit

/-- One actual pure operator term per finite signature, synthesized
from the fixed rule alternatives and higher-type join terms. -/
def synthTerm (g b n : Nat) (s : Signature) : Option Term :=
  ((syntaxAlgebra g).synth b n s).map PotentialSyntax.term

theorem synthTermTyped {g b n : Nat} {s : Signature} {t : Term}
    (h : synthTerm g b n s = some t) :
    Typed s.kinds (targetContext s) t (potential s.result) ∧ Pure t := by
  unfold synthTerm at h
  cases e : (syntaxAlgebra g).synth b n s with
  | none => simp [e] at h
  | some p =>
    simp [e] at h
    subst t
    exact ⟨p.typed,p.pure⟩

theorem synthTermPresent (g b n : Nat) (s : Signature) :
    (synthTerm g b n s).isSome = true ↔
      Nonempty (Aggregate.Derivation (formation g) b n s) := by
  unfold synthTerm
  rw [Option.isSome_map]
  exact (syntaxAlgebra g).present_iff b n s

/-- The fixed primitive context, with opaque order carrier at type
variable zero. The operations have the declared ordinary order types;
their semantic interpretation is independent of this syntax module. -/
def I : Ty := .var 0

def primitiveContext : List Ty :=
  [I, I, .arr I (.arr I I), .arr I (.arr I I), .arr I I, .arr (.arr CN I) I]

def root : Signature := ⟨[.star],primitiveContext,I⟩

def stageTerm (g b : Nat) : Option Term := synthTerm g b b root

theorem stageTyped {g b : Nat} {t : Term} (h : stageTerm g b = some t) :
    Typed root.kinds (targetContext root) t I ∧ Pure t :=
  synthTermTyped h

theorem poolCoverage (g : Nat) : Aggregate.PoolCoverage (formation g) :=
  ⟨fun _ _ h _ _ hr=>alternativesMono h hr,fun _ r=>alternativesCover r⟩

/-- Every finite independent constructor formation is represented
verbatim at some diagonal aggregate stage. This covers the explicit
local-conversion formation grammar; no type normalization theorem
for arbitrary annotated terms is asserted here. -/
theorem treeBound {g : Nat} {s : Signature} (t : Aggregate.Tree (formation g) s) :
    ∃ b, ∃ d : Aggregate.Derivation (formation g) b b s, d.tree = t :=
  t.diagonalBound (poolCoverage g)

noncomputable def selectFormation {g : Nat} {s : Signature}
    (t : Aggregate.Tree (formation g) s) :
    Σ b : Nat, Aggregate.Derivation (formation g) b b s :=
  Aggregate.Algebra.chooseStage (poolCoverage g) t

theorem selectFormationExact {g : Nat} {s : Signature}
    (t : Aggregate.Tree (formation g) s) :
    (syntaxAlgebra g).evaluate (selectFormation t).1 (selectFormation t).2 =
      (syntaxAlgebra g).evaluateTree t :=
  (syntaxAlgebra g).chooseStage_eval (poolCoverage g) t

theorem everyTreeHasAggregate {g : Nat} {s : Signature}
    (t : Aggregate.Tree (formation g) s) :
    ∃ b p, synthTerm g b b s = some p ∧
        Typed s.kinds (targetContext s) p (potential s.result) ∧ Pure p := by
  let d := selectFormation t
  have h := (synthTermPresent g d.1 d.1 s).mpr ⟨d.2⟩
  cases e : synthTerm g d.1 d.1 s with
  | none => simp [e] at h
  | some p => exact ⟨d.1,p,e,synthTermTyped e⟩

#print axioms treeBound
#print axioms everyTreeHasAggregate
#print axioms synthTermTyped
#print axioms synthTermPresent
#print axioms stageTyped
end OrderFormation
end NativeLongAsk
