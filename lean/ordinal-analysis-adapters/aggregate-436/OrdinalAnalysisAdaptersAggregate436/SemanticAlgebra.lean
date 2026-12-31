import OrdinalAnalysisAdaptersAggregate436.SignatureSemantics
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderPotential OrderFormation

structure SemanticSource (g : Nat) (s : Signature) extends SourceSyntax g s where
  valid : SourceValid s term
structure SemanticPotential (g : Nat) (s : Signature) extends PotentialSyntax g s where
  valid : TargetValid s term

def semanticSourceRule (g : Nat) {s : Signature} (r : Rule g s)
    (args : (i : Fin (premises s r.val).length) → SemanticSource g ((premises s r.val).get i)) :
    SemanticSource g s :=
  ⟨sourceRule g r (fun i=>(args i).toSourceSyntax),sourceRuleValid r _ (fun i=>(args i).valid)⟩

def semanticPotentialRule (g : Nat) {s : Signature} (r : Rule g s)
    (args : (i : Fin (premises s r.val).length) → SemanticPotential g ((premises s r.val).get i)) :
    SemanticPotential g s :=
  ⟨potentialRule g r (fun i=>(args i).toPotentialSyntax),targetRuleValid r _ (fun i=>(args i).valid)⟩

def semanticJoin (g : Nat) (s : Signature) (p q : SemanticPotential g s) : SemanticPotential g s :=
  ⟨joinSyntax g s p.toPotentialSyntax q.toPotentialSyntax,targetJoin p.valid q.valid⟩

def semanticAlgebra (g : Nat) : Aggregate.Algebra.{0,0,0,0,0} (formation g) where
  Source := SemanticSource g
  Potential := SemanticPotential g
  source r a := semanticSourceRule g r a
  potential r a := semanticPotentialRule g r a
  join := semanticJoin g
  Related s t p := PLift (Majorizes s t.term p.term)
  relatedRule r a p h := ⟨majorRule r _ _ (fun i=>(a i).valid) (fun i=>(p i).valid) (fun i=>(h i).down)⟩
  relatedLeft _ _ _ t h := ⟨majorJoinLeft h.down t.valid⟩
  relatedRight _ _ p _ h := ⟨majorJoinRight p.valid h.down⟩

/-- The same finite-signature synthesis computes one potential. Its
proof fields are erased by Lean's compiler; no semantic oracle occurs
in the operation determining the term. -/
def semanticStageTerm (g b : Nat) : Option Term :=
  ((semanticAlgebra g).synth b b root).map (fun p=>p.term)

theorem everyFormationMajorized {g : Nat} {s : Signature}
    (t : Aggregate.Tree (formation g) s) :
    ∃ b p, (semanticAlgebra g).synth b b s = some p ∧
      Majorizes s ((semanticAlgebra g).evaluateTree t).term p.term := by
  obtain ⟨b,d,hd⟩ := treeBound t
  have hw := (semanticAlgebra g).dominate b d
  cases eq : (semanticAlgebra g).synth b b s with
  | none => rw [eq] at hw; exact PEmpty.elim hw
  | some p =>
    rw [eq] at hw
    have e := (semanticAlgebra g).evaluate_tree b d
    rw [hd] at e
    exact ⟨b,p,eq,e ▸ hw.down⟩

#print axioms everyFormationMajorized
#print axioms semanticAlgebra
end NativeLongAsk.OrderSemantic