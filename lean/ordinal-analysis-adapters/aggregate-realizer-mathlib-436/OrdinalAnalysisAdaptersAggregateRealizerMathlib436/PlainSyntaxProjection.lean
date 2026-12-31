import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.WitnessAggregate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderFormation

/-- Proof-erased evaluator for exactly the original aggregate grammar.
It uses the same alternatives and the same join operations, in the
same order, with no semantic witness fields in the runtime value. -/
def plainSyntaxAlgebra (g : Nat) : Aggregate.Algebra.{0,0,0,0,0} (formation g) where
  Source _:=Term
  Potential _:=Term
  source r a:=assemble _ r.val a
  potential r a:=assemblePotential _ r.val a
  join := joinAt
  Related _ _ _ := _root_.Unit
  relatedRule _ _ _ _ := _root_.Unit.unit
  relatedLeft _ _ _ _ _ := _root_.Unit.unit
  relatedRight _ _ _ _ _ := _root_.Unit.unit

theorem plainSyntaxExact (g b n : Nat) (s : Signature) :
    ((semanticAlgebra g).synth b n s).map (fun p=>p.term)=(plainSyntaxAlgebra g).synth b n s := by
  induction n generalizing s with
  | zero=>rfl
  | succ n ih =>
    simp only [Aggregate.Algebra.synth]
    erw [aggregateFoldMap (fun p : SemanticPotential g s=>p.term) ((semanticAlgebra g).join s)
      ((plainSyntaxAlgebra g).join s) (fun _ _=>rfl)]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro r hr
    unfold Aggregate.Algebra.candidate
    simp only [Function.comp_apply,Option.map_map]
    change (Aggregate.collect (fun i=>(semanticAlgebra g).synth b n ((formation g).premise r i))).map
        (fun xs=>assemblePotential s r.val (fun i=>(xs i).term)) =
      (Aggregate.collect (fun i=>(plainSyntaxAlgebra g).synth b n ((formation g).premise r i))).map (assemblePotential s r.val)
    calc
      _ = ((Aggregate.collect (fun i=>(semanticAlgebra g).synth b n ((formation g).premise r i))).map
        (fun xs i=>(xs i).term)).map (assemblePotential s r.val) := by rw [Option.map_map];rfl
      _ = _ := by
        apply congrArg (Option.map (assemblePotential s r.val))
        calc
          _ = Aggregate.collect (fun i=>((semanticAlgebra g).synth b n ((formation g).premise r i)).map (fun p=>p.term)) :=
            aggregateCollectMap (fun i (p : SemanticPotential g ((formation g).premise r i))=>p.term) _
          _ = _ := by
            apply congrArg Aggregate.collect
            funext i
            exact ih _

#print axioms plainSyntaxExact
end NativeLongAsk.OrderSemantic
