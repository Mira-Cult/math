import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.FormationCandidateWitness
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.ErasedAggregateSynthesis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open OrdinalAnalysis NativeLongAsk OrderFormation

theorem optionCodeCast {A : Type} {W : A→Type} (c : ∀ a,W a→RCode)
    {x y : Option A} (e : x=y) (h : Aggregate.AtOption W y) :
    optionCode c x (cast (congrArg (Aggregate.AtOption W) e.symm) h)=optionCode c y h := by
  subst y; rfl

abbrev actualWitnessAlgebra (g : Nat) := effectiveSemanticAlgebraWith K rfl g

def dominateCode {g b n : Nat} {s : Signature} (d : Aggregate.Derivation (formation g) b n s) : RCode :=
  optionCode (fun _ w=>w.code) ((actualWitnessAlgebra g).synth b n s)
    ((actualWitnessAlgebra g).dominate b d)

theorem dominateCodeExact {g b n : Nat} {s : Signature} (d : Aggregate.Derivation (formation g) b n s) :
    dominateCode d=boundedFormationWitness K rfl d := by
  unfold dominateCode boundedFormationWitness
  dsimp only
  split
  · rename_i h
    have e:=(actualWitnessAlgebra g).isPresent_ofDerivation b d
    rw [h] at e; contradiction
  · rename_i p h
    exact (optionCodeCast (fun _ w=>w.code) h.symm ((actualWitnessAlgebra g).dominate b d)).symm

theorem resultCodeExact {g b n : Nat} {s : Signature} (d : Aggregate.Derivation (formation g) b n s) :
    (boundedEffectiveResult K rfl d).code=dominateCode d := by
  rw [dominateCodeExact]
  unfold boundedEffectiveResult boundedFormationWitness
  dsimp only
  split
  · rename_i h
    have e := (actualWitnessAlgebra g).isPresent_ofDerivation b d
    rw [h] at e
    contradiction
  · rfl

theorem candidateCodeExact {g b n : Nat} {s : Signature} (r : Rule g s)
    (ds : (i:Fin (premises s r.val).length)→Aggregate.Derivation (formation g) b n ((premises s r.val).get i)) :
    let A := actualWitnessAlgebra g
    let a := fun i=>A.evaluate b (ds i)
    optionCode (fun _ w=>w.code) (A.candidate (A.synth b n) r)
      (A.candidateWitness (A.synth b n) r a (fun i=>A.dominate b (ds i)))=
        rawWitnessRule (r.val,List.ofFn fun i=>dominateCode (ds i)) := by
  dsimp only
  rw [liftCandidateEq]
  change optionCode (fun (p : WitnessPotential g s) (w : FormationRealizes s (witnessedSourceRule g r (fun i=>(actualWitnessAlgebra g).evaluate b (ds i))).original.term p.original.term)=>w.code) ((Aggregate.collect (fun i=>(actualWitnessAlgebra g).synth b n ((premises s r.val).get i))).map
    ((actualWitnessAlgebra g).potential r)) _ = _
  rw [rawWitnessRuleExact]
  apply liftCandidateCode
  · change (premises s r.val).length≤2
    cases r.val <;> simp [premises]
  · intro p h
    rfl

theorem dominateCodeStep {g b n : Nat} {s : Signature}
    (i : Fin ((formation g).alternatives b s).length)
    (ds : (j : Fin ((formation g).arity ((formation g).alternatives b s |>.get i)))→
      Aggregate.Derivation (formation g) b n ((formation g).premise ((formation g).alternatives b s |>.get i) j)) :
    dominateCode (n:=n+1) ⟨i,ds⟩ =
      transportWitness s.result
        (((formation g).alternatives b s).map (fun r=>((actualWitnessAlgebra g).candidate ((actualWitnessAlgebra g).synth b n) r).isSome))
        i.val (rawWitnessRule (((formation g).alternatives b s |>.get i).val,List.ofFn fun j=>dominateCode (ds j))) := by
  let A := actualWitnessAlgebra g
  let r := ((formation g).alternatives b s).get i
  let a := fun j=>A.evaluate b (ds j)
  let xs := ((formation g).alternatives b s).map (A.candidate (A.synth b n))
  let k : Fin xs.length := ⟨i.val,by simp [xs]⟩
  let w := A.candidateWitness (A.synth b n) r a (fun j=>A.dominate b (ds j))
  have e : xs.get k = A.candidate (A.synth b n) r := by simp [xs,k,r]
  have H := transportWitnessExact (A.join s) (A.relatedLeft s (A.source r a))
    (A.relatedRight s (A.source r a)) s.result (fun _ h=>h.code)
    (by intros; rfl) (by intros; rfl) xs k (cast (congrArg (Aggregate.AtOption (A.Related s (A.source r a))) e.symm) w)
  rw [optionCodeCast _ e w] at H
  have HC := candidateCodeExact r ds
  change optionCode (fun _ h=>h.code) (A.candidate (A.synth b n) r) w=_ at HC
  rw [HC] at H
  unfold dominateCode
  rw [Aggregate.Algebra.dominate]
  change optionCode (fun _ h=>h.code) (Aggregate.fold (A.join s) xs)
    (Aggregate.foldWitness (A.join s) (A.relatedLeft s (A.source r a)) (A.relatedRight s (A.source r a)) xs k
      (cast (congrArg (Aggregate.AtOption (A.Related s (A.source r a))) e.symm) w)) = _
  have E : xs.map Option.isSome = (((formation g).alternatives b s).map
      (fun r=>((actualWitnessAlgebra g).candidate ((actualWitnessAlgebra g).synth b n) r).isSome)) := by
    simp only [xs,List.map_map,Function.comp_def,A]
  rw [E] at H
  exact H

#print axioms dominateCodeExact
#print axioms resultCodeExact
#print axioms candidateCodeExact
#print axioms dominateCodeStep
end NativeLongAsk.OrderSemantic.ErasedSynthesis
