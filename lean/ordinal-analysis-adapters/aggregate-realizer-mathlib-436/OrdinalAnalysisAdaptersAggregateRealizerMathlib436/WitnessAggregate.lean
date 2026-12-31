import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.WitnessFormation
import OrdinalAnalysisAdaptersAggregate436.StageAddresses
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderFormation

structure WitnessSource (g : Nat) (s : Signature) where
  original : SemanticSource g s
  valid : WitnessSourceValid s original.term

structure WitnessPotential (g : Nat) (s : Signature) where
  original : SemanticPotential g s
  valid : WitnessTargetValid s original.term

structure FormationRealizes (s : Signature) (t p : Term) where
  code : RCode
  valid : WitnessMajorizes s t p code

def witnessedSourceRule (g : Nat) {s : Signature} (r : Rule g s)
    (args : (i : Fin (premises s r.val).length)→WitnessSource g ((premises s r.val).get i)) : WitnessSource g s :=
  ⟨semanticSourceRule g r (fun i=>(args i).original),witnessSourceRuleValid r _ (fun i=>(args i).valid)⟩

def witnessedPotentialRule (g : Nat) {s : Signature} (r : Rule g s)
    (args : (i : Fin (premises s r.val).length)→WitnessPotential g ((premises s r.val).get i)) : WitnessPotential g s :=
  ⟨semanticPotentialRule g r (fun i=>(args i).original),witnessTargetRuleValid r _ (fun i=>(args i).valid)⟩

def witnessedPotentialJoin (g : Nat) (s : Signature) (p q : WitnessPotential g s) : WitnessPotential g s :=
  ⟨semanticJoin g s p.original q.original,witnessTargetJoin p.valid q.valid⟩

/-- The relation now carries an actual recursive evidence transformer.
Source and potential syntax are the existing semantic algebra,
projected literally without changing any formation or join choice. -/
noncomputable def effectiveSemanticAlgebra (g : Nat) : Aggregate.Algebra.{0,0,0,0,0} (formation g) where
  Source := WitnessSource g
  Potential := WitnessPotential g
  source r a := witnessedSourceRule g r a
  potential r p := witnessedPotentialRule g r p
  join := witnessedPotentialJoin g
  Related s t p := FormationRealizes s t.original.term p.original.term
  relatedRule r a p h := ⟨formationWitness _ r.val (fun i=>(h i).code),
    witnessMajorRule r _ _ _ (fun i=>(a i).valid) (fun i=>(p i).valid) (fun i=>(h i).valid)⟩
  relatedLeft s _ _ q h := ⟨joinWitness false s.result h.code,witnessMajorJoinLeft h.valid q.valid⟩
  relatedRight s _ p _ h := ⟨joinWitness true s.result h.code,witnessMajorJoinRight p.valid h.valid⟩

/-- Generic projection transports a finite option collection without
changing absence, rule order or chosen components. -/
theorem aggregateCollectMap {n : Nat} {A B : Fin n→Type}
    (m : ∀ i,A i→B i) (xs : ∀ i,Option (A i)) :
    (Aggregate.collect xs).map (fun f i=>m i (f i))=Aggregate.collect (fun i=>(xs i).map (m i)) := by
  induction n with
  | zero =>
    change some (fun i=>m i (Fin.elim0 i))=some (fun i=>Fin.elim0 i)
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [Aggregate.collect,Aggregate.collect]
    have e := ih (fun i=>m i.succ) (fun i=>xs i.succ)
    rw [←e]
    cases h : xs 0 <;> cases ht : Aggregate.collect (fun i : Fin n=>xs i.succ) <;> simp
    funext i
    exact Fin.cases rfl (fun _=>rfl) i

theorem aggregateFoldMap {A B : Type} (m : A→B) (f : A→A→A) (g : B→B→B)
    (h : ∀ a b,m (f a b)=g (m a) (m b)) (xs : List (Option A)) :
    (Aggregate.fold f xs).map m=Aggregate.fold g (xs.map (Option.map m)) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    simp only [Aggregate.fold,List.map_cons,←ih]
    cases x <;> cases Aggregate.fold f xs <;> simp [Aggregate.merge,h]

theorem witnessedEvaluateTreeOriginal {g : Nat} {s : Signature} (t : Aggregate.Tree (formation g) s) :
    ((effectiveSemanticAlgebra g).evaluateTree t).original=(semanticAlgebra g).evaluateTree t := by
  induction t with
  | node r kids ih =>
    change semanticSourceRule g r (fun i=>((effectiveSemanticAlgebra g).evaluateTree (kids i)).original)=
      semanticSourceRule g r (fun i=>(semanticAlgebra g).evaluateTree (kids i))
    congr
    funext i
    exact ih i

theorem witnessedSynthOriginal (g b n : Nat) (s : Signature) :
    ((effectiveSemanticAlgebra g).synth b n s).map WitnessPotential.original=(semanticAlgebra g).synth b n s := by
  induction n generalizing s with
  | zero=>rfl
  | succ n ih =>
    simp only [Aggregate.Algebra.synth]
    rw [aggregateFoldMap WitnessPotential.original ((effectiveSemanticAlgebra g).join s) ((semanticAlgebra g).join s) (fun _ _=>rfl)]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro r hr
    unfold Aggregate.Algebra.candidate
    simp only [Function.comp_apply,Option.map_map]
    change (Aggregate.collect (fun i=>(effectiveSemanticAlgebra g).synth b n ((formation g).premise r i))).map
        (fun xs=>semanticPotentialRule g r (fun i=>(xs i).original)) =
      (Aggregate.collect (fun i=>(semanticAlgebra g).synth b n ((formation g).premise r i))).map (semanticPotentialRule g r)
    let rr : Rule g s := r
    calc
      _ = ((Aggregate.collect (fun i=>(effectiveSemanticAlgebra g).synth b n ((formation g).premise r i))).map
        (fun xs i=>(xs i).original)).map (semanticPotentialRule g rr) := by rw [Option.map_map];rfl
      _ = _ := by
        rw [aggregateCollectMap]
        congr 1
        apply congrArg Aggregate.collect
        funext i
        exact ih _

/-- Every actual finite formation has an effective witness transformer
into the exact actual aggregate potential at some finite stage. The
unselected branches use their independently proved witnessed validity.
The theorem quantifies over arbitrary admitted witnessed environments;
the primitive root instance is a separate remaining step. -/
theorem effectiveFormationMajorized {g : Nat} {s : Signature} (t : Aggregate.Tree (formation g) s) :
    ∃ b p c,(semanticAlgebra g).synth b b s=some p ∧
      WitnessMajorizes s ((semanticAlgebra g).evaluateTree t).term p.term c := by
  obtain ⟨b,d,hd⟩ := treeBound t
  have hw := (effectiveSemanticAlgebra g).dominate b d
  cases eq : (effectiveSemanticAlgebra g).synth b b s with
  | none=>rw [eq] at hw;exact PEmpty.elim hw
  | some p =>
    rw [eq] at hw
    have hEq := (effectiveSemanticAlgebra g).evaluate_tree b d
    rw [hd] at hEq
    have hRel : FormationRealizes s ((effectiveSemanticAlgebra g).evaluateTree t).original.term p.original.term := hEq ▸ hw
    have hSynth := witnessedSynthOriginal g b b s
    rw [eq] at hSynth
    obtain ⟨code,hrel⟩ := hRel
    refine ⟨b,p.original,code,hSynth.symm,?_⟩
    rw [witnessedEvaluateTreeOriginal] at hrel
    exact hrel

#print axioms witnessedSynthOriginal
#print axioms effectiveFormationMajorized
end NativeLongAsk.OrderSemantic