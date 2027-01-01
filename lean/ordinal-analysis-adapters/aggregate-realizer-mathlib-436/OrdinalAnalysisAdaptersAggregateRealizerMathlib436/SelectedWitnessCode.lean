import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.FormationWitnessRosterComputable
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.FormationOpenStageSearch

/-! Select the exact first original witness from the actual ordered
finite derivation roster. The returned numeric Code is the one in
boundedEffectiveResult, not merely another machine with the same graph. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrdinalAnalysis OrderFormation OpenAggregate
open NativeQuery.NativeChronologicalOracle NativeQuery.NativeAnnotationErasure
open scoped NativeQuery.NativeSyntaxPrimcodable

def closedTargetTerm (p : Nat×Nat) :=
  paddedSourceShapeTerm (proofReader (chosenClockInput p.1 p.2)).term

theorem closedTargetTermComputable : Computable closedTargetTerm :=
  paddedSourceShapeTermComputable.comp chosenClockTermComputable

def closedWitnessItem (p : Nat×Nat) : Option WitnessItem :=
  (witnessRoster p.1 (chosenClockStage p.1 p.2) (chosenClockStage p.1 p.2) root).find?
    (fun a=>decide (shape a.1=shape (closedTargetTerm p)))

def closedWitnessCode (p : Nat×Nat) : RCode :=
  ((closedWitnessItem p).map Prod.snd).getD .zero

theorem chosenClockDerivationHit (g d : Nat) :
    boundedShapeHit g (chosenClockStage g d) (padShape (compiledRoot (proofReader (chosenClockInput g d)).term))=
      some (chosenClockDerivation g d) := by
  unfold chosenClockDerivation acceptedClockDerivation selectShapeDerivation
  exact (Option.some_get _).symm

theorem closedWitnessCodeExact (p : Nat×Nat) :
    closedWitnessCode p=(boundedEffectiveResult K rfl (chosenClockDerivation p.1 p.2)).code := by
  unfold closedWitnessCode closedWitnessItem
  rw [witnessRosterExact,derivItems,List.find?_map]
  have E : (fun d : Aggregate.Derivation (formation p.1) (chosenClockStage p.1 p.2) (chosenClockStage p.1 p.2) root=>
      decide (shape (treeTerm d.tree)=shape (closedTargetTerm p))) =
    shapeMatch p.1 (chosenClockStage p.1 p.2) (padShape (compiledRoot (proofReader (chosenClockInput p.1 p.2)).term)) := by
    funext d; rw [show shape (closedTargetTerm p)=padShape (compiledRoot (proofReader (chosenClockInput p.1 p.2)).term) from paddedSourceShapeTermExact _]
    rfl
  simp only [Function.comp_def]
  rw [show _ = shapeMatch p.1 (chosenClockStage p.1 p.2) (padShape (compiledRoot (proofReader (chosenClockInput p.1 p.2)).term)) from E]
  change (((boundedShapeHit p.1 (chosenClockStage p.1 p.2) (padShape (compiledRoot (proofReader (chosenClockInput p.1 p.2)).term))).map
    (fun d=>(treeTerm d.tree,dominateCode d))).map Prod.snd).getD .zero = _
  rw [chosenClockDerivationHit,resultCodeExact]
  rfl

def openTargetTerm (p : Nat×Nat) := renamedClosedTerm (compileUniformClockDefault p.1 p.2).term
theorem openTargetTermComputable : Computable openTargetTerm :=
  (renamedClosedTermComputable.comp closedStageTermComputable).of_eq fun p=>by rw [closedStageTermExact]; rfl

def selectedOpenDerivation (p : Nat×Nat) :
    Aggregate.Derivation (formation p.1) (compileUniformOrdinary p.1 p.2).stage (compileUniformOrdinary p.1 p.2).stage openRoot :=
  selectOpenTermDerivation p.1 (openTargetTerm p) (selectedOpenTree p.1 p.2)

def openWitnessItem (p : Nat×Nat) : Option WitnessItem :=
  (witnessRoster p.1 (compileUniformOrdinary p.1 p.2).stage (compileUniformOrdinary p.1 p.2).stage openRoot).find?
    (fun a=>decide (a.1=openTargetTerm p))

def openWitnessCode (p : Nat×Nat) : RCode :=
  ((openWitnessItem p).map Prod.snd).getD .zero

theorem openDerivationHit (p : Nat×Nat) :
    boundedOpenTermHit p.1 (compileUniformOrdinary p.1 p.2).stage (openTargetTerm p)=some (selectedOpenDerivation p) := by
  unfold selectedOpenDerivation selectOpenTermDerivation
  exact (Option.some_get _).symm

theorem openWitnessCodeExact (p : Nat×Nat) :
    openWitnessCode p=(boundedEffectiveResult K rfl (selectedOpenDerivation p)).code := by
  unfold openWitnessCode openWitnessItem
  rw [witnessRosterExact,derivItems,List.find?_map]
  change (((boundedOpenTermHit p.1 (compileUniformOrdinary p.1 p.2).stage (openTargetTerm p)).map
    (fun d=>(treeTerm d.tree,dominateCode d))).map Prod.snd).getD .zero=_
  rw [openDerivationHit,resultCodeExact]
  rfl

theorem findComputable {A B : Type} [Primcodable A] [Primcodable B]
    {f : A→List B} {p : A→B→Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable (fun a=>(f a).find? (p a)) := by
  let T := A×Option B×B
  let step := fun (a:A) (o:Option B) (b:B)=>if o.isSome then o else if p a b then some b else none
  have S : Computable (fun q:T=>step q.1 q.2.1 q.2.2) :=
    computableIte (Primrec.option_isSome.to_comp.comp (Computable.fst.comp Computable.snd))
      (Computable.fst.comp Computable.snd)
      (computableIte (hp.comp Computable.fst (Computable.snd.comp Computable.snd))
        (Primrec.option_some.to_comp.comp (Computable.snd.comp Computable.snd)) (Computable.const none))
  have H := Computable.listFoldl f (fun _=>(none:Option B)) step hf (Computable.const none) S
  exact H.of_eq fun a=>by
    have E : ∀ (xs : List B) (o : Option B), xs.foldl (step a) o=o.orElse (fun _=>xs.find? (p a)) := by
      intro xs; induction xs with
      | nil=>intro o; cases o <;> rfl
      | cons b bs ih=>intro o; rw [List.foldl_cons,ih]; cases o <;> cases h:p a b <;> simp [step,h]
    exact E (f a) none

theorem closedWitnessItemComputable : Computable closedWitnessItem := by
  have H : Computable (fun p:Nat×Nat=>witnessRoster p.1 (chosenClockStage p.1 p.2) (chosenClockStage p.1 p.2) root) :=
    witnessRosterComputable.comp (Computable.fst.pair (chosenClockStageComputable.pair
      (chosenClockStageComputable.pair (Computable.const root))))
  exact findComputable H (skeletonMatchComputable.comp (Computable.fst.comp Computable.snd)
    (closedTargetTermComputable.comp Computable.fst))

theorem closedWitnessCodeComputable : Computable closedWitnessCode :=
  (Primrec.option_getD.to_comp.comp
    (Computable.option_map closedWitnessItemComputable (Computable.snd.comp Computable.snd)) (Computable.const Nat.Partrec.Code.zero))

theorem openWitnessItemComputable : Computable openWitnessItem := by
  have H : Computable (fun p:Nat×Nat=>witnessRoster p.1 (compileUniformOrdinary p.1 p.2).stage (compileUniformOrdinary p.1 p.2).stage openRoot) :=
    witnessRosterComputable.comp (Computable.fst.pair (actualOpenStageSelectedComputable.pair
      (actualOpenStageSelectedComputable.pair (Computable.const openRoot))))
  have hp : Computable₂ (fun (p:Nat×Nat) (a:WitnessItem)=>decide (a.1=openTargetTerm p)) :=
    Primrec.beq.to_comp.comp (Computable.fst.comp Computable.snd) (openTargetTermComputable.comp Computable.fst)
  exact findComputable H hp

theorem openWitnessCodeComputable : Computable openWitnessCode :=
  (Primrec.option_getD.to_comp.comp
    (Computable.option_map openWitnessItemComputable (Computable.snd.comp Computable.snd)) (Computable.const Nat.Partrec.Code.zero))

#print axioms closedWitnessCodeExact
#print axioms openWitnessCodeExact
#print axioms closedWitnessCodeComputable
#print axioms openWitnessCodeComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis
