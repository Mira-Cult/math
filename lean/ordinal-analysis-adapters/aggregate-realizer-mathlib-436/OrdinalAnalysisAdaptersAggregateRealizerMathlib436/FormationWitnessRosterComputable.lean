import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.FormationWitnessRoster

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrderFormation OrdinalAnalysis FiniteBranchingFold
open scoped NativeQuery.NativeSyntaxPrimcodable

theorem groupPresencePrim : Primrec groupPresence := by
  unfold groupPresence
  have H : Primrec (fun p:List WitnessGroup×WitnessGroup=>!(decide (p.2.2.length=0))) :=
    Primrec.not.comp ((Primrec.eq.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 0)).decide)
  have J : Primrec (fun p:List WitnessGroup×WitnessGroup=>!p.2.2.isEmpty) := H.of_eq fun p=>by
    rcases p with ⟨_,r,l⟩; cases l <;> rfl
  exact Primrec.list_map Primrec.id J.to₂

theorem groupAtPrim : Primrec₂ groupAt :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.const (Shape.var 0,[]))

abbrev ItemInput := Signature×List Bool×Nat×Shape×List WitnessItem

theorem itemForComputable : Computable (fun p:ItemInput=>itemFor p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let T := ItemInput
  have s : Primrec (fun p:T=>p.1.result) := signatureResultPrim.comp Primrec.fst
  have av : Primrec (fun p:T=>p.2.1) := Primrec.fst.comp Primrec.snd
  have i : Primrec (fun p:T=>p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have r : Primrec (fun p:T=>p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have cs : Primrec (fun p:T=>p.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have terms := Primrec.list_map cs (Primrec.fst.comp Primrec.snd).to₂
  have codes := Primrec.list_map cs (Primrec.snd.comp Primrec.snd).to₂
  exact (sourceAssemblePrim.to_comp.comp (r.pair terms).to_comp).pair
    (transportFoldComputable.comp (s.to_comp.pair (av.to_comp.pair (i.to_comp.pair
      (rawWitnessRuleComputable.comp (r.pair codes).to_comp)))))

abbrev ExpandInput := Signature×List WitnessGroup
abbrev ExpandLocal := ExpandInput×Nat
def groupItemQuery (p : ExpandLocal×List WitnessItem) : ItemInput :=
  (p.1.1.1,groupPresence p.1.1.2,p.1.2,(groupAt p.1.1.2 p.1.2).1,p.2)

theorem groupItemQueryPrim : Primrec groupItemQuery := by
  let T := ExpandLocal×List WitnessItem
  have s : Primrec (fun p:T=>p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have xs : Primrec (fun p:T=>p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have i : Primrec (fun p:T=>p.1.2) := Primrec.snd.comp Primrec.fst
  exact s.pair ((groupPresencePrim.comp xs).pair (i.pair
    ((Primrec.fst.comp (groupAtPrim.comp xs i)).pair Primrec.snd)))

theorem expandGroupLocalComputable :
    Computable (fun p:ExpandLocal=>(groupAt p.1.2 p.2).2.map
      (itemFor p.1.1 (groupPresence p.1.2) p.2 (groupAt p.1.2 p.2).1)) := by
  let T := ExpandLocal
  have hf : Computable (fun p:T=>(groupAt p.1.2 p.2).2) :=
    Primrec.snd.to_comp.comp ((groupAtPrim.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp)
  have hg := itemForComputable.comp groupItemQueryPrim.to_comp
  exact mapComputable _ _ hf (hg.of_eq fun _=>rfl).to₂

theorem expandWitnessGroupsComputable : Computable₂ expandWitnessGroups := by
  unfold expandWitnessGroups
  exact (flatMapComputable (fun p:ExpandInput=>List.range p.2.length)
    (fun p i=>(groupAt p.2 i).2.map (itemFor p.1 (groupPresence p.2) i (groupAt p.2 i).1))
    (Primrec.list_range.to_comp.comp (Primrec.list_length.to_comp.comp Computable.snd))
    expandGroupLocalComputable.to₂).to₂

def witnessGroupsQuery (p : Input×List (List WitnessItem)) : GroupInput WitnessItem :=
  (p.1.2.2,roster p.1.1 p.1.2.1 p.1.2.2,p.2)

theorem witnessGroupsQueryComputable : Computable witnessGroupsQuery :=
  (Computable.snd.comp (Computable.snd.comp Computable.fst)).pair
    ((rosterComputable.comp Computable.fst).pair Computable.snd)

theorem witnessRosterStepComputable : Computable₂ witnessRosterStep := by
  have H := (choiceGroupsComputable (C:=WitnessItem)).comp witnessGroupsQueryComputable
  exact expandWitnessGroupsComputable.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)) H

theorem witnessRosterComputable :
    Computable (fun p:Nat×Nat×Nat×Signature=>witnessRoster p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have H : Computable (fun p:Input×Nat=>FiniteBranchingFold.evaluate dependencies
      (fun _:Input=>([]:List WitnessItem)) witnessRosterStep p.2 p.1) :=
    evaluateComputable dependencies (fun _=>([]:List WitnessItem)) witnessRosterStep
      dependenciesComputable (Computable.const []) witnessRosterStepComputable
  have J := H.comp termRosterQueryPrim.to_comp
  exact J.of_eq fun _=>rfl

#print axioms witnessRosterComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis
