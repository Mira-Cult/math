import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.FormationDominateCode
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.WitnessRosterGroups

/-! The actual ordered derivation enumeration projected to source terms
and their original domination witness codes. The independently
generated stage does not depend on this roster. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrdinalAnalysis OrderFormation
open scoped NativeQuery.NativeSyntaxPrimcodable

abbrev WitnessItem := Term×RCode
abbrev WitnessGroup := Shape×List (List WitnessItem)
def derivItems (g b n : Nat) (s : Signature) : List WitnessItem :=
  (Aggregate.derivationChoices (formation g) b n s).map fun d=>(treeTerm d.tree,dominateCode d)

def groupPresence (xs : List WitnessGroup) : List Bool :=
  xs.map fun p=>!p.2.isEmpty

def itemFor (s : Signature) (avail : List Bool) (i : Nat) (r : Shape) (cs : List WitnessItem) : WitnessItem :=
  (sourceAssemble (r,cs.map Prod.fst),transportFold (s.result,avail,i,rawWitnessRule (r,cs.map Prod.snd)))

def groupAt (xs : List WitnessGroup) (i : Nat) : WitnessGroup := (xs[i]?).getD (.var 0,[])

def expandWitnessGroups (s : Signature) (xs : List WitnessGroup) : List WitnessItem :=
  (List.range xs.length).flatMap fun i=>
    let q:=groupAt xs i
    q.2.map (itemFor s (groupPresence xs) i q.1)

def witnessRosterStep (p : Input) (xs : List (List WitnessItem)) : List WitnessItem :=
  expandWitnessGroups p.2.2 (choiceGroups p.2.2 (roster p.1 p.2.1 p.2.2) xs)

def witnessRoster (g b n : Nat) (s : Signature) : List WitnessItem :=
  FiniteBranchingFold.evaluate dependencies (fun _=>[]) witnessRosterStep n (g,b,s)

theorem itemRuleProjection (g b n : Nat) (s : Signature) (r : Rule g s) :
    (Aggregate.finiteChoices (fun i:Fin (premises s r.val).length=>
      Aggregate.derivationChoices (formation g) b n ((premises s r.val).get i))).map
      (fun a=>List.ofFn fun i=>(treeTerm (a i).tree,dominateCode (a i)))
    = Aggregate.listChoices ((premises s r.val).map (derivItems g b n)) := by
  unfold derivItems
  have H := Aggregate.finiteChoicesMap (fun i:Fin (premises s r.val).length=>
      Aggregate.derivationChoices (formation g) b n ((premises s r.val).get i))
    (fun _ d=>(treeTerm d.tree,dominateCode d))
  rw [H]
  congr 1
  rw [List.ofFn_eq_map]
  conv_rhs => rw [←List.map_get_finRange (premises s r.val),List.map_map]
  rfl

theorem finiteChoicesEntries {n : Nat} {C : Fin n→Type} (xs : (i:Fin n)→List (C i))
    (d : (i:Fin n)→C i) (h : d∈Aggregate.finiteChoices xs) : ∀ i,d i∈xs i := by
  induction n with
  | zero=>exact fun i=>i.elim0
  | succ n ih=>
    rw [Aggregate.finiteChoices,List.mem_flatMap] at h
    obtain ⟨a,ha,h⟩:=h
    obtain ⟨d',hd,e⟩:=List.mem_map.mp h
    subst d
    exact Fin.cases ha (ih _ _ hd)

theorem ruleChoicePresent {g : Nat} (b n : Nat) (s : Signature) (r : Rule g s) :
    (!(Aggregate.listChoices ((premises s r.val).map (derivItems g b n))).isEmpty) =
      ((actualWitnessAlgebra g).candidate ((actualWitnessAlgebra g).synth b n) r).isSome := by
  rw [←itemRuleProjection]
  apply Bool.eq_iff_iff.mpr
  have B (b : Bool) : (!b)=true ↔ b=false := by cases b <;> decide
  rw [B,List.isEmpty_eq_false_iff_exists_mem]
  unfold Aggregate.Algebra.candidate
  rw [Option.isSome_map,Aggregate.collect_present]
  constructor
  · rintro ⟨cs,hcs⟩ j
    obtain ⟨d,hd,_⟩:=List.mem_map.mp hcs
    exact (actualWitnessAlgebra g).isPresent_ofDerivation b (d j)
  · intro h
    classical
    let d := fun i=>Classical.choice (((actualWitnessAlgebra g).present_iff b n _).mp (h i))
    have hd := Aggregate.finiteChoicesMem _ d (fun i=>Aggregate.derivationChoicesMem _ _ _ _ _)
    exact ⟨List.ofFn fun i=>(treeTerm (d i).tree,dominateCode (d i)),List.mem_map.mpr ⟨d,hd,rfl⟩⟩

def actualGroups (g b n : Nat) (s : Signature) : List WitnessGroup :=
  ((formation g).alternatives b s).map (fun r=>(r.val,Aggregate.listChoices ((premises s r.val).map (derivItems g b n))))

theorem actualGroupsPresence (g b n : Nat) (s : Signature) :
    groupPresence (actualGroups g b n s) =
      (((formation g).alternatives b s).map (fun r=>((actualWitnessAlgebra g).candidate ((actualWitnessAlgebra g).synth b n) r).isSome)) := by
  unfold groupPresence actualGroups
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  exact ruleChoicePresent b n s r

theorem rangeFin (n : Nat) : List.range n=(List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂; simp [List.finRange]

theorem expandActualGroups (g b n : Nat) (s : Signature) :
    expandWitnessGroups s (actualGroups g b n s)=derivItems g b (n+1) s := by
  unfold expandWitnessGroups
  let rs := (formation g).alternatives b s
  have e : (actualGroups g b n s).length=rs.length := by simp [actualGroups,rs]
  rw [e,rangeFin,List.flatMap_map]
  unfold derivItems
  rw [Aggregate.derivationChoices,List.map_flatMap]
  congr 1
  funext i
  have E : groupAt (actualGroups g b n s) i.val =
      ((rs.get i).val,Aggregate.listChoices ((premises s (rs.get i).val).map (derivItems g b n))) := by
    unfold groupAt actualGroups
    rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt]
    rfl
  rw [E,←itemRuleProjection]
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro ds hd
  have hp := actualGroupsPresence g b n s
  unfold itemFor
  simp only [List.map_ofFn]
  apply Prod.ext
  · exact sourceAssembleExact s _ _
  · have hb : i.val < (groupPresence (actualGroups g b n s)).length := by rw [hp,List.length_map]; exact i.isLt
    rw [transportFoldExact _ _ _ _ hb,hp]
    exact (dominateCodeStep i ds).symm

theorem witnessRosterExact (g b n : Nat) (s : Signature) :
    witnessRoster g b n s=derivItems g b n s := by
  induction n generalizing s with
  | zero=>rfl
  | succ n ih=>
    unfold witnessRoster
    rw [FiniteBranchingFold.evaluate]
    change witnessRosterStep (g,b,s) ((dependencies (g,b,s)).map (fun q=>witnessRoster q.1 q.2.1 n q.2.2)) = _
    unfold witnessRosterStep dependencies roster
    have E : ((alternatives g b s).map Subtype.val |>.flatMap fun r=>(premises s r).map fun q=>(g,b,q)).map
      (fun q=>witnessRoster q.1 q.2.1 n q.2.2) =
      (alternatives g b s).flatMap (fun r=>(premises s r.val).map (derivItems g b n)) := by
      simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
      congr 1
      funext r
      apply List.map_congr_left
      intro q _
      exact ih q
    rw [E,choiceGroupsExact]
    exact expandActualGroups g b n s

#print axioms witnessRosterExact
end NativeLongAsk.OrderSemantic.ErasedSynthesis
