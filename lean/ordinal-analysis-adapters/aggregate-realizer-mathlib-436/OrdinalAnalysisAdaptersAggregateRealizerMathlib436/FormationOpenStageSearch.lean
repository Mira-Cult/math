import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.FormationClockSourceCode
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.UniformOrdinaryClockCompiler
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateStageTotality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrdinalAnalysis OrderPotential OrderFormation OpenAggregate
open Aperture.Code Aperture.ComputabilityBridge
open scoped NativeQuery.NativeSyntaxPrimcodable

theorem ordinaryWrapComputable : Computable ordinaryWrap := by
  have H := lamC (Computable.const binaryI) (lamC (Computable.const sumI)
    (lamC (Computable.const unaryI) (lamC (Computable.const binaryI) (lamC (Computable.const binaryI)
      (lamC (Computable.const I) (lamC (Computable.const I) Computable.id))))))
  exact appC (appC (appC (appC (appC (appC (appC H (Computable.const (Term.var 2)))
    (Computable.const sumPotential)) (Computable.const (Term.var 4))) (Computable.const (Term.var 3)))
    (Computable.const (Term.var 2))) (Computable.const (Term.var 1))) (Computable.const (Term.var 0))

def closedStageTerm (p : Nat×Nat) : Term :=
  ordinaryWrap ((erasedStage p.1 (chosenClockStage p.1 p.2) (chosenClockStage p.1 p.2) root).getD (.var 0))

theorem closedStageTermExact (p : Nat×Nat) :
    closedStageTerm p=(compileUniformClockDefault p.1 p.2).term := by
  obtain ⟨r,hr,hterm⟩:=selectedClosedStage (g:=p.1) (d:=p.2)
  unfold closedStageTerm
  have hs : (compileUniformClockDefault p.1 p.2).stage=chosenClockStage p.1 p.2 := rfl
  rw [←hs,erasedStageExact,hr]
  exact hterm.symm

theorem closedStageTermComputable : Computable closedStageTerm := by
  have H : Computable (fun p:Nat×Nat=>erasedStage p.1 (chosenClockStage p.1 p.2) (chosenClockStage p.1 p.2) root) :=
    (erasedStageComputable dependenciesComputable combineComputable).comp
      ((Computable.fst.pair (chosenClockStageComputable.pair (Computable.const root))).pair chosenClockStageComputable)
  exact ordinaryWrapComputable.comp (Primrec.option_getD.to_comp.comp H (Computable.const (Term.var 0)))

theorem skipSuffixComputable (n : Nat) : Computable (skipSuffix n) :=
  (Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const n)) Primrec.id Primrec.succ).to_comp

theorem renamedClosedTermComputable : Computable renamedClosedTerm :=
  (renPlainComputable (P:=_root_.Unit) (r:=fun _ i=>skipSuffix primitiveContext.length i)
    ((skipSuffixComputable primitiveContext.length).comp Computable.snd)).comp
      ((Computable.const ()).pair Computable.id)

def openHitGuard (p : Nat×Term) (b : Nat) : Bool :=
  (termRoster p.1 b b openRoot).any (fun a=>decide (a=p.2))

theorem openHitGuardExact (g b : Nat) (t : Term) :
    openHitGuard (g,t) b=(boundedOpenTermHit g b t).isSome := by
  unfold openHitGuard boundedOpenTermHit
  rw [termRosterExact,derivTerms,List.any_map,List.isSome_find?]
  rfl

theorem openHitGuardComputable : Computable₂ openHitGuard := by
  let T := (Nat×Term)×Nat
  have H : Computable (fun p:T=>termRoster p.1.1 p.2 p.2 openRoot) :=
    termRosterComputable.comp ((Computable.fst.comp Computable.fst).pair
      (Computable.snd.pair (Computable.snd.pair (Computable.const openRoot))))
  have hf : Computable (fun p:T×Bool×Term=>decide (p.2.2=p.1.1.2)) :=
    (Primrec.eq.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).decide.to_comp
  have J := Computable.listFoldl (fun p:T=>termRoster p.1.1 p.2 p.2 openRoot) (fun _=>false)
    (fun p b a=>b || decide (a=p.1.2)) H (Computable.const false)
    (Primrec.or.to_comp.comp (Computable.fst.comp Computable.snd) hf)
  exact J.of_eq fun p=>by
    unfold openHitGuard
    have E : ∀ (xs : List Term) (c : Bool),
        xs.foldl (fun b a=>b || decide (a=p.1.2)) c =
          (c || xs.any (fun a=>decide (a=p.1.2))) := by
      intro xs; induction xs with
      | nil=>intro c; simp
      | cons a as ih=>intro c; rw [List.foldl_cons,ih,List.any_cons,Bool.or_assoc]
    simpa using E (termRoster p.1.1 p.2 p.2 openRoot) false

theorem openStageComputable {B : Type} [Primcodable B] (g : B→Nat) (t : B→Term)
    (hg : Computable g) (ht : Computable t) (h : ∀ a,TreeRep (g a) openRoot (t a)) :
    Computable (fun a=>selectOpenTermStage (g a) (t a) (h a)) := by
  have H : Computable₂ (fun a b=>openHitGuard (g a,t a) b) :=
    openHitGuardComputable.comp (Computable.pair (hg.comp Computable.fst) (ht.comp Computable.fst)) Computable.snd
  have ex : ∀ a,∃ b,openHitGuard (g a,t a) b=true := by
    intro a; obtain ⟨b,hb⟩:=openTermHitComplete (h a); exact ⟨b,(openHitGuardExact _ _ _).trans hb⟩
  have J := leastSearchComputable H ex
  exact J.of_eq fun a=>by
    unfold selectOpenTermStage
    have E : openHitGuard (g a,t a) = fun b=>(boundedOpenTermHit (g a) b (t a)).isSome :=
      funext fun b=>openHitGuardExact _ _ _
    congr 1

theorem actualOpenStageSelectedComputable :
    Computable (fun p:Nat×Nat=>(compileUniformOrdinary p.1 p.2).stage) := by
  let t := fun p:Nat×Nat=>renamedClosedTerm (compileUniformClockDefault p.1 p.2).term
  have ht : Computable t :=
    (renamedClosedTermComputable.comp closedStageTermComputable).of_eq fun p=>by rw [closedStageTermExact]
  exact openStageComputable Prod.fst t Computable.fst ht (fun p=>selectedOpenTree p.1 p.2)

#print axioms closedStageTermComputable
#print axioms actualOpenStageSelectedComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis
