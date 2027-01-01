import OpenAggregateCalibration
import OrdinalAnalysis.AggregateEnumeration
import ArithmeticCoding.CertifiedSearch
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis OrderPotential OrderFormation OrderGradedTyping Aperture.Code

def openRenamedTerm {g : Nat} (p : SemanticPotential g root) : Term :=
  (ordinaryWrap p.term).ren (skipSuffix primitiveContext.length)

theorem openRenamedTree {g b : Nat} {p : SemanticPotential g root}
    (h : (semanticAlgebra g).synth b b root=some p) :
    ∃ tree : Aggregate.Tree (formation g) openRoot, treeTerm tree=openRenamedTerm p := by
  obtain ⟨ht,_,_⟩:=ordinarySemanticStageMeaning h
  let r := skipSuffix primitiveContext.length
  have hg := (ordinaryStageG ht).ren (Γ':=primitiveContext++[I]) r (by intro i a hi;rw [appendLookup];exact hi)
  have hp := pureRen (ordinaryWrapPure p.pure) r
  obtain ⟨tree,htree⟩ := pureGradedTree hg hp (rootKindsOK g) (openContextTypes g)
  exact ⟨tree,htree⟩

def openTermMatch (g b : Nat) (t : Term)
    (d : Aggregate.Derivation (formation g) b b openRoot) : Bool :=
  decide (treeTerm d.tree=t)

def openTermHit (g b : Nat) (t : Term) : Option (Aggregate.Derivation (formation g) b b openRoot) :=
  (Aggregate.derivationChoices (formation g) b b openRoot).find? (openTermMatch g b t)

theorem openTermHitComplete {g : Nat} {t : Term}
    (h : ∃ tree : Aggregate.Tree (formation g) openRoot, treeTerm tree=t) :
    ∃ b,(openTermHit g b t).isSome=true := by
  obtain ⟨tree,ht⟩ := h
  obtain ⟨b,d,hd⟩ := treeBound tree
  refine ⟨b,?_⟩
  change ((Aggregate.derivationChoices (formation g) b b openRoot).find? (openTermMatch g b t)).isSome
  exact List.find?_isSome.mpr ⟨d,Aggregate.derivationChoicesMem _ _ _ _ _,by simp [openTermMatch,hd,ht]⟩

def selectOpenTermStage {g : Nat} (t : Term)
    (h : ∃ tree : Aggregate.Tree (formation g) openRoot, treeTerm tree=t) : Nat :=
  leastSearch (fun b=>(openTermHit g b t).isSome) (openTermHitComplete h)

theorem selectOpenTermStageSome {g : Nat} (t : Term)
    (h : ∃ tree : Aggregate.Tree (formation g) openRoot, treeTerm tree=t) :
    (openTermHit g (selectOpenTermStage t h) t).isSome=true :=
  (leastSearchCorrect _ (openTermHitComplete h)).1

def selectOpenTermDerivation {g : Nat} (t : Term)
    (h : ∃ tree : Aggregate.Tree (formation g) openRoot, treeTerm tree=t) :
    Aggregate.Derivation (formation g) (selectOpenTermStage t h) (selectOpenTermStage t h) openRoot :=
  (openTermHit g (selectOpenTermStage t h) t).get (selectOpenTermStageSome t h)

theorem selectOpenTermExact {g : Nat} (t : Term)
    (h : ∃ tree : Aggregate.Tree (formation g) openRoot, treeTerm tree=t) :
    treeTerm (selectOpenTermDerivation t h).tree=t := by
  let b:=selectOpenTermStage t h
  have e : openTermHit g b t=some (selectOpenTermDerivation t h) := by
    unfold selectOpenTermDerivation
    exact (Option.some_get _).symm
  have he := List.find?_some e
  exact of_decide_eq_true he

def closedToOpenStage {g b : Nat} (p : SemanticPotential g root)
    (h : (semanticAlgebra g).synth b b root=some p) : Nat :=
  selectOpenTermStage (openRenamedTerm p) (openRenamedTree h)

theorem closedToOpenStageEmbedding {g b : Nat} {p : SemanticPotential g root}
    (h : (semanticAlgebra g).synth b b root=some p) :
    Nonempty (RelationalEmbedding (potentialOrder p) ((stageFunctor.{0} g (closedToOpenStage p h)).obj (RelationalOrder.finite 0))) := by
  let c:=closedToOpenStage p h
  let d : Aggregate.Derivation (formation g) c c openRoot :=selectOpenTermDerivation (openRenamedTerm p) (openRenamedTree h)
  let tree:=d.tree
  obtain ⟨_,he,hm⟩:=ordinarySemanticStageMeaning h
  have hr : EnvMatch (skipSuffix primitiveContext.length) primitiveEnv (primitiveEnv++[.zero]) := appendEnvMatch primitiveEnv .zero
  obtain ⟨v,hv,hrel⟩ := Run.forward he (.eval (TermMatch.ren _ _) hr)
  have ht : treeTerm tree=openRenamedTerm p := selectOpenTermExact _ _
  have hv' : Eval ((semanticAlgebra g).evaluateTree tree).term (primitiveEnv++[.zero]) v := by
    change Eval (treeTerm tree) _ _
    rw [ht]
    exact hv
  have hp : Meaning v (potentialOrder p) := hm.forward hrel
  have hd := (semanticAlgebra g).dominate c d
  cases hq : (semanticAlgebra g).synth c c openRoot with
  | none => rw [hq] at hd; exact PEmpty.elim hd
  | some q =>
    rw [hq] at hd
    have eqeval := (semanticAlgebra g).evaluate_tree c d
    have hmajor : Majorizes openRoot ((semanticAlgebra g).evaluateTree tree).term q.term := eqeval ▸ hd.down
    let ctx:=rootSpecies++[Isem]
    have hc : ContextDenote rootTypes openRoot.context ctx := zipAppend rootContextDenote (.cons rootI .nil)
    have hrc : RelatedContext ctx (primitiveEnv++[.zero]) (rootPotentialEnv++[.zero]) :=
      relatedAppend rootRelated (.cons (Irefl ⟨_,.zero⟩) .nil)
    obtain ⟨a,w,ha,hw,hr'⟩:=hmajor rootTypes ctx (primitiveEnv++[.zero]) (rootPotentialEnv++[.zero]) (.plus::primitiveEnv) Isem
      rfl hc rootI hrc (rootRealized primitiveEnv)
    obtain ⟨a',w',A,ha',hm',hw',hs,he⟩:=openPotentialShapeExact q
    have ea:=Run.unique ha hv'
    have ew:=Run.unique hw ha'
    rw [ea,ew] at hr'
    obtain ⟨e⟩:=groundRelExact hr' hp hm'
    have eq : (stageFunctor.{0} g c).obj (RelationalOrder.finite 0)=A := by
      unfold stageFunctor stageShape
      rw [hq]
      exact ((openPotentialShape q).objExact _).trans he
    exact ⟨eq.symm ▸ e⟩

#print axioms selectOpenTermStage
#print axioms closedToOpenStageEmbedding
end NativeLongAsk.OrderSemantic.OpenAggregate
