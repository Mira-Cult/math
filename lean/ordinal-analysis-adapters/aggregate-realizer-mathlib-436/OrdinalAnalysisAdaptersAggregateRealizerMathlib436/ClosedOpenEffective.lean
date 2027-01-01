import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.ClockExecutableCompiler
import ClosedOpenNumeric

/-! Effective domination of an actual selected closed stage by an
actual open stage, using the existing witnessed finite formation
compiler. Appending the inert zero input preserves the source
addresses; it does not reuse the closed stage index as the open
stage index. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis OrderPotential OrderFormation OrderGradedTyping
open NativeLongAsk.TypeDenotation Denumerable Encodable
open Aperture.Bridge Aperture.Code
open Aperture.Batch (encode decode decoded)
open TraversalPositionHost TraversalPosition TraversalPathHost TraversalPath

theorem sourceRenamedEffective {g b : Nat} {p : SemanticPotential g root}
    (h : (semanticAlgebra g).synth b b root=some p) :
    ∃ tree : Aggregate.Tree (formation g) openRoot,∃ v,
      Eval ((semanticAlgebra g).evaluateTree tree).term (primitiveEnv++[.zero]) v ∧
      RenVal (potentialValue p) v := by
  obtain ⟨ht,he,hm⟩:=ordinarySemanticStageMeaning h
  let r := skipSuffix primitiveContext.length
  have hg := (ordinaryStageG ht).ren (Γ':=primitiveContext++[I]) r (by intro i a hi;rw [appendLookup];exact hi)
  have hp := pureRen (ordinaryWrapPure p.pure) r
  obtain ⟨tree,htree⟩ := pureGradedTree hg hp (rootKindsOK g) (openContextTypes g)
  have hr : EnvMatch r primitiveEnv (primitiveEnv++[.zero]) := appendEnvMatch primitiveEnv .zero
  obtain ⟨v,hv,hrel⟩ := Run.forward he (.eval (TermMatch.ren _ r) hr)
  refine ⟨tree,v,?_,hrel⟩
  change Eval (treeTerm tree) _ _
  rw [htree]
  exact hv

theorem witnessRelatedAppend {C D : List WitnessSpecies} {v p w q : List Value} {r s : List Nat}
    (h : WitnessRelatedContext C v p r) (h' : WitnessRelatedContext D w q s) :
    WitnessRelatedContext (C++D) (v++w) (p++q) (r++s) := by
  induction h with
  | nil=>exact h'
  | cons hr _ ih=>exact .cons hr ih

theorem closedStageEffectiveOpen {g b : Nat} {p : SemanticPotential g root}
    (h : (semanticAlgebra g).synth b b root=some p) :
    ∃ n t v w f,openStageTerm g n=some t ∧
      Eval t parameterEnv w ∧ ParamRel v w ∧
      EffectiveAddressEmbedding (potentialValue p) v f := by
  obtain ⟨tree,v,hv,hr⟩:=sourceRenamedEffective h
  obtain ⟨n,q,c,hq,hmajor⟩:=effectiveFormationMajorized tree
  let ctx := witnessedRootSpecies++[witnessedI]
  let z := witnessedRootNumbers++[Encodable.encode Nat.Partrec.Code.id]
  have hc : WitnessContextDenote witnessedRootTypes openRoot.context ctx :=
    zipAppend witnessedRootContextDenote (.cons witnessedRootI .nil)
  have hw : WitnessRelatedContext ctx (primitiveEnv++[.zero]) (rootPotentialEnv++[.zero]) z :=
    witnessRelatedAppend witnessedRootRelated (.cons (witnessedIrefl ⟨_,.zero⟩) .nil)
  obtain ⟨a,v',k,ha,hv',hk,hrel⟩:=hmajor witnessedRootTypes ctx (primitiveEnv++[.zero])
    (rootPotentialEnv++[.zero]) (.plus::primitiveEnv) witnessedRootDictionaries z witnessedI
    rfl hc witnessedRootI hw (witnessedRootRealized primitiveEnv)
  have ea:=Run.unique ha hv
  rw [ea] at hrel
  have hb : Eval q.term baselineEnv v' := hv'
  obtain ⟨w,hw',r⟩:=Run.paramForward hb (.eval rootEnvRel)
  have f : EffectiveAddressEmbedding v v' (ofNat RCode k):=hrel.2.2
  refine ⟨n,q.term,v',w,.comp (ofNat RCode k) .id,?_,hw',r,?_⟩
  · unfold openStageTerm;rw [hq];rfl
  · have id : EffectiveAddressEmbedding (potentialValue p) v .id := by
      constructor
      · intro a ha;exact ⟨a,ha.forward hr,by simp⟩
      · intro a b x y ha hb hx hy ex ey
        simp at ex ey
        rw [Address.codeInjective ex,Address.codeInjective ey]
      · intro a b x y ha hb hx hy ex ey e
        simp at ex ey
        exact (Address.codeInjective ex).symm.trans (e.trans (Address.codeInjective ey))
    exact id.comp f

#print axioms closedStageEffectiveOpen
end NativeLongAsk.OrderSemantic.OpenAggregate
