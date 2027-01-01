import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.UniformOrdinaryClockCompiler

/-! The same executable ordinary compiler also accepts an externally
supplied original Stock derivation of the nominated history-ordering
sentence. No search for the source proof is performed on this route. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis OrderPotential OrderFormation Denumerable Encodable
open Aperture.Bridge Aperture.Code Aperture.KB
open TraversalPositionHost TraversalPosition TraversalPathHost TraversalPath
open Z3Source Z3Source.Diagram Aperture.Formula
open ModelTraversal

theorem closedOutputSelected {g : Nat} {out : ClockCompiledOutput}
    (h : ordinarySemanticStage g out.stage=some out.term) :
    ∃ p : SemanticPotential g root,(semanticAlgebra g).synth out.stage out.stage root=some p ∧
      out.term=ordinaryWrap p.term := by
  unfold ordinarySemanticStage semanticStageTerm at h
  cases e : (semanticAlgebra g).synth out.stage out.stage root with
  | none=>simp [e] at h
  | some p=>exact ⟨p,rfl,by simpa [e] using h.symm⟩

theorem closedOutputOpenTree {g : Nat} {out : ClockCompiledOutput}
    (h : ordinarySemanticStage g out.stage=some out.term) :
    TreeRep g openRoot (renamedClosedTerm out.term) := by
  obtain ⟨p,hp,he⟩:=closedOutputSelected h
  rw [he]
  exact renamedClosedTree hp

theorem compileClockToOrdinaryCorrect (g d : Nat) (out : ClockCompiledOutput)
    (hs : ordinarySemanticStage g out.stage=some out.term)
    (h : TreeRep g openRoot (renamedClosedTerm out.term))
    (stageActual : out.traversalCode=code (OrderTraversal.traversal out.term))
    (hF : ∃ hf : Nat→Nat,
      (∀ i,out.machine.eval i=Part.some (hf i))∧Function.Injective hf∧
      (∀ i,unary (validPosition out.traversalCode) (hf i)=1)∧
      (∀ i j,test (paddedPositionBefore out.traversalCode) (hf i) (hf j)=
        if earlier (Aperture.Graded.cap g d true) i j then 1 else 0)) :
    let res:=compileClockToOrdinary g out h
    ∃ f : Nat→Nat,
      (∀ i,res.machine.eval i=Part.some (f i)) ∧ Function.Injective f ∧
      (∀ i,numericLegal g res.stage (f i)) ∧
      (∀ i,∃ a r,atoms a=[]∧f i=zeroNode res.stage a r) ∧
      (∀ i j,numericLess (f i) (f j)↔earlier (Aperture.Graded.cap g d true) i j=true) ∧
      (∀ i j,test bhComparePR (f i) (f j)=if earlier (Aperture.Graded.cap g d true) i j then 1 else 0) ∧
      (∃ q : Pf,infer (Ctx.empty (g+2)) q=some ⟨[],[WO (formula (paddedActual g res.stage))]⟩) := by
  let op:=compileOpenTerm g out.term h
  obtain ⟨p,hp,he⟩:=closedOutputSelected hs
  have oe : op=compileOpenTerm g (ordinaryWrap p.term) (renamedClosedTree hp) :=
    compileOpenTermCongr he _ _
  have hvw : ∃ v w,openStageTerm g op.stage=some op.term ∧ Eval op.term parameterEnv w ∧
      ParamRel v w ∧ EffectiveAddressEmbedding (potentialValue p) v op.machine := by
    rw [oe]
    exact compileOpenTermCorrect hp _
  exact composeClockWithOpenCorrect g d out op hp he stageActual hF hvw

def compileAcceptedOrdinary (g d : Nat) (i : Aperture.Tier.Source.Target.Input (g+2))
    (hexact : ∀ a b,test i.code a b=if earlier (Aperture.Graded.cap g d true) a b then 1 else 0) :
    OrdinaryClockOutput :=
  let out:=compileAcceptedClockEmbedding actualClockCompilerConstants g d i hexact
  compileClockToOrdinary g out (closedOutputOpenTree (compileAcceptedClockEmbeddingCorrect actualClockCompilerConstants g d i hexact).1)

theorem compileAcceptedOrdinaryCorrect (g d : Nat) (i : Aperture.Tier.Source.Target.Input (g+2))
    (hexact : ∀ a b,test i.code a b=if earlier (Aperture.Graded.cap g d true) a b then 1 else 0) :
    let res:=compileAcceptedOrdinary g d i hexact
    ∃ f : Nat→Nat,
      (∀ i,res.machine.eval i=Part.some (f i)) ∧ Function.Injective f ∧
      (∀ i,numericLegal g res.stage (f i)) ∧
      (∀ i,∃ a r,atoms a=[]∧f i=zeroNode res.stage a r) ∧
      (∀ i j,numericLess (f i) (f j)↔earlier (Aperture.Graded.cap g d true) i j=true) ∧
      (∀ i j,test bhComparePR (f i) (f j)=if earlier (Aperture.Graded.cap g d true) i j then 1 else 0) ∧
      (∃ q : Pf,infer (Ctx.empty (g+2)) q=some ⟨[],[WO (formula (paddedActual g res.stage))]⟩) := by
  let out:=compileAcceptedClockEmbedding actualClockCompilerConstants g d i hexact
  obtain ⟨stage,code,hf,evalF,injF,legalF,cmpF,_⟩:=compileAcceptedClockEmbeddingCorrect actualClockCompilerConstants g d i hexact
  exact compileClockToOrdinaryCorrect g d out stage _ code ⟨hf,evalF,injF,legalF,cmpF⟩

#print axioms compileAcceptedOrdinary
#print axioms compileAcceptedOrdinaryCorrect
end NativeLongAsk.OrderSemantic.OpenAggregate
