import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.OpenStageExecutableCompiler
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.ClockIntoOrdinaryCollapse

/-! Choice-free executable selector of the cutoff and machine code.
It takes grade and width as data and selects the actual open formation
by certified least search. The machine evaluates its witness at the
fixed input when run. Correctness is for the existing raw comparator,
not a new rank order. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis OrderPotential OrderFormation Denumerable Encodable
open Aperture.Bridge Aperture.Code Aperture.KB
open Aperture.Batch (encode decode decoded)
open TraversalPositionHost TraversalPosition TraversalPathHost TraversalPath
open Aperture.ComputabilityBridge.ExplicitCode
open Aperture.ComputabilityBridge (evalPair evalComp leftEval rightEval)
open Z3Source Z3Source.Diagram Aperture.Formula
open ModelTraversal

structure OrdinaryClockOutput where
  stage : Nat
  machine : RCode

def composeClockWithOpen (g : Nat) (out : ClockCompiledOutput) (op : OpenCompiledOutput) : OrdinaryClockOutput :=
  let mid := Nat.Partrec.Code.comp op.machine (.comp (unaryMachine receiptAddressPR) out.machine)
  let shifted := Nat.Partrec.Code.comp (unaryMachine oddShiftPR) mid
  ⟨op.stage,.comp (zeroNodeMachine g op.stage) shifted⟩

def compileClockToOrdinary (g : Nat) (out : ClockCompiledOutput)
    (h : TreeRep g openRoot (renamedClosedTerm out.term)) : OrdinaryClockOutput :=
  composeClockWithOpen g out (compileOpenTerm g out.term h)

theorem selectedOpenTree (g d : Nat) :
    TreeRep g openRoot (renamedClosedTerm (compileUniformClockDefault g d).term) := by
  obtain ⟨p,hp,he⟩:=selectedClosedStage (g:=g) (d:=d)
  rw [he]
  exact renamedClosedTree hp

/-- A definition, not Classical.choose applied to the existential
fixed-pair theorem. All data operations are executable finite code
construction or certified terminating search. -/
def compileUniformOrdinary (g d : Nat) : OrdinaryClockOutput :=
  compileClockToOrdinary g (compileUniformClockDefault g d) (selectedOpenTree g d)

theorem compileOpenTermCongr {g : Nat} {t u : Term} (e:t=u)
    (h : TreeRep g openRoot (renamedClosedTerm t))
    (h' : TreeRep g openRoot (renamedClosedTerm u)) :
    compileOpenTerm g t h=compileOpenTerm g u h' := by
  cases e
  rfl

theorem composeClockWithOpenCorrect (g d : Nat) (out : ClockCompiledOutput) (op : OpenCompiledOutput)
    {p : SemanticPotential g root}
    (hp : (semanticAlgebra g).synth out.stage out.stage root=some p)
    (he : out.term=ordinaryWrap p.term)
    (stageActual : out.traversalCode=code (OrderTraversal.traversal out.term))
    (hF : ∃ hf : Nat→Nat,
      (∀ i,out.machine.eval i=Part.some (hf i))∧Function.Injective hf∧
      (∀ i,unary (validPosition out.traversalCode) (hf i)=1)∧
      (∀ i j,test (paddedPositionBefore out.traversalCode) (hf i) (hf j)=
        if earlier (Aperture.Graded.cap g d true) i j then 1 else 0))
    (hOpen : ∃ v w,openStageTerm g op.stage=some op.term ∧ Eval op.term parameterEnv w ∧
      ParamRel v w ∧ EffectiveAddressEmbedding (potentialValue p) v op.machine) :
    let res:=composeClockWithOpen g out op
    ∃ f : Nat→Nat,
      (∀ i,res.machine.eval i=Part.some (f i)) ∧ Function.Injective f ∧
      (∀ i,numericLegal g res.stage (f i)) ∧
      (∀ i,∃ a r,atoms a=[]∧f i=zeroNode res.stage a r) ∧
      (∀ i j,numericLess (f i) (f j)↔earlier (Aperture.Graded.cap g d true) i j=true) ∧
      (∀ i j,test bhComparePR (f i) (f j)=if earlier (Aperture.Graded.cap g d true) i j then 1 else 0) ∧
      (∃ q : Pf,infer (Ctx.empty (g+2)) q=some ⟨[],[WO (formula (paddedActual g res.stage))]⟩) := by
  let b:=op.stage
  obtain ⟨v,w,ht,hv,hrel,hemb⟩:=hOpen
  obtain ⟨hf,evalF,injF,legalF,cmpF⟩:=hF
  have hmeaning:=ordinarySemanticStageMeaning hp
  have hreal:=traversalRealizes hmeaning.2.1
  have eqQ : out.traversalCode=code (NativeLongAsk.OrderTraversal.traversal (ordinaryWrap p.term)) :=
    stageActual.trans (congrArg (fun t=>code (NativeLongAsk.OrderTraversal.traversal t)) he)
  have ha (i : Nat) : ∃ a : Address,Admits (potentialValue p) a ∧ a.code=receiptAddr (hf i) := by
    have h:=legalF i
    rw [validPositionEval,eqQ] at h
    have e:=((leastAcceptExact _ _ _).mp h).1
    exact receiptSound hmeaning.2.2 hreal e
  let a (i : Nat) := Classical.choose (ha i)
  have aok (i : Nat) := Classical.choose_spec (ha i)
  have act (i : Nat) : (unaryMachine receiptAddressPR).eval (hf i)=Part.some (a i).code := by
    rw [unaryMachineEval,receiptAddressPRExact,(aok i).2]
  let mid := Nat.Partrec.Code.comp op.machine (.comp (unaryMachine receiptAddressPR) out.machine)
  have hb (i : Nat) : ∃ c : Address,Admits v c ∧ c.code∈op.machine.eval (a i).code := hemb.total _ (aok i).1
  let c (i : Nat) := Classical.choose (hb i)
  have cok (i : Nat) := Classical.choose_spec (hb i)
  have midEval (i : Nat) : mid.eval i=Part.some (c i).code := by
    apply evalComp (evalComp (evalF i) (act i))
    exact Part.eq_some_iff.mpr (cok i).2
  let shifted := Nat.Partrec.Code.comp (unaryMachine oddShiftPR) mid
  have shiftedEval (i : Nat) : shifted.eval i=Part.some (oddShift (c i)).code := by
    apply evalComp (midEval i)
    rw [unaryMachineEval,oddShiftPRExact]
  have hr (i : Nat) : ∃ r,
      unary (flatLabelPR g b) (labelCode 0 (stageAddress b (oddShift (c i))) r)=1 ∧
      (zeroNodeMachine g b).eval (oddShift (c i)).code=Part.some (zeroNode b (oddShift (c i)) r) :=
    zeroNodeMachineTotal (.intro ht hv (oddShiftAdmits (cok i).1 hrel)) (oddShiftAtoms _)
  let r (i : Nat) := Classical.choose (hr i)
  have rok (i : Nat) := Classical.choose_spec (hr i)
  let f (i : Nat) := zeroNode b (oddShift (c i)) (r i)
  let machine := Nat.Partrec.Code.comp (zeroNodeMachine g b) shifted
  have eval (i : Nat) : machine.eval i=Part.some (f i) := evalComp (shiftedEval i) (rok i).2
  have exactOld (i j : Nat) : Address.before (a i) (a j)=earlier (Aperture.Graded.cap g d true) i j := by
    have cm:=cmpF i j
    rw [validCompare (legalF i) (legalF j),←(aok i).2,←(aok j).2,addressComparePRExact] at cm
    change (if Address.before (a i) (a j)=true then 1 else 0)=(if earlier (Aperture.Graded.cap g d true) i j=true then 1 else 0) at cm
    cases h₁:Address.before (a i) (a j) <;> cases h₂:earlier (Aperture.Graded.cap g d true) i j <;> simp [h₁,h₂] at cm ⊢
  have exactNew (i j : Nat) : numericLess (f i) (f j)↔earlier (Aperture.Graded.cap g d true) i j=true := by
    rw [zeroNodeCompare _ _ _ _ _ (oddShiftAtoms _) (oddShiftAtoms _),oddShiftBefore,
      ←hemb.exact _ _ _ _ (aok i).1 (aok j).1 (cok i).1 (cok j).1 (cok i).2 (cok j).2,exactOld]
  have inj : Function.Injective f := by
    intro i j e
    apply injF
    have hAddr : (a i).code=(a j).code := by
      apply congrArg Address.code
      apply hemb.injective _ _ _ _ (aok i).1 (aok j).1 (cok i).1 (cok j).1 (cok i).2 (cok j).2
      apply oddShiftInjective
      have ee := congrArg (fun n=>((Aperture.Batch.decode (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).1).2).1)) e
      simp only [f,zeroNode,indexedNodeCode,labelCode,Nat.add_sub_cancel,decoded] at ee
      have eq:=Address.codeInjective ee
      simpa only [stageAddress,Address.right.injEq,Address.indexed.injEq,Address.left.injEq,true_and] using eq
    have ri:=legalF i
    have rj:=legalF j
    rw [validPositionEval] at ri rj
    have same := ((aok i).2.symm.trans hAddr).trans (aok j).2
    rw [same] at ri
    exact leastAcceptUnique ri rj
  have exactBit (i j : Nat) : test bhComparePR (f i) (f j)=if earlier (Aperture.Graded.cap g d true) i j then 1 else 0 := by
    have bit := ModelBH.lessBit (f i) (f j)
    change test bhComparePR (f i) (f j)=0∨test bhComparePR (f i) (f j)=1 at bit
    by_cases h:earlier (Aperture.Graded.cap g d true) i j=true
    · rw [ite_eq_left h]
      exact (exactNew i j).mpr h
    · rw [ite_eq_right h]
      exact bit.elim id (fun e=>False.elim (h ((exactNew i j).mp e)))
  exact ⟨f,eval,inj,fun i=>zeroNodeLegal (rok i).1,fun i=>⟨_,_,oddShiftAtoms _,rfl⟩,exactNew,exactBit,actualFixedCutStock g b⟩

theorem compileUniformOrdinaryCorrect (g d : Nat) :
    let res:=compileUniformOrdinary g d
    ∃ f : Nat→Nat,
      (∀ i,res.machine.eval i=Part.some (f i)) ∧ Function.Injective f ∧
      (∀ i,numericLegal g res.stage (f i)) ∧
      (∀ i,∃ a r,atoms a=[]∧f i=zeroNode res.stage a r) ∧
      (∀ i j,numericLess (f i) (f j)↔earlier (Aperture.Graded.cap g d true) i j=true) ∧
      (∀ i j,test bhComparePR (f i) (f j)=if earlier (Aperture.Graded.cap g d true) i j then 1 else 0) ∧
      (∃ q : Pf,infer (Ctx.empty (g+2)) q=some ⟨[],[WO (formula (paddedActual g res.stage))]⟩) := by
  let out:=compileUniformClockDefault g d
  let h:=selectedOpenTree g d
  let op := compileOpenTerm g out.term h
  obtain ⟨p,hp,he⟩:=selectedClosedStage (g:=g) (d:=d)
  change out.term=ordinaryWrap p.term at he
  change (semanticAlgebra g).synth out.stage out.stage root=some p at hp
  have oe : op=compileOpenTerm g (ordinaryWrap p.term) (renamedClosedTree hp) :=
    compileOpenTermCongr he _ _
  have hvw : ∃ v w,openStageTerm g op.stage=some op.term ∧ Eval op.term parameterEnv w ∧
      ParamRel v w ∧ EffectiveAddressEmbedding (potentialValue p) v op.machine := by
    rw [oe]
    exact compileOpenTermCorrect hp _
  obtain ⟨stageTerm,stageActual,hf,evalF,injF,legalF,cmpF,sourceF⟩:=compileUniformClockDefaultCorrect g d
  exact composeClockWithOpenCorrect g d out op hp he stageActual ⟨hf,evalF,injF,legalF,cmpF⟩ hvw

#print axioms compileUniformOrdinary
#print axioms compileUniformOrdinaryCorrect
end NativeLongAsk.OrderSemantic.OpenAggregate
