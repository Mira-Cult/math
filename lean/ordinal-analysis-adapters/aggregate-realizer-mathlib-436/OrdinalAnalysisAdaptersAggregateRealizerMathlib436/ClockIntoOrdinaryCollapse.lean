import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.ClosedOpenEffective
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.ZeroNodeExecutable
import GradedClocks.HistoryTrace

/-! Actual effective total history embedding into the same independent
ordinary trace collapse whose fixed cuts are source-provable. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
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

def receiptAddressPR : PR 1 := ra (receiptRow (.proj 0))

theorem receiptAddressPRExact (r : Nat) : unary receiptAddressPR r=receiptAddr r := by
  unfold receiptAddressPR unary receiptAddr
  simp only [receiptRow,receiptIndex,receiptWord,ra,fieldEval,TraversalPositionHost.rowEval,runOne,runFirst,runSecond,
    PR.eval,cons,Fin.cases_zero,aH]

theorem selectedClosedStage {g d : Nat} :
    ∃ p : SemanticPotential g root,
      (semanticAlgebra g).synth (compileUniformClockDefault g d).stage
        (compileUniformClockDefault g d).stage root=some p ∧
      (compileUniformClockDefault g d).term=ordinaryWrap p.term := by
  have h := (compileUniformClockDefaultCorrect g d).1
  unfold ordinarySemanticStage semanticStageTerm at h
  cases e : (semanticAlgebra g).synth (compileUniformClockDefault g d).stage
      (compileUniformClockDefault g d).stage root with
  | none=>simp [e] at h
  | some p=>exact ⟨p,rfl,by simpa [e] using h.symm⟩

/-- For every fixed grade and width, there is a total partial-recursive
code realizing the original entire padded history order in the actual
zero-child terms of one fixed open aggregate cut. The accepted source
proof is for that very same cut. -/
theorem actualClockIntoOrdinary (g d : Nat) :
    ∃ (b : Nat) (machine : RCode) (f : Nat→Nat),
      (∀ i,machine.eval i=Part.some (f i)) ∧ Function.Injective f ∧
      (∀ i,numericLegal g b (f i)) ∧
      (∀ i,∃ a r,atoms a=[]∧f i=zeroNode b a r) ∧
      (∀ i j,numericLess (f i) (f j)↔earlier (Aperture.Graded.cap g d true) i j=true) ∧
      (∀ i j,test bhComparePR (f i) (f j)=if earlier (Aperture.Graded.cap g d true) i j then 1 else 0) ∧
      (∃ q : Pf,infer (Ctx.empty (g+2)) q=some ⟨[],[WO (formula (paddedActual g b))]⟩) := by
  let out:=compileUniformClockDefault g d
  obtain ⟨p,hp,he⟩:=selectedClosedStage (g:=g) (d:=d)
  obtain ⟨b,t,v,w,emb,ht,hv,hrel,hemb⟩:=closedStageEffectiveOpen hp
  obtain ⟨stageTerm,stageActual,hf,evalF,injF,legalF,cmpF,sourceF⟩:=compileUniformClockDefaultCorrect g d
  change (semanticAlgebra g).synth out.stage out.stage root=some p at hp
  change out.term=ordinaryWrap p.term at he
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
  let mid := Nat.Partrec.Code.comp emb (.comp (unaryMachine receiptAddressPR) out.machine)
  have hb (i : Nat) : ∃ c : Address,Admits v c ∧ c.code∈emb.eval (a i).code := hemb.total _ (aok i).1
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
  exact ⟨b,machine,f,eval,inj,fun i=>zeroNodeLegal (rok i).1,fun i=>⟨_,_,oddShiftAtoms _,rfl⟩,exactNew,exactBit,actualFixedCutStock g b⟩

theorem clockExtensionOrdinary {g d : Nat} {f : Nat→Nat}
    (cmp : ∀ i j,numericLess (f i) (f j)↔earlier (Aperture.Graded.cap g d true) i j=true)
    (w : Word) (i : Nat) (h : valid (Aperture.Graded.cap g d true) (w++[i])=true) :
    numericLess (f (pack (w++[i]))) (f (pack w)) := by
  apply (cmp _ _).mpr
  have hv:=validPrefix _ _ _ h
  simp [earlier,unpack_pack,h,hv,earlierExtension]

#print axioms actualClockIntoOrdinary
#print axioms clockExtensionOrdinary
end NativeLongAsk.OrderSemantic.OpenAggregate
