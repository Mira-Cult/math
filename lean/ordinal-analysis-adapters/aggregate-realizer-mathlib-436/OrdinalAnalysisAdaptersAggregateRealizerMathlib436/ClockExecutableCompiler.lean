import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.ExecutableWitness
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.ClockRecursiveObjectStage
import OrdinalAnalysisAdaptersAggregateClock436.ClockAcceptedSource
import ArithmeticCodingMathlib.LiteralRecursiveMachine
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderFormation Denumerable
open Aperture.Bridge Aperture.Code Aperture.KB
open Aperture.Batch (encode decode decoded)
open NativeLongAsk.OrderSemantic.TraversalPositionHost NativeLongAsk.OrderSemantic.TraversalPosition
open NativeLongAsk.OrderSemantic.TraversalPathHost NativeLongAsk.OrderSemantic.TraversalPath
open NativeQuery.RawSourceOrder NativeLongAsk.ReceiptProofPlan.Numeric
open Z3Source Z3Source.Diagram Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
attribute [local irreducible] leastPosition validPosition paddedPositionBefore addressComparePR

theorem traversalSearchUniformCode :
    ∃ c : RCode,∀ q a,c.eval (Nat.pair q a)=traversalSearchPart q a := by
  have h : Primrec (fun p : (Nat×Nat)×Nat=>traversalSearchGuard p.1.1 p.1.2 p.2) :=
    Primrec.beq.comp ((Aperture.ComputabilityBridge.binaryPrim leastPosition).comp Primrec.snd
      (Aperture.ComputabilityBridge.pairPrim.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))) (Primrec.const 1)
  have h' : Partrec (fun p : Nat×Nat=>traversalSearchPart p.1 p.2) :=
    Partrec.rfind (show Partrec₂ (fun p : Nat×Nat=>fun r=>Part.some (traversalSearchGuard p.1 p.2 r)) from h.to₂.to_comp)
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp ((Partrec₂.unpaired').mpr h'.to₂)
  exact ⟨c,fun q a=>by rw [hc];simp [Nat.unpaired,Nat.unpair_pair]⟩

open Aperture.ComputabilityBridge.ExplicitCode
open Aperture.ComputabilityBridge (evalPair evalComp leftEval rightEval)
open Aperture.ComputabilityBridge.RecursiveReceipt (findEval findPred)

def traversalInverseGuardPR : PR 3 :=
  eqIf (two leastPosition (.proj 2) (pair (.proj 0) (.proj 1))) (constant 1) .zero (constant 1)

theorem traversalInverseGuardExact (q a r : Nat) :
    traversalInverseGuardPR.eval (cons q (cons a (cons r Fin.elim0)))=
      if traversalSearchGuard q a r then 0 else 1 := by
  unfold traversalInverseGuardPR traversalSearchGuard
  rw [runEq,runTwo,runPair,runConstant]
  change (if test leastPosition r (encode q a)=1 then 0 else 1)=_
  simp

def traversalGuardMachine : RCode :=
  .comp (ternaryMachine traversalInverseGuardPR) (.pair (.comp .left .left) (.pair (.comp .right .left) .right))

theorem traversalGuardMachineExact (q a r : Nat) :
    traversalGuardMachine.eval (Nat.pair (Nat.pair q a) r)=Part.some (if traversalSearchGuard q a r then 0 else 1) := by
  unfold traversalGuardMachine
  apply evalComp (evalPair (evalComp (leftEval _ _) (leftEval _ _))
    (evalPair (evalComp (leftEval _ _) (rightEval _ _)) (rightEval _ _)))
  rw [ternaryMachineEval]
  exact congrArg Part.some (traversalInverseGuardExact q a r)

def traversalSearchMachine : RCode := .comp (.rfind' traversalGuardMachine) (.pair .id .zero)
theorem traversalSearchMachineExact (q a : Nat) :
    traversalSearchMachine.eval (Nat.pair q a)=traversalSearchPart q a := by
  change ((Nat.Partrec.Code.pair .id .zero).eval (Nat.pair q a)).bind
    (Nat.Partrec.Code.rfind' traversalGuardMachine).eval=_
  rw [evalPair (Nat.Partrec.Code.eval_id _) rfl,Part.bind_some,findEval]
  have h : findPred traversalGuardMachine (Nat.pair q a) 0=(fun r=>Part.some (traversalSearchGuard q a r)) := by
    funext n
    unfold findPred
    rw [Nat.add_zero,traversalGuardMachineExact,Part.map_some]
    cases traversalSearchGuard q a n <;> rfl
  rw [h]
  exact Part.map_id' (fun _=>Nat.add_zero _) _

def historyMapMachine (g d : Nat) : RCode :=
  .comp (Aperture.ComputabilityBridge.literalCompile (fixedHistoryAddressPR g d)) (.pair .id .zero)

theorem historyMapMachineExact (g d n : Nat) :
    (historyMapMachine g d).eval n=Part.some ((paddedHistoryAddress (Aperture.Graded.cap g d true) n).code) := by
  rw [show (paddedHistoryAddress (Aperture.Graded.cap g d true) n).code=unary (fixedHistoryAddressPR g d) n from (fixedHistoryAddressPRExact g d n).symm]
  unfold historyMapMachine
  apply Aperture.ComputabilityBridge.evalComp
    (Aperture.ComputabilityBridge.evalPair (Nat.Partrec.Code.eval_id n) rfl)
  exact Aperture.ComputabilityBridge.compileEval (fixedHistoryAddressPR g d) (cons n Fin.elim0)

/-- All fixed numerical constants of the executable bridge. None is
chosen afresh as the grade, width, derivation, or input changes. -/
structure ClockCompilerConstants where
  witnesses : WitnessCodeConstants
  rootInput : Nat
  search : RCode
  witnessesExact : witnesses=actualWitnessConstants
  rootExact : rootInput=witnessInput witnessedRootDictionaries witnessedRootNumbers
  searchExact : ∀ q a,(search.curry q).eval a=traversalSearchPart q a

def actualClockCompilerConstants : ClockCompilerConstants where
  witnesses := actualWitnessConstants
  rootInput := witnessInput witnessedRootDictionaries witnessedRootNumbers
  search := traversalSearchMachine
  witnessesExact := rfl
  rootExact := rfl
  searchExact := by intro q a; rw [Nat.Partrec.Code.eval_curry];exact traversalSearchMachineExact q a

def rootAddressMachine (K : ClockCompilerConstants) (c : RCode) (g d : Nat) : RCode :=
  .comp K.witnesses.apply (.pair (.comp c (.const K.rootInput)) (historyMapMachine g d))

structure ClockCompiledOutput where
  stage : Nat
  term : Term
  traversalCode : Nat
  machine : RCode

theorem rootAddressMachineGraph (K : ClockCompilerConstants) {c : RCode} {z : Nat}
    (hz : z∈c.eval (witnessInput witnessedRootDictionaries witnessedRootNumbers))
    (g d n : Nat) {a : Address}
    (ha : a.code∈(ofNat RCode z).eval (paddedHistoryAddress (Aperture.Graded.cap g d true) n).code) :
    a.code∈(rootAddressMachine K c g d).eval n := by
  unfold rootAddressMachine
  rw [K.witnessesExact]
  change a.code∈(applicationWitness (.comp c (.const K.rootInput)) (historyMapMachine g d)).eval n
  apply applicationWitnessEval (u:=z) (v:=(paddedHistoryAddress (Aperture.Graded.cap g d true) n).code) ?_ ?_ ha
  · change z∈((Nat.Partrec.Code.const K.rootInput).eval n).bind c.eval
    rw [Nat.Partrec.Code.eval_const,Part.bind_some,K.rootExact]
    exact hz
  · rw [historyMapMachineExact]
    exact Part.mem_some _

def compileBoundedClock (K : ClockCompilerConstants) (g d b : Nat)
    (der : Aggregate.Derivation (formation g) b b root) : ClockCompiledOutput :=
  let R := boundedEffectiveResult K.witnesses K.witnessesExact der
  let t := ordinaryWrap R.potential.term
  let q := code (OrderTraversal.traversal t)
  ⟨b,t,q,.comp (K.search.curry q) (rootAddressMachine K R.code g d)⟩

/-- Uniformly chosen output stage and actual recursive code from the
nominated source reader; the accepted object proof concerns the
identical literal comparator. -/
theorem compileBoundedClockCorrect (K : ClockCompilerConstants) (g d b₀ : Nat)
    (der : Aggregate.Derivation (formation g) b₀ b₀ root)
    (hs : ∀ n,Admits (sourceValue ((semanticAlgebra g).evaluateTree der.tree)) (paddedHistoryAddress (Aperture.Graded.cap g d true) n)) :
    let out := compileBoundedClock K g d b₀ der
    ordinarySemanticStage g out.stage=some out.term ∧
    out.traversalCode=code (OrderTraversal.traversal out.term) ∧
    ∃ f : Nat→Nat,(∀ n,out.machine.eval n=Part.some (f n)) ∧ Function.Injective f ∧
      (∀ n,unary (validPosition out.traversalCode) (f n)=1) ∧
      (∀ i j,test (paddedPositionBefore out.traversalCode) (f i) (f j)=
        if earlier (Aperture.Graded.cap g d true) i j then 1 else 0) ∧
      ∃ proof : Pf,infer (Ctx.empty (g+2)) proof=some ⟨[],[WO (formula (paddedPositionBefore out.traversalCode))]⟩ := by
  let R := boundedEffectiveResult K.witnesses K.witnessesExact der
  let p := R.potential
  let stageTerm := ordinaryWrap p.term
  let q := code (OrderTraversal.traversal stageTerm)
  change ordinarySemanticStage g b₀=some stageTerm ∧ q=code (OrderTraversal.traversal stageTerm) ∧
    ∃ f : Nat→Nat,(∀ n,(Nat.Partrec.Code.comp (K.search.curry q) (rootAddressMachine K R.code g d)).eval n=Part.some (f n)) ∧
    Function.Injective f ∧ (∀ n,unary (validPosition q) (f n)=1) ∧
    (∀ i j,test (paddedPositionBefore q) (f i) (f j)=if earlier (Aperture.Graded.cap g d true) i j then 1 else 0) ∧
    ∃ proof : Pf,infer (Ctx.empty (g+2)) proof=some ⟨[],[WO (formula (paddedPositionBefore q))]⟩
  have hmajor := R.valid
  obtain ⟨a,b,z,ha,hb,hz,hr⟩ := hmajor witnessedRootTypes witnessedRootSpecies
    primitiveEnv rootPotentialEnv (.plus::primitiveEnv) witnessedRootDictionaries witnessedRootNumbers witnessedI
    rfl witnessedRootContextDenote witnessedRootI witnessedRootRelated (witnessedRootRealized primitiveEnv)
  have ea := Run.unique ha (sourceEval ((semanticAlgebra g).evaluateTree der.tree))
  have eb := Run.unique hb (potentialEval p)
  rw [ea,eb] at hr
  have hk : EffectiveAddressEmbedding (sourceValue ((semanticAlgebra g).evaluateTree der.tree)) (potentialValue p) (ofNat RCode z) := hr.2.2
  obtain ⟨ht,he,hm,hrep,hwf⟩ := ordinaryStageAddresses R.generated
  have hreal := traversalRealizes he
  let x := paddedHistoryAddress (Aperture.Graded.cap g d true)
  have had (n : Nat) : ∃ y,Admits (potentialValue p) y ∧ y.code∈(ofNat RCode z).eval (x n).code := hk.total _ (hs n)
  let y := fun n=>Classical.choose (had n)
  have hy (n : Nat) : Admits (potentialValue p) (y n) ∧ (y n).code∈(ofNat RCode z).eval (x n).code := Classical.choose_spec (had n)
  have hpos (n : Nat) : ∃ m,m∈traversalSearchPart q (y n).code ∧
      unary (validPosition q) m=1 ∧ receiptAddr m=(y n).code :=
    traversalSearchPartCorrect hm hreal (hy n).1
  let f := fun n=>Classical.choose (hpos n)
  have hf (n : Nat) : f n∈traversalSearchPart q (y n).code ∧
      unary (validPosition q) (f n)=1 ∧ receiptAddr (f n)=(y n).code := Classical.choose_spec (hpos n)
  refine ⟨ht,rfl,f,?_,?_,?_,?_,?_⟩
  · intro n
    apply Part.eq_some_iff.mpr
    change f n∈((rootAddressMachine K R.code g d).eval n).bind (K.search.curry q).eval
    apply Part.mem_bind (rootAddressMachineGraph K hz g d n (hy n).2)
    rw [K.searchExact]
    exact (hf n).1
  · intro i j e
    apply paddedHistoryInjective (Aperture.Graded.cap g d true)
    apply hk.injective _ _ _ _ (hs i) (hs j) (hy i).1 (hy j).1 (hy i).2 (hy j).2
    apply Address.codeInjective
    exact ((hf i).2.2).symm.trans ((congrArg receiptAddr e).trans (hf j).2.2)
  · intro n
    exact (hf n).2.1
  · intro i j
    rw [validCompare (hf i).2.1 (hf j).2.1,(hf i).2.2,(hf j).2.2,addressComparePRExact]
    have ho : Address.before (x i) (x j)=Address.before (y i) (y j) := hk.exact _ _ _ _ (hs i) (hs j) (hy i).1 (hy j).1 (hy i).2 (hy j).2
    rw [←ho,paddedHistoryBefore]
  · have eh := fixedStageStock ht
    rw [NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.tmCodeExact] at eh
    exact eh


/-- Exact compiler on the nominated original reader syntax. -/
def compileClockEmbedding (K : ClockCompilerConstants) (g d : Nat) (t : Term) (h : t=fixedSource g d) :
    ClockCompiledOutput :=
  compileBoundedClock K g d (clockStageFromSource g d t h) (clockDerivationFromSource g d t h)

theorem compileClockEmbeddingCorrect (K : ClockCompilerConstants) (g d : Nat) (t : Term) (h : t=fixedSource g d) :
    let out := compileClockEmbedding K g d t h
    ordinarySemanticStage g out.stage=some out.term ∧
    out.traversalCode=code (OrderTraversal.traversal out.term) ∧
    ∃ f : Nat→Nat,(∀ n,out.machine.eval n=Part.some (f n)) ∧ Function.Injective f ∧
      (∀ n,unary (validPosition out.traversalCode) (f n)=1) ∧
      (∀ i j,test (paddedPositionBefore out.traversalCode) (f i) (f j)=
        if earlier (Aperture.Graded.cap g d true) i j then 1 else 0) ∧
      ∃ proof : Pf,infer (Ctx.empty (g+2)) proof=some ⟨[],[WO (formula (paddedPositionBefore out.traversalCode))]⟩ :=
  compileBoundedClockCorrect K g d _ (clockDerivationFromSource g d t h) (clockDerivationFromSourceAdmits g d t h)

def compileAcceptedClockEmbedding (K : ClockCompilerConstants) (g d : Nat)
    (i : Aperture.Tier.Source.Target.Input (g+2))
    (hexact : ∀ a b,test i.code a b=if earlier (Aperture.Graded.cap g d true) a b then 1 else 0) :
    ClockCompiledOutput :=
  compileBoundedClock K g d (acceptedClockStage g d i hexact) (acceptedClockDerivation g d i hexact)

theorem compileAcceptedClockEmbeddingCorrect (K : ClockCompilerConstants) (g d : Nat)
    (i : Aperture.Tier.Source.Target.Input (g+2))
    (hexact : ∀ a b,test i.code a b=if earlier (Aperture.Graded.cap g d true) a b then 1 else 0) :
    let out := compileAcceptedClockEmbedding K g d i hexact
    ordinarySemanticStage g out.stage=some out.term ∧
    out.traversalCode=code (OrderTraversal.traversal out.term) ∧
    ∃ f : Nat→Nat,(∀ n,out.machine.eval n=Part.some (f n)) ∧ Function.Injective f ∧
      (∀ n,unary (validPosition out.traversalCode) (f n)=1) ∧
      (∀ i j,test (paddedPositionBefore out.traversalCode) (f i) (f j)=
        if earlier (Aperture.Graded.cap g d true) i j then 1 else 0) ∧
      ∃ proof : Pf,infer (Ctx.empty (g+2)) proof=some ⟨[],[WO (formula (paddedPositionBefore out.traversalCode))]⟩ :=
  compileBoundedClockCorrect K g d _ (acceptedClockDerivation g d i hexact) (acceptedClockDerivationAdmits g d i hexact)

def compileUniformClockFamily (K : ClockCompilerConstants) (g d : Nat) : ClockCompiledOutput :=
  compileBoundedClock K g d (chosenClockStage g d) (chosenClockDerivation g d)

/-- The entire finite-stage/code selector is executable uniformly in
the grade and width, given one fixed tuple of independently certified
numerical constants. The chosen original accepted proof is obtained
by the already verified terminating numerical proof search; the
independent target grammar is unchanged. -/
theorem compileUniformClockFamilyCorrect (K : ClockCompilerConstants) (g d : Nat) :
    let out := compileUniformClockFamily K g d
    ordinarySemanticStage g out.stage=some out.term ∧
    out.traversalCode=code (OrderTraversal.traversal out.term) ∧
    ∃ f : Nat→Nat,(∀ n,out.machine.eval n=Part.some (f n)) ∧ Function.Injective f ∧
      (∀ n,unary (validPosition out.traversalCode) (f n)=1) ∧
      (∀ i j,test (paddedPositionBefore out.traversalCode) (f i) (f j)=
        if earlier (Aperture.Graded.cap g d true) i j then 1 else 0) ∧
      ∃ proof : Pf,infer (Ctx.empty (g+2)) proof=some ⟨[],[WO (formula (paddedPositionBefore out.traversalCode))]⟩ :=
  compileBoundedClockCorrect K g d _ (chosenClockDerivation g d) (chosenClockDerivationAdmits g d)

/-- Canonical fully executable instance; no external numerical constants
need to be supplied. The code is mathematical and not a complexity
bound for the receipt interpreter. -/
def compileUniformClockDefault (g d : Nat) : ClockCompiledOutput :=
  compileUniformClockFamily actualClockCompilerConstants g d

theorem compileUniformClockDefaultCorrect (g d : Nat) :
    let out := compileUniformClockDefault g d
    ordinarySemanticStage g out.stage=some out.term ∧
    out.traversalCode=code (OrderTraversal.traversal out.term) ∧
    ∃ f : Nat→Nat,(∀ n,out.machine.eval n=Part.some (f n)) ∧ Function.Injective f ∧
      (∀ n,unary (validPosition out.traversalCode) (f n)=1) ∧
      (∀ i j,test (paddedPositionBefore out.traversalCode) (f i) (f j)=
        if earlier (Aperture.Graded.cap g d true) i j then 1 else 0) ∧
      ∃ proof : Pf,infer (Ctx.empty (g+2)) proof=some ⟨[],[WO (formula (paddedPositionBefore out.traversalCode))]⟩ :=
  compileUniformClockFamilyCorrect actualClockCompilerConstants g d

#print axioms actualClockCompilerConstants
#print axioms compileUniformClockDefault
#print axioms compileUniformClockDefaultCorrect
#print axioms traversalSearchMachineExact
#print axioms compileBoundedClockCorrect
#print axioms compileClockEmbeddingCorrect
#print axioms compileAcceptedClockEmbeddingCorrect
#print axioms compileUniformClockFamily
#print axioms compileUniformClockFamilyCorrect
end NativeLongAsk.OrderSemantic
