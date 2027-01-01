import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.SelectedWitnessCode
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.OrdinaryCutCodeComputability
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.OrdinaryMachineAssembly
import ArithmeticCodingMathlib.SerializedMachineCompiler

/-! Exact code emitter of the original uniform ordinary collapse
compiler. Each raw finite program syntax is compiled by the existing
literal serializer, and both selected finite witness programs are
the actual ones produced by the dependent semantic algebra. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrderFormation OrderPotential OpenAggregate
open Aperture.Bridge Aperture.Code Aperture.ComputabilityBridge
open Aperture.ComputabilityBridge.ExplicitCode
open Nat.Partrec.Code
open NativeLongAsk.OrderSemantic.TraversalPathHost
open scoped NativeQuery.NativeSyntaxPrimcodable
open NativeQuery.NativeSyntaxPrimcodable

theorem literalCompileComputable {A : Type} [Primcodable A] {n : Nat}
    {p : A→PR n} (h : SyntaxC p) : Computable (fun a=>literalCompile (p a)) :=
  (serializedCompilePR.to_comp.comp h).of_eq fun a=>serializedCompileExact (p a)

theorem binaryMachineComputable {A : Type} [Primcodable A] {p : A→PR 2}
    (h : SyntaxC p) : Computable (fun a=>binaryMachine (p a)) :=
  primrec₂_comp.to_comp.comp (literalCompileComputable h) (Computable.const (Nat.Partrec.Code.pair .left (.pair .right .zero)))

theorem fixedHistoryAddressSyntax : SyntaxC (fun p:Nat×Nat=>fixedHistoryAddressPR p.1 p.2) :=
  SyntaxC.chooseZero (syn_legalCode Prod.fst Prod.snd Primrec.fst Primrec.snd).to_comp
    (SyntaxC.constant _) (SyntaxC.constant _)

theorem historyMapMachineComputable : Computable (fun p:Nat×Nat=>historyMapMachine p.1 p.2) :=
  primrec₂_comp.to_comp.comp (literalCompileComputable fixedHistoryAddressSyntax) (Computable.const (Nat.Partrec.Code.pair .id .zero))

def closedPrimitives : List Term :=
  [OrderTraversal.leaf 0,OrderTraversal.leaf 1,OrderTraversal.binary 2,OrderTraversal.binary 3,OrderTraversal.power,OrderTraversal.indexed]

theorem closedPrimitiveExact (i : Nat) :
    closedPrimitives[i]?.getD (OrderTraversal.leaf 0)=OrderTraversal.primitive i := by
  rcases i with _|i; · rfl
  rcases i with _|i; · rfl
  rcases i with _|i; · rfl
  rcases i with _|i; · rfl
  rcases i with _|i; · rfl
  rcases i with _|i; · rfl
  rfl

theorem closedPrimitivePrim : Primrec OrderTraversal.primitive :=
  (Primrec.option_getD.comp (Primrec.list_getElem?₁ closedPrimitives) (Primrec.const (OrderTraversal.leaf 0))).of_eq closedPrimitiveExact

theorem closeOrderComputable : Computable OrderTraversal.closeOrder := by
  have H := (termTySubPlainComputable (P:=_root_.Unit) (r:=fun _ _=>OrderTraversal.R)
    (Computable.const OrderTraversal.R)).comp ((Computable.const ()).pair Computable.id)
  have J := (termSubPlainComputable (P:=_root_.Unit) (r:=fun _ i=>OrderTraversal.primitive i)
    (closedPrimitivePrim.to_comp.comp Computable.snd)).comp ((Computable.const ()).pair H)
  exact J

theorem closedTraversalComputable : Computable OrderTraversal.traversal :=
  appC closeOrderComputable (Computable.const (NativeLongAsk.numeral 0))

theorem chosenClockTraversalCodeComputable :
    Computable (fun p:Nat×Nat=>(compileUniformClockDefault p.1 p.2).traversalCode) := by
  have H := historicalCodePrim.to_comp.comp (closedTraversalComputable.comp closedStageTermComputable)
  exact H.of_eq fun p=>by rw [closedStageTermExact]; rfl

theorem stageAddressSyntax : SyntaxC stageAddressPR := by
  unfold stageAddressPR
  exact SyntaxC.inc (SyntaxC.pair (SyntaxC.constant _) (SyntaxC.inc (SyntaxC.pair
    (SyntaxC.constant _) (SyntaxC.pair
      (SyntaxC.numericalConstant (Computable.succ.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)))
      (SyntaxC.constant _)))))

theorem stageLabelSyntax : SyntaxC stageLabelPR :=
  SyntaxC.pair (SyntaxC.constant _) (SyntaxC.pair (SyntaxC.one stageAddressSyntax (SyntaxC.constant _)) (SyntaxC.constant _))

theorem stageNodeSyntax : SyntaxC stageNodePR :=
  SyntaxC.inc (SyntaxC.pair stageLabelSyntax (SyntaxC.constant _))

theorem stageGateSyntax : SyntaxC (fun p:Nat×Nat=>stageGatePR p.1 p.2) :=
  SyntaxC.eqIf (SyntaxC.one flatLabelSyntax (stageLabelSyntax.comp Computable.snd))
    (SyntaxC.constant _) (SyntaxC.constant _) (SyntaxC.constant _)

def closedMachineFromParts (p : RCode×RCode×Nat) : RCode :=
  .comp (traversalSearchMachine.curry p.2.2)
    (.comp K.apply (.pair (.comp p.1 (.const actualClockCompilerConstants.rootInput)) p.2.1))

theorem closedMachineFromPartsPrim : Primrec closedMachineFromParts := by
  unfold closedMachineFromParts
  exact primrec₂_comp.comp
    (primrec₂_curry.comp (Primrec.const traversalSearchMachine) (Primrec.snd.comp Primrec.snd))
    (primrec₂_comp.comp (Primrec.const _) (primrec₂_pair.comp
      (primrec₂_comp.comp Primrec.fst (Primrec.const _)) (Primrec.fst.comp Primrec.snd)))

theorem closedMachineFromPartsExact (p : Nat×Nat) :
    closedMachineFromParts (closedWitnessCode p,historyMapMachine p.1 p.2,
      (compileUniformClockDefault p.1 p.2).traversalCode) =
      (compileUniformClockDefault p.1 p.2).machine := by
  rw [closedWitnessCodeExact]
  rfl

theorem actualClosedMachineComputable :
    Computable (fun p:Nat×Nat=>(compileUniformClockDefault p.1 p.2).machine) :=
  (closedMachineFromPartsPrim.to_comp.comp
    (closedWitnessCodeComputable.pair (historyMapMachineComputable.pair chosenClockTraversalCodeComputable))).of_eq
      closedMachineFromPartsExact

def finalGeneratedMachine (p : Nat×Nat) : RCode :=
  assembleGeneratedCode ((compileUniformClockDefault p.1 p.2).machine,openWitnessCode p,
    binaryMachine (stageGatePR p.1 (compileUniformOrdinary p.1 p.2).stage),
    binaryMachine (stageNodePR (compileUniformOrdinary p.1 p.2).stage))

theorem finalGeneratedMachineExact (p : Nat×Nat) :
    finalGeneratedMachine p=(compileUniformOrdinary p.1 p.2).machine := by
  unfold finalGeneratedMachine
  rw [openWitnessCodeExact]
  rfl

theorem actualOrdinaryMachineComputable :
    Computable (fun p:Nat×Nat=>(compileUniformOrdinary p.1 p.2).machine) := by
  have gate := (binaryMachineComputable stageGateSyntax).comp
    (Computable.fst.pair actualOpenStageSelectedComputable)
  have node := (binaryMachineComputable stageNodeSyntax).comp actualOpenStageSelectedComputable
  exact (assembleGeneratedCodePrimrec.to_comp.comp
    (actualClosedMachineComputable.pair (openWitnessCodeComputable.pair (gate.pair node)))).of_eq finalGeneratedMachineExact

theorem actualUniformOrdinaryCodeComputable :
    Computable (fun p:Nat×Nat=>((compileUniformOrdinary p.1 p.2).stage,
      Encodable.encode (compileUniformOrdinary p.1 p.2).machine)) :=
  actualOpenStageSelectedComputable.pair (Computable.encode.comp actualOrdinaryMachineComputable)

attribute [local irreducible] compileUniformOrdinary cutProofCode

theorem actualUniformCertifiedCodeComputable :
    Computable (fun p:Nat×Nat=>((compileUniformOrdinary p.1 p.2).stage,
      Encodable.encode (compileUniformOrdinary p.1 p.2).machine,
      cutProofCode p.1 (compileUniformOrdinary p.1 p.2).stage)) := by
  have H : Computable (fun p:Nat×Nat=>cutProofCode p.1 (compileUniformOrdinary p.1 p.2).stage) :=
    actualCutProofCodeComputable.comp
      ((Computable.fst : Computable (Prod.fst : Nat×Nat→Nat)).pair actualOpenStageSelectedComputable)
  have M : Computable (fun p:Nat×Nat=>Encodable.encode (compileUniformOrdinary p.1 p.2).machine) :=
    Computable.encode.comp actualOrdinaryMachineComputable
  exact actualOpenStageSelectedComputable.pair (M.pair H)

theorem actualCertifiedOrdinaryOutputComputable :
    Computable (fun p:Nat×Nat=>
      let o:=compileUniformCertifiedOrdinary p.1 p.2
      (o.stage,Encodable.encode o.machine,o.proofCode)) :=
  actualUniformCertifiedCodeComputable

#print axioms actualUniformOrdinaryCodeComputable
#print axioms actualUniformCertifiedCodeComputable
#print axioms actualCertifiedOrdinaryOutputComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis
