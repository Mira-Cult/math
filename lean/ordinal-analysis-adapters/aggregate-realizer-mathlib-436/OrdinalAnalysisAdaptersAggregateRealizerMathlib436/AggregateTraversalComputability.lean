import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateTermSubstitution
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateStageTotality
import OrdinalAnalysisAdaptersAggregate436.OpenAggregateTraversal
import TraversalPathExactness
import NativeReceiptAlignment

/-! The actual emitted traversal term and its historical numerical
encoding are total recursive, from the exact original open stage
and ordinary capture-safe closing substitutions. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrderFormation OrderPotential OpenAggregate
open NativeQuery.NativeSyntaxPrimcodable
open scoped NativeQuery.NativeSyntaxPrimcodable

def traversalPrimitives : List Term :=
  [OrderTraversal.leaf 0,OrderTraversal.leaf 1,OrderTraversal.binary 2,
    OrderTraversal.binary 3,OrderTraversal.power,OrderTraversal.indexed,OrderTraversal.leaf 6]

theorem traversalPrimitiveExact (i : Nat) :
    traversalPrimitive i=(traversalPrimitives[i]?).getD (OrderTraversal.leaf 0) := by
  rcases i with _|i; · rfl
  rcases i with _|i; · rfl
  rcases i with _|i; · rfl
  rcases i with _|i; · rfl
  rcases i with _|i; · rfl
  rcases i with _|i; · rfl
  rcases i with _|i; · rfl
  rfl

theorem traversalPrimitivePrim : Primrec traversalPrimitive :=
  (Primrec.option_getD.comp (Primrec.list_getElem?₁ traversalPrimitives) (Primrec.const (OrderTraversal.leaf 0))).of_eq
    fun i=>(traversalPrimitiveExact i).symm

theorem closeOpenOrderComputable : Computable closeOpenOrder := by
  have H := (termTySubPlainComputable (P:=_root_.Unit) (r:=fun _ _=>OrderTraversal.R)
    (Computable.const OrderTraversal.R)).comp ((Computable.const ()).pair Computable.id)
  have J := (termSubPlainComputable (P:=_root_.Unit) (r:=fun _ i=>traversalPrimitive i)
    (traversalPrimitivePrim.to_comp.comp Computable.snd)).comp ((Computable.const ()).pair H)
  exact J

theorem openTraversalComputable : Computable openTraversal :=
  appC closeOpenOrderComputable (Computable.const (NativeLongAsk.numeral 0))

theorem ordinaryWrapOpenComputable : Computable ordinaryWrapOpen := by
  have H := lamC (Computable.const binaryI) (lamC (Computable.const I) (lamC (Computable.const sumI)
    (lamC (Computable.const unaryI) (lamC (Computable.const binaryI) (lamC (Computable.const binaryI)
      (lamC (Computable.const I) (lamC (Computable.const I) Computable.id)))))))
  exact appC (appC (appC (appC (appC (appC (appC (appC H (Computable.const (Term.var 2)))
    (Computable.const (Term.var 6))) (Computable.const sumPotential))
    (Computable.const (Term.var 4))) (Computable.const (Term.var 3))) (Computable.const (Term.var 2)))
    (Computable.const (Term.var 1))) (Computable.const (Term.var 0))

theorem actualOpenTraversalComputable :
    Computable (fun p : Nat×Nat=>openStageTraversal p.1 p.2) :=
  Computable.option_map actualOpenStageTermComputable
    ((openTraversalComputable.comp ordinaryWrapOpenComputable).comp Computable.snd)

theorem historicalCodePrim : Primrec TraversalPathHost.code :=
  termCodePrim.of_eq NativeQuery.NativeSourceReceiptExact.termCodeEq

theorem actualOpenTraversalCodeComputable :
    Computable (fun p : Nat×Nat=>(openStageTraversal p.1 p.2).map TraversalPathHost.code) :=
  Computable.option_map actualOpenTraversalComputable
    (historicalCodePrim.to_comp.comp Computable.snd)

#print axioms actualOpenTraversalComputable
#print axioms actualOpenTraversalCodeComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis
