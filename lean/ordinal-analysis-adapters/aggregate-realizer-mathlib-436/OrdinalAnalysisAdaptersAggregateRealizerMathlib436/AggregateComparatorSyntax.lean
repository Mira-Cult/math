import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateTraversalComputability
import ArithmeticCodingMathlib.SyntaxC
import OpenAggregateSourceStock
import NumericBHLegal

/-! The actual padded indexed ordinary-collapse comparison program is
generated total recursively from grade and finite stage. Its generated
program still belongs to the literal PR language. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrderFormation OrderPotential OpenAggregate
open NativeLongAsk.ReceiptProofPlan.Numeric NativeLongAsk.OrderSemantic.TraversalPositionHost
open NativeLongAsk.OrderSemantic.TraversalPosition NativeLongAsk.OrderSemantic.TraversalPathHost
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB Aperture.MarkerAddress
open Aperture.ComputabilityBridge Aperture.ComputabilityBridge.GeneratedPR
open Aperture.Graded.PrimitiveDescent.Index (serial)
open ModelTraversal ModelBH
open FiniteOrderAnalysis.HenkinOrderClosure

abbrev GN := Nat×Nat

def guardFromCode (c : Nat) : PR 4 :=
  two openLeastPosition (.proj 3) (pair (constant c) (pair (.proj 1) (.proj 2)))

theorem guardFromCodeSyntax : SyntaxC guardFromCode := by
  unfold guardFromCode
  exact SyntaxC.two (SyntaxC.constant _) (SyntaxC.constant _)
    (SyntaxC.pair (SyntaxC.numericalConstant Computable.id)
      (SyntaxC.constant _))

theorem stageGuardSyntax : SyntaxC (fun p:GN=>stageReceiptGuard p.1 p.2) := by
  have G : Computable (fun p : GN=>serial (stageReceiptGuard p.1 p.2)) := by
    have H := Computable.option_casesOn actualOpenTraversalCodeComputable
      (Computable.const (serial (.zero : PR 4)))
      (guardFromCodeSyntax.comp Computable.snd).to₂
    refine H.of_eq fun p=>?_
    unfold stageReceiptGuard guardFromCode
    cases h : openStageTraversal p.1 p.2 <;> simp [h]
  exact G

def stageReceiptCode (g : Nat) : Nat→Nat
  | 0=>serial (stageReceiptGuard g 0)
  | n+1=>eqIfCode (serial (.proj 0 : PR 4),serial (constant (n:=4) (n+1)),
      serial (stageReceiptGuard g (n+1)),stageReceiptCode g n)

theorem stageReceiptCodeExact (g n : Nat) : stageReceiptCode g n=serial (stageReceiptAtPR g n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [stageReceiptCode,ih,eqIfCodeExact,stageReceiptAtPR]

attribute [local irreducible] stageReceiptGuard openLeastPosition serial stageReceiptAtPR

theorem stageReceiptCodeComputable : Computable (fun p:GN=>stageReceiptCode p.1 p.2) := by
  let T := GN×Nat×Nat
  have base : Computable (fun p:GN=>serial (stageReceiptGuard p.1 0)) :=
    stageGuardSyntax.comp (Computable.fst.pair (Computable.const 0))
  have hn : Computable (fun p:T=>p.2.1+1) := Computable.succ.comp (Computable.fst.comp Computable.snd)
  have hc : Computable (fun p:T=>serial (constant (n:=4) (p.2.1+1))) := SyntaxC.numericalConstant hn
  have hg : Computable (fun p:T=>serial (stageReceiptGuard p.1.1 (p.2.1+1))) :=
    stageGuardSyntax.comp ((Computable.fst.comp Computable.fst).pair hn)
  have step : Computable (fun p:T=>eqIfCode (serial (.proj 0 : PR 4),serial (constant (n:=4) (p.2.1+1)),
      serial (stageReceiptGuard p.1.1 (p.2.1+1)),p.2.2)) :=
    eqIfCodePrim.to_comp.comp ((Computable.const (serial (.proj 0 : PR 4))).pair
      (hc.pair (hg.pair (Computable.snd.comp Computable.snd))))
  have R := Computable.nat_rec (Computable.snd : Computable (Prod.snd : GN→Nat)) base step.to₂
  exact R.of_eq fun p=>by induction p.2 with
    | zero=>rfl
    | succ n ih=>simp only [stageReceiptCode,ih]

theorem stageReceiptSyntax : SyntaxC (fun p:GN=>stageReceiptAtPR p.1 p.2) :=
  stageReceiptCodeComputable.of_eq fun p=>stageReceiptCodeExact p.1 p.2

section
variable {A : Type} [Primcodable A] {n : Nat}

theorem andSyntax {a b : A→PR n} (ha : SyntaxC a) (hb : SyntaxC b) :
    SyntaxC (fun p=>NativeLongAsk.FinitePlan.Numeric.andPR (a p) (b p)) :=
  SyntaxC.eqIf ha (SyntaxC.constant _) hb (SyntaxC.constant _)

theorem eqBitSyntax {a b : A→PR n} (ha : SyntaxC a) (hb : SyntaxC b) :
    SyntaxC (fun p=>NativeLongAsk.FinitePlan.Numeric.eqBit (a p) (b p)) :=
  SyntaxC.eqIf ha hb (SyntaxC.constant _) (SyntaxC.constant _)

theorem nzSyntax {a : A→PR n} (ha : SyntaxC a) :
    SyntaxC (fun p=>NativeLongAsk.FinitePlan.Numeric.nonzeroBit (a p)) :=
  SyntaxC.chooseZero ha (SyntaxC.constant _) (SyntaxC.constant _)

theorem ltBitSyntax {a b : A→PR n} (ha : SyntaxC a) (hb : SyntaxC b) :
    SyntaxC (fun p=>ltBit (a p) (b p)) :=
  SyntaxC.ltIf ha hb (SyntaxC.constant _) (SyntaxC.constant _)

theorem nilSyntax : SyntaxC (fun _ : A=>NativeLongAsk.FinitePlan.Numeric.allPR (k:=n) []) :=
  SyntaxC.constant _

theorem consSyntax {a : A→PR n} {b : A→List (PR n)}
    (ha : SyntaxC a) (hb : SyntaxC (fun p=>NativeLongAsk.FinitePlan.Numeric.allPR (b p))) :
    SyntaxC (fun p=>NativeLongAsk.FinitePlan.Numeric.allPR (a p::b p)) :=
  andSyntax ha hb

theorem hdSyntax {x : A→PR n} (hx : SyntaxC x) : SyntaxC (fun p=>hd (x p)) :=
  SyntaxC.one (SyntaxC.constant _) (SyntaxC.one (SyntaxC.constant _) hx)

theorem tableSyntax {step : A→PR 2} (hs : SyntaxC step) : SyntaxC (fun p=>tablePR (step p)) :=
  SyntaxC.recursion (SyntaxC.constant _) (SyntaxC.inc (SyntaxC.pair
    (SyntaxC.two hs (SyntaxC.constant _) (SyntaxC.constant _)) (SyntaxC.constant _)))

theorem courseSyntax {step : A→PR 2} (hs : SyntaxC step) : SyntaxC (fun p=>coursePR (step p)) :=
  hdSyntax (SyntaxC.one (tableSyntax hs) (SyntaxC.constant _))

end

attribute [local irreducible] fullSupportPR addrTag addrPayload addrChild₀ addrChild₁
attribute [local irreducible] orderedArgumentsPR badLegalChildPR bhComparePR nodeChildren nodeLabel

theorem prefixReceiptSyntax : SyntaxC (fun p:GN=>prefixReceiptPR p.1 p.2) := by
  unfold prefixReceiptPR
  dsimp only
  repeat' first
    | exact stageReceiptSyntax
    | exact SyntaxC.constant _
    | apply consSyntax
    | exact nilSyntax
    | apply eqBitSyntax
    | apply nzSyntax
    | apply ltBitSyntax
    | apply SyntaxC.eqIf
    | apply SyntaxC.ltIf
    | apply SyntaxC.chooseZero
    | apply SyntaxC.two
    | apply SyntaxC.one
    | apply SyntaxC.pair
    | apply SyntaxC.compose stageReceiptSyntax
      intro i
      refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>Fin.cases ?_ (fun m=>m.elim0) l) k) j) i <;> exact SyntaxC.constant _
    | apply SyntaxC.inc
    | apply SyntaxC.numericalConstant (Computable.succ.comp Computable.snd)
    | exact SyntaxC.numericalConstant Computable.snd

theorem flatLabelSyntax : SyntaxC (fun p:GN=>flatLabelPR p.1 p.2) :=
  andSyntax prefixReceiptSyntax (SyntaxC.constant _)

theorem bhLegalStepSyntax : SyntaxC (fun p:GN=>bhLegalStep p.1 p.2) := by
  unfold bhLegalStep
  dsimp only
  repeat' first
    | exact flatLabelSyntax
    | exact SyntaxC.constant _
    | apply consSyntax
    | exact nilSyntax
    | apply eqBitSyntax
    | apply nzSyntax
    | apply SyntaxC.two
    | apply SyntaxC.one

theorem bhLegalSyntax : SyntaxC (fun p:GN=>bhLegalPR p.1 p.2) :=
  courseSyntax bhLegalStepSyntax

theorem actualSelectorSyntax : SyntaxC (fun p:GN=>actualSelector p.1 p.2) :=
  eqBitSyntax bhLegalSyntax (SyntaxC.constant _)

theorem actualPaddedSyntax : SyntaxC (fun p:GN=>paddedActual p.1 p.2) := by
  unfold paddedActual paddedCut
  dsimp only
  exact SyntaxC.chooseZero (SyntaxC.one actualSelectorSyntax (SyntaxC.constant _))
    (SyntaxC.chooseZero (SyntaxC.one actualSelectorSyntax (SyntaxC.constant _))
      (SyntaxC.constant _) (SyntaxC.constant _))
    (SyntaxC.chooseZero (SyntaxC.one actualSelectorSyntax (SyntaxC.constant _)) (SyntaxC.constant _) (SyntaxC.constant _))

#print axioms actualPaddedSyntax
end NativeLongAsk.OrderSemantic.ErasedSynthesis
