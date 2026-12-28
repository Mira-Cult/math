import OrdinalAnalysis.Operational
import PaidScripts

set_option autoImplicit false
namespace OrdinalAnalysisAdaptersPaidScripts436

open OrdinalAnalysis
open Aperture
open Aperture.Bridge (PR test)
open Aperture.KB (Word before)
open Aperture.Descent (Stream)
open StockSponsor.Live
open StockSponsor.Live.Gentzen
open StockSponsor.Graph (Legal index Port)

/-- The actual rootless literal numerical order restricted to Graph.Legal. -/
def markOrder : OrdinalAnalysis.Order Nat :=
  ⟨Legal, fun y x => test Graded.Wide.literal y x = 1⟩

theorem markWF : WellFoundedSpec markOrder :=
  WellFoundedSpec.ofAmbient (Subrelation.wf
    (fun h => StockSponsor.Graph.Numeric.yes.mp h)
    Graded.Wide.literalOrder.wf)

private theorem unaryArgs (x : Nat) :
    (fun _ : Fin 1 => x) = Aperture.Bridge.cons x Fin.elim0 := by
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

private theorem binaryArgs (x y : Nat) :
    (fun i : Fin 2 => if i.val = 0 then x else y) =
      Aperture.Bridge.cons x (Aperture.Bridge.cons y Fin.elim0) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact Fin.cases rfl (fun k => Fin.elim0 k) j

def markDecisions : DecisionOps markOrder where
  legalCheck x := Aperture.Code.unary Graded.Wide.literalValid x == 1
  lessCheck y x := test Graded.Wide.literal y x == 1
  legalExact x := by
    change (Aperture.Code.unary Graded.Wide.literalValid x == 1) = true ↔ Legal x
    rw [Graded.Wide.literalValidEq, beq_iff_eq]
    unfold Legal
    split <;> simp_all
  lessExact _ _ _ _ := beq_iff_eq

def markPR :
    Operational.TypedNumericalOrder markOrder PR (fun _ p => p.eval) id where
  legalProgram := Graded.Wide.literalValid
  compareProgram := Graded.Wide.literal
  legalExact x := by
    change Graded.Wide.literalValid.eval (fun _ => x) = 1 ↔ _
    rw [unaryArgs]
    exact beq_iff_eq.symm.trans (markDecisions.legalExact x)
  compareExact x y hx hy := by
    change Graded.Wide.literal.eval (fun i => if i.val = 0 then x else y) = 1 ↔ _
    rw [binaryArgs]
    exact beq_iff_eq.symm.trans (markDecisions.lessExact x y hx hy)

/-- Exact literal comparison on two actual legal marks. -/
theorem markExternal {g : Nat} (y x : Mark g) :
    markOrder.before y.code x.code ↔
      before (g::y.width::y.history) (g::x.width::x.history) :=
  Mark.external y x

/-- The actual legal coin mark, realized as a physical history. -/
def coinMark (g w n d : Nat) : markOrder.Carrier :=
  ⟨(Mark.coins g w n d).code, (Mark.coins g w n d).legal⟩

abbrev BackedDial := {d : Dial // Backed d.queue}

/-- Exact actual supported queue/debt descent embedded in the literal
graph order at the specified grade and width. It does not claim that
all chart histories are reachable by a funded dial. -/
def dialDescent (g w : Nat) :
    DescentSpec (fun _ : BackedDial => True)
      (fun y x => Falls y.val x.val) markOrder where
  quote d := (Mark.dial g w d.val d.property).code
  legal d _ := (Mark.dial g w d.val d.property).legal
  strict s t _ _ h := Mark.spend g w s.property t.property h

/-- Every actual supplied Script produces a strict literal paid history
using exactly its given oracle's responses at the selected ask sites. -/
theorem paidScript {g : Nat} {E A : Type} {m : Mark g}
    (o : Stream) (r : Script g E A m) :
    Script.Paid o m (Script.history o r) (Script.terminal o r) :=
  Script.paid o r

/-- Exact tree sandwich for the supplied-script projection. No enclosing
width/cap calibration is assumed or concluded. -/
theorem scriptBetween {g : Nat} {E A : Type} {m : Mark g}
    (r : Script g E A m) (keep : E → Bool) :
    Tree.Below r.reads (Script.tree keep r) ∧
      Tree.Below (Script.tree keep r) r.full :=
  Script.between r keep

/-- Actual typed primitive-recursive graph-reply program. -/
def answerCode : PR 2 := StockSponsor.Graph.Numeric.answer

theorem answerExact (g w : Nat) (h : Word) (n : Nat) :
    test answerCode (index g w h) n = index g w (h ++ [n]) :=
  StockSponsor.Graph.Numeric.answer_exact g w h n

/-- The exact increasing cofinal family of real replies at an actual
physical query Port, not a general strategy/calibration statement. -/
theorem portFundamental {g w : Nat} {h : Word} (p : Port g w h) :
    let i := index g w h
    (∀ n, test Graded.Wide.literal (test answerCode i n) i = 1) ∧
    (∀ n m, test Graded.Wide.literal (test answerCode i n) (test answerCode i m) = 1 ↔ n < m) ∧
    (∀ y, test Graded.Wide.literal y i = 1 →
      test Graded.Wide.literal y (test answerCode i (y+1)) = 1) :=
  StockSponsor.Graph.Numeric.fundamental p

#print axioms markWF
#print axioms markDecisions
#print axioms markPR
#print axioms markExternal
#print axioms coinMark
#print axioms dialDescent
#print axioms paidScript
#print axioms scriptBetween
#print axioms answerExact
#print axioms portFundamental
end OrdinalAnalysisAdaptersPaidScripts436
