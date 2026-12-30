import SourceProofTransport.Sponsor.StockSponsorOldNumber
/-!
**Search terms** · interleaved primitive recursion | multiplicative reentry |
tester stack bound | linked Number syntax compiler | exact historical program

The stack charges a pending multiplication one more than a pending
addition. Its step replaces the multiplier by its left term and a bare
carry. The argument and bracket can grow without affecting this measure.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open StockIndexedUnifiedPRScaffold (vec nodeCode)

variable {X Y Z A B C : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}

open RichGentzen RichGentzen.Signed
open Z3Source (SortTy NumTm Tm Fm Pf Seq)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedFiniteWords (signWord)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open StockIndexedSourcePRScope (packVec)

open StockPALeavesSymbolicThree (impF impT rightF leftT testBody stepBody invMatrix)
open StockPALeavesSymbolicSix (rightT base shift scale fromOldNumber Tester Finish Program
  stepBase enterT enterF invBranch indBranch guardBranch stepRaw)
open StockPALeavesSymbolicSix renaming close → finishTest

namespace Numerals

def size : Term → Nat
  | .old .. | .zero => 1
  | .succ a => size a + 1
  | .add a b | .mul a b => size a + size b + 1

def load : Gauge → Nat
  | .ground _ => 0
  | .plus a p => load p + 5 * size a + 3
  | .times a p => load p + 5 * size a + 4
  | .carry _ p => load p + 1

inductive Job where
  | start (p : Gauge) (C : Br)
  | step (p : Gauge) (v : E) (C : Br)
  | run (t : Term) (p : Gauge) (C : Br)

def weight : Job → Nat
  | .start p _ | .step p _ _ => load p
  | .run t p _ => load p + 5 * size t + 2

def issue : Job → Finish → Tree
  | .start p C => p.tester.start C
  | .step p v C => p.tester.step v C
  | .run t p C => t.program p.tester C

def followAdd (p : Gauge) (a : E) (s : Piece) :=
  stitch s (move p a (.add a .zero) (.sym (.addZ a)) s.2)
def followMul (p : Gauge) (a : E) (s : Piece) :=
  stitch s (move p .zero (.mul a .zero) (.sym (.mulZ a)) s.2)
def stepAdd (p : Gauge) (a v : E) (s : Piece) :=
  stitch s (move p (.succ (.add a v)) (.add a (.succ v)) (.sym (.addS a v)) s.2)
def stepMul (p : Gauge) (a v : E) (s : Piece) :=
  stitch s (move p (.add (.mul a v) a) (.mul a (.succ v)) (.sym (.mulS a v)) s.2)

def make : Job → Piece
  | .start (.ground _) C => ([],C)
  | .start (.plus a p) C => followAdd p a.value (make (.run a p C))
  | .start (.times a p) C => followMul p a.value (make (.start p C))
  | .start (.carry c p) C => move p c (.add c .zero) (.sym (.addZ c)) C
  | .step (.ground Q) v C => stepPart Q v C
  | .step (.plus a p) v C => stepAdd p a.value v (make (.step p (.add a.value v) C))
  | .step (.times a p) v C =>
    stepMul p a.value v (make (.run a (.carry (.mul a.value v) p) C))
  | .step (.carry c p) v C => stepAdd p c v (make (.step p (.add c v) C))
  | .run (.old x y d) p C =>
    let D := oldAt p x C
    linkedPart p x y d C (make (.start p (startAt p D).2))
      (make (.step p (indAt p D) (stepAt p D).2))
  | .run .zero p C => make (.start p C)
  | .run (.succ a) p C =>
    let y := make (.run a p C)
    stitch y (make (.step p a.value y.2))
  | .run (.add a b) p C => make (.run b (.plus a p) C)
  | .run (.mul a b) p C => make (.run b (.times a p) C)
termination_by j => weight j
decreasing_by all_goals simp only [weight,size,load]; omega

theorem make_exact (j : Job) : Works (make j) (issue j) := by
  induction j using make.induct
  all_goals rw [make]
  all_goals try exact linked_ok _ _ _ _ _ (by assumption) (by assumption)
  all_goals try assumption
  all_goals try (intro f; rfl)
  all_goals
    unfold Works at *
    intro f
    simp only [followAdd,followMul,stepAdd,stepMul,
      show ∀ (s : Piece) (k : Br → Piece), stitch s (k s.2) = followed s k from fun _ _ => rfl,
      followed_ok,move_ok,issue,Gauge.tester,shift,scale,Term.program] at *
  all_goals try (solve | apply_assumption)
  case case11 a p C y ih₂ ih₁ =>
    rw [plug_stitch,ih₁]
    exact ih₂ (fun D => p.tester.step a.value D f)

#print axioms make_exact

end Numerals
open Numerals

def Rep.Numerals_followAdd {a : X → Gauge} {b : X → E} {c : X → Piece}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Numerals.followAdd (a x) (b x) (c x)) := by
  simp only [Numerals.followAdd]
  assemble_words

def Rep.Numerals_followMul {a : X → Gauge} {b : X → E} {c : X → Piece}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Numerals.followMul (a x) (b x) (c x)) := by
  simp only [Numerals.followMul]
  assemble_words

def Rep.Numerals_stepAdd {a : X → Gauge} {b : X → E} {c : X → E} {d : X → Piece}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Numerals.stepAdd (a x) (b x) (c x) (d x)) := by
  simp only [Numerals.stepAdd]
  assemble_words

def Rep.Numerals_stepMul {a : X → Gauge} {b : X → E} {c : X → E} {d : X → Piece}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Numerals.stepMul (a x) (b x) (c x) (d x)) := by
  simp only [Numerals.stepMul]
  assemble_words


end StockSponsor.Static
