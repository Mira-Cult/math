import SourceProofTransport.Sponsor.StockSponsorTester
/-!
**Search terms** · exact Number callback | moveBase | stepBase |
oriented equality line | shifted source | multiplicative continuation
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

def movePart (Q a b : E) (d : Line) (C : Br) : Piece :=
  let aa := E.ap Q a
  let bb := E.ap Q b
  let ab := E.arr aa bb
  let ba := E.arr bb aa
  let both := E.conj ab ba
  let e := E.eq a b
  let i := invMatrix Q
  let i' := E.plug a 1 i
  let D := pos (E.arr e both) :: pos (.all 0 i') :: C
  let F := pos ab :: pos ba :: rightT e both D
  ([.allT 0 (.all 0 i) a, .allT 0 i' b,
    .notT (.conj e (.neg both)),.andF e (.neg both) (.clashE d),.notF both,
    .andT ab ba,.notT (.conj aa (.neg bb)),.andF aa (.neg bb) (.clash Q a),.notF bb],
    rightT aa bb F)

def move (p : Gauge) (a b : E) (d : Line) (C : Br) :=
  movePart p.head (p.arg a) (p.arg b) (p.orient d) C

theorem move_ok (p : Gauge) (a b : E) (d : Line) (C : Br) (f : Finish) :
    plug (move p a b d C) f = p.tester.move a b d C f := by
  induction p generalizing a b d with
  | ground => rfl
  | plus s p ih => exact ih (.add s.value a) (.add s.value b) (.add (.refl s.value) d)
  | times s p ih => exact ih (.mul s.value a) (.mul s.value b) (.mul (.refl s.value) d)
  | carry c p ih => exact ih (.add c a) (.add c b) (.add (.refl c) d)

def stepPart (Q a : E) (C : Br) : Piece :=
  let body := E.arr (.ap (Q.up 0) (.slot 0)) (.ap (Q.up 0) (.succ (.slot 0)))
  let aa := E.ap Q a
  let bb := E.ap Q (.succ a)
  ([.allT 0 body a,.notT (.conj aa (.neg bb)),.andF aa (.neg bb) (.clash Q a),.notF bb],
    rightT aa bb (pos (E.arr aa bb) :: C))

theorem step_ok (Q a : E) (C : Br) (f : Finish) :
    plug (stepPart Q a C) f = stepBase Q a C f := rfl

def positive (p : Gauge) (a : E) (C : Br) : Piece :=
  if p.drawn then ([.betaT 0 (p.view (.slot 0)) a],pos (p.view a)::C) else ([],C)

def negative (p : Gauge) (a : E) (C : Br) : Piece :=
  if p.drawn then ([.betaF 0 (p.view (.slot 0)) a],neg (p.view a)::C) else ([],C)

theorem positive_ok (p : Gauge) (a : E) (C : Br) (f : Finish) :
    plug (positive p a C) f = enterT p.tester a C f := by
  simp only [positive,enterT,drawn_ok,view_ok]
  split <;> rfl

theorem negative_ok (p : Gauge) (a : E) (C : Br) (f : Finish) :
    plug (negative p a C) f = enterF p.tester a C f := by
  simp only [negative,enterF,drawn_ok,view_ok]
  split <;> rfl

def followed (p : Piece) (q : Br → Piece) := stitch p (q p.2)

theorem followed_ok (p : Piece) (q : Br → Piece) (f : Finish) :
    plug (followed p q) f = plug p (fun D => plug (q D) f) := by
  rw [followed,plug_stitch]; rfl

def closedMove (p : Gauge) (a b : E) (d : Line) (C : Br) :=
  let T := positive p a C
  let F := negative p b T.2
  plugTree T (plugTree F (plugTree (move p a b d F.2) (p.endTree b)))

theorem closed_ok (p : Gauge) (a b : E) (d : Line) (C : Br) :
    closedMove p a b d C = enterT p.tester a C (fun D =>
      enterF p.tester b D (fun G => p.tester.move a b d G (fun _ => finishTest p.tester b))) := by
  change plug (positive p a C) (fun D => plug (negative p b D) (fun G =>
    plug (move p a b d G) (fun _ => p.endTree b))) = _
  simp only [positive_ok,negative_ok,move_ok,end_ok]

def invTree (p : Gauge) (C : Br) : Tree :=
  let w := p.witness
  let raw := invMatrix w
  let aN := bound C
  let a := E.p 0 aN
  let rawA := E.plug a 1 raw
  let A := neg (.all 0 rawA) :: C
  let bN := bound A
  let b := E.p 0 bN
  let aa := E.ap w a
  let bb := E.ap w b
  let ab := E.arr aa bb
  let ba := E.arr bb aa
  let e := E.eq a b
  let both := E.conj ab ba
  let F := rightF e both (neg (E.arr e both) :: A)
  let f := rightF aa bb (neg ab :: F)
  let r := rightF bb aa (neg ba :: F)
  .fresh 0 (.all 0 raw) aN (.fresh 0 rawA bN
    (impF e both (.andF ab ba (impF aa bb (closedMove p a b (.hyp a b) f))
      (impF bb aa (closedMove p b a (.sym (.hyp a b)) r)))))

theorem inv_ok (p : Gauge) (C : Br) : invTree p C = invBranch p.tester C := by
  simp only [invTree,invBranch,witness_ok,closed_ok]

end Numerals

open Numerals
def Rep.Numerals_movePart {a : X → E} {b : X → E} {c : X → E} {d : X → Line} {e : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => Numerals.movePart (a x) (b x) (c x) (d x) (e x)) := by
  simp only [Numerals.movePart]
  assemble_words

def Rep.Numerals_move {a : X → Gauge} {b : X → E} {c : X → E} {d : X → Line} {e : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => Numerals.move (a x) (b x) (c x) (d x) (e x)) := by
  simp only [Numerals.move]
  assemble_words

def Rep.Numerals_stepPart {a : X → E} {b : X → E} {c : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Numerals.stepPart (a x) (b x) (c x)) := by
  simp only [Numerals.stepPart]
  assemble_words

def Rep.Numerals_positive {p : X → Gauge} {a : X → E} {b : X → Br} (hp : Rep u p)
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => positive (p x) (a x) (b x)) := by
  unfold positive
  apply Rep.ifBit
  all_goals assemble_words

def Rep.Numerals_negative {p : X → Gauge} {a : X → E} {b : X → Br} (hp : Rep u p)
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => negative (p x) (a x) (b x)) := by
  unfold negative
  apply Rep.ifBit
  all_goals assemble_words
def Rep.Numerals_closedMove {a : X → Gauge} {b : X → E} {c : X → E} {d : X → Line} {e : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => Numerals.closedMove (a x) (b x) (c x) (d x) (e x)) := by
  simp only [Numerals.closedMove]
  assemble_words

def Rep.Numerals_invTree {a : X → Gauge} {b : X → Br}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Numerals.invTree (a x) (b x)) := by
  simp only [Numerals.invTree]
  assemble_words

#print axioms inv_ok
#print axioms Rep.Numerals_invTree

end StockSponsor.Static
