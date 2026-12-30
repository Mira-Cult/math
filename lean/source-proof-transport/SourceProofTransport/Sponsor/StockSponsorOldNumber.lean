import SourceProofTransport.Sponsor.StockSponsorMoves
/-!
**Search terms** · old Number guard | both tester obligations |
current induction bracket | positive member continuation |
same historical linked variable

Compute both recursive launch sites before asking for either proof.
The rebuilt proof keeps the entire passive invariant and the original
arithmetic equality line, including its orientation.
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


def indAt (p : Gauge) (C : Br) :=
  let a := E.p 0 (bound (neg (stepBody p.witness)::C))
  a

def startAt (p : Gauge) (C : Br) := negative p .zero (neg (.ap p.witness .zero) :: C)

def stepAt (p : Gauge) (C : Br) : Piece :=
  let w := p.witness
  let A := neg (stepBody w) :: C
  let a := indAt p C
  let aa := E.ap w a
  let bb := E.ap w (.succ a)
  let F := rightF aa bb (neg (E.arr aa bb) :: A)
  let T := positive p a F
  stitch T (negative p (.succ a) T.2)

def indTree (p : Gauge) (C : Br) (l r : Piece) : Tree :=
  let w := p.witness
  let z := E.ap w .zero
  let a := indAt p C
  let aa := E.ap w a
  let bb := E.ap w (.succ a)
  let n := bound (neg (stepBody w)::C)
  let at0 := plugTree (startAt p C) (plugTree l (p.endTree .zero))
  let atS := plugTree (stepAt p C) (plugTree r (p.endTree (.succ a)))
  .andF z (stepBody w) at0 (.fresh 0 (stepRaw w) n (impF aa bb atS))

def Works (p : Piece) (fn : Finish → Tree) := ∀ f, plug p f = fn f

theorem ind_ok (p : Gauge) (C : Br) {l r : Piece}
    (hl : Works l (p.tester.start (startAt p C).2))
    (hr : Works r (p.tester.step (indAt p C) (stepAt p C).2)) :
    indTree p C l r = indBranch p.tester C := by
  have zero : plugTree (startAt p C) (plugTree l (p.endTree .zero)) =
      enterF p.tester .zero (neg (.ap p.witness .zero)::C) (fun D =>
        p.tester.start D (fun _ => finishTest p.tester .zero)) := by
    rw [end_ok]
    change plugTree _ (plug l (fun _ => _)) = _
    rw [hl]
    exact negative_ok p .zero _ (fun D => p.tester.start D (fun _ => finishTest p.tester .zero))
  let a := indAt p C
  let F := rightF (.ap p.witness a) (.ap p.witness (.succ a))
    (neg (E.arr (.ap p.witness a) (.ap p.witness (.succ a))) :: neg (stepBody p.witness)::C)
  have step : plugTree (stepAt p C) (plugTree r (p.endTree (.succ a))) =
      enterT p.tester a F (fun D => enterF p.tester (.succ a) D (fun G =>
        p.tester.step a G (fun _ => finishTest p.tester (.succ a)))) := by
    rw [end_ok]
    change plugTree _ (plug r (fun _ => _)) = _
    rw [hr]
    change plug (followed (positive p a F) (negative p (.succ a)))
      (fun G => p.tester.step a G (fun _ => finishTest p.tester (.succ a))) = _
    simp only [followed_ok,positive_ok,negative_ok]
  unfold a at step
  simp only [indTree,zero,step]
  simp only [F,a,indAt,indBranch,witness_ok]

def guardAt (p : Gauge) (x : E) (C : Br) :=
  let w := p.witness
  let g := E.conj (E.invariant w) (E.induct w)
  let a := E.ap w x
  leftT g a (pos (E.arr g a)::C)

def oldAt (p : Gauge) (x : E) (C : Br) :=
  neg (E.induct p.witness)::guardAt p x C

def oldPart (p : Gauge) (x : E) (C : Br) (l r : Piece) : Piece :=
  let w := p.witness
  let i := E.invariant w
  let j := E.induct w
  let g := E.conj i j
  let a := E.ap w x
  let F := pos (E.arr g a) :: C
  let proof := Tree.andF i j (invTree p (neg i::guardAt p x C)) (indTree p (oldAt p x C) l r)
  let T := positive p x (rightT g a F)
  (.allT 1 (testBody x) w :: .notT (.conj g (.neg a)) :: .andF g (.neg a) proof ::
    .notF a :: T.1,T.2)

def linkedPart (p : Gauge) (x y : E) (d : Line) (C : Br) (l r : Piece) :=
  let s := oldPart p x C l r
  if x = y then s else stitch s (move p x y d s.2)

theorem old_ok (p : Gauge) (x : E) (C : Br) {l r : Piece}
    (hl : Works l (p.tester.start (startAt p (oldAt p x C)).2))
    (hr : Works r (p.tester.step (indAt p (oldAt p x C)) (stepAt p (oldAt p x C)).2))
    (f : Finish) :
    plug (oldPart p x C l r) f = fromOldNumber x p.tester C f := by
  let w := p.witness
  let g := E.conj (E.invariant w) (E.induct w)
  let a := E.ap w x
  let F := pos (E.arr g a)::C
  change Tree.allT 1 (testBody x) w
    (impT g a (.andF _ _ (invTree ..) (indTree p (oldAt p x C) l r))
      (plug (positive p x (rightT g a F)) f)) = _
  rw [ind_ok _ _ hl hr,inv_ok,positive_ok]
  simp only [oldAt,guardAt,F,g,a,w,witness_ok,fromOldNumber,guardBranch]

theorem linked_ok (p : Gauge) (x y : E) (d : Line) (C : Br) {l r : Piece}
    (hl : Works l (p.tester.start (startAt p (oldAt p x C)).2))
    (hr : Works r (p.tester.step (indAt p (oldAt p x C)) (stepAt p (oldAt p x C)).2)) :
    Works (linkedPart p x y d C l r) ((Term.old x y d).program p.tester C) := by
  intro f
  simp only [linkedPart,Term.program]
  split
  · exact old_ok p x C hl hr f
  · change plug (followed (oldPart p x C l r) (move p x y d)) f = _
    simp only [followed_ok,move_ok,old_ok p x C hl hr]

end Numerals
open Numerals

def Rep.Numerals_indAt {a : X → Gauge} {b : X → Br}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Numerals.indAt (a x) (b x)) := by
  simp only [Numerals.indAt]
  assemble_words

def Rep.Numerals_startAt {a : X → Gauge} {b : X → Br}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Numerals.startAt (a x) (b x)) := by
  simp only [Numerals.startAt]
  assemble_words

def Rep.Numerals_stepAt {a : X → Gauge} {b : X → Br}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Numerals.stepAt (a x) (b x)) := by
  simp only [Numerals.stepAt]
  assemble_words

def Rep.Numerals_indTree {a : X → Gauge} {b : X → Br} {c : X → Piece} {d : X → Piece}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Numerals.indTree (a x) (b x) (c x) (d x)) := by
  simp only [Numerals.indTree]
  assemble_words

def Rep.Numerals_guardAt {a : X → Gauge} {b : X → E} {c : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Numerals.guardAt (a x) (b x) (c x)) := by
  simp only [Numerals.guardAt]
  assemble_words

def Rep.Numerals_oldAt {a : X → Gauge} {b : X → E} {c : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Numerals.oldAt (a x) (b x) (c x)) := by
  simp only [Numerals.oldAt]
  assemble_words

def Rep.Numerals_oldPart {a : X → Gauge} {b : X → E} {c : X → Br} {d : X → Piece} {e : X → Piece}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => Numerals.oldPart (a x) (b x) (c x) (d x) (e x)) := by
  simp only [Numerals.oldPart]
  assemble_words


def Rep.Numerals_linkedPart {p : X → Gauge} {x y : X → E} {d : X → Line} {c : X → Br}
    {l r : X → Piece} (hp : Rep u p) (hx : Rep u x) (hy : Rep u y) (hd : Rep u d)
    (hc : Rep u c) (hl : Rep u l) (hr : Rep u r) :
    Rep u (fun i => linkedPart (p i) (x i) (y i) (d i) (c i) (l i) (r i)) := by
  simp only [linkedPart]
  apply Rep.ifE
  all_goals assemble_words

#print axioms linked_ok
#print axioms Rep.Numerals_linkedPart

end StockSponsor.Static
