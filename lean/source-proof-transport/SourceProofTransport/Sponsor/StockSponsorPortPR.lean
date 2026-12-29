import PaidScripts.Graph.Numeric

/-!
**Search terms** · primitive recursive query recognition | replay state |
physical opcode | issued graph permission | exact successor state

Strengthen Graded.Code.legalLoop from a bit to the entire residual
machine. A valid history may end at a nonquery or even at a blocked state.
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Graph

open Aperture hiding State Box Op clock step start wrap clockLabel Trace
open Aperture.KB (Word pack unpack before valid earlier)
open Aperture.Graded (State Box Op clock step start wrap clockLabel Trace capOmega)
open Aperture.Graded.Wide (literalOrder)

variable {g d : Nat} {h : Word}

open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (E unary one two left right hd tl inc pred constant pair
  chooseZero eqIf iterate loop runOne runTwo runPair runInc runIterate loopStep frozen)
open Aperture.Graded.Wide (literal literalSpec)

namespace Numeric

open Aperture.Code (advance runAdvance)
open Aperture.Graded.Code (state stack instr)
open Aperture.Graded.Wide.Dynamic (kernel transition)

def reached (g d : Nat) : Option GState → Nat
  | none => 0
  | some s => encode (encode g d) (state s) + 1

theorem replay (g d k : Nat) (w : Word) (le : pack w ≤ k) (s : GState) :
    (decode (loop (unary (advance kernel)) k
      (encode (pack w) (reached g d (some s))))).2 = reached g d (follow g d s w) := by
  have failed (u i : Nat) :
      (decode (loop (unary (advance kernel)) i (encode u 0))).2 = 0 := by
    rw [frozen (show unary (advance kernel) (encode u 0) = _ by simp [runAdvance]),decoded]
  let T := transition g d
  induction w generalizing k s with
  | nil =>
    rw [pack,frozen (show unary (advance kernel) (encode 0 (reached g d (some s))) =
      encode 0 (reached g d (some s)) by simp [runAdvance]),decoded]
    rfl
  | cons a w ih =>
    cases k with
    | zero => simp [pack] at le
    | succ k =>
      rw [loopStep,runAdvance,pack]
      simp only [reached,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,decoded]
      change (decode (loop (unary (advance kernel)) k
        (encode (pack w) (test T.code (T.state s) a)))).2 = _
      cases s with
      | blocked => rw [T.blocked,failed]; rfl
      | run x ks =>
        cases ks with
        | nil => rw [T.done,failed]; rfl
        | cons op ks =>
          rw [T.move,follow]
          exact ih k (by rw [pack,Batch.encode] at le; omega) _

/-- Grade, width, and physical digits all come from the literal code. -/
def residual : E :=
  let q : E := .proj 0
  let g := left q
  let v := right q
  let w := tl v
  chooseZero v .zero (right (two (iterate (advance kernel)) w
    (pair w (inc (pair (pair g (hd v)) (constant Graded.Code.initial))))))

theorem residual_exact (g d : Nat) (w : Word) :
    unary residual (index g d w) = reached g d (follow g d start w) := by
  simp only [residual,index,pack,clock_code,runIterate]
  exact replay _ _ _ _ (Nat.le_refl _) _

def queryBit : E :=
  let z := residual
  let k := right (right (one pred z))
  chooseZero z .zero (chooseZero k .zero
    (eqIf (left (hd k)) (constant 10) (constant 1) .zero))

theorem query_exact (g d : Nat) (w : Word) :
    unary queryBit (index g d w) = 1 ↔ Nonempty (Port g d w) := by
  constructor
  · intro bit
    cases hit : follow g d start w with
    | none => simp only [queryBit,clock_code,residual_exact,hit,reached] at bit; contradiction
    | some s =>
      cases s with
      | blocked =>
        simp only [queryBit,clock_code,residual_exact,hit,reached,state,decode] at bit
        contradiction
      | run x k =>
        cases k with
        | nil =>
          simp only [queryBit,clock_code,residual_exact,hit,reached,state,stack,List.map_nil,pack] at bit
          contradiction
        | cons op k =>
          cases op <;>
            simp (config := { decide := true }) only
              [queryBit,clock_code,residual_exact,hit,reached,state] at bit <;> try contradiction
          exact ⟨⟨x,_,k,hit⟩⟩
  · rintro ⟨p⟩
    simp only [queryBit,clock_code,residual_exact,p.hit,reached,state]

/-- Total recognition on all natural codes, including a selector with
no width and words which go beyond a stopped state. -/
theorem recognizable (i : Nat) :
    unary queryBit i = 1 ↔ ∃ g d w, i = index g d w ∧ Nonempty (Port g d w) := by
  constructor
  · intro e
    have p := KB.pack_unpack (i+1)
    cases eq : unpack (i+1) with
    | nil => rw [eq,pack] at p; contradiction
    | cons g v =>
      rw [eq,pack] at p
      cases v with
      | nil =>
        rw [pack] at p
        have id := Nat.succ.inj p
        rw [← id] at e
        simp only [queryBit,clock_code,residual] at e
        contradiction
      | cons d w =>
        have id : i = index g d w := (Nat.succ.inj p).symm
        exact ⟨g,d,w,id,(query_exact _ _ _).mp (id ▸ e)⟩
  · rintro ⟨g,d,w,rfl,u⟩
    exact (query_exact _ _ _).mpr u

theorem deliver (p : Port g d h) (n : Nat) :
    unary residual (test answer (index g d h) n) = reached g d (some (p.resume n)) := by
  rw [answer_exact,residual_exact,p.advance]

#print axioms recognizable
#print axioms deliver

end Numeric

end StockSponsor.Graph
