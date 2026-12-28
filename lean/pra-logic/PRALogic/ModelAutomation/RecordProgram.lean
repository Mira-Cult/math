import PRALogic.ModelAutomation

/-! A field-list description generates a literal PR word constructor and all
its exact model-value and field projection equations. The particular code
combinators must carry three local model equations, checked once, not supplied
again for every tag and arity. -/
namespace PRALogic.ModelAutomation
open Aperture.Bridge Aperture.PRA

structure RecordProgram (n : Nat) where
  nil : PR n
  cons : PR n → PR n → PR n
  field : PR n → Nat → PR n

namespace RecordProgram
variable {n : Nat}

def build (p : RecordProgram n) : List (PR n) → PR n
  | [] => p.nil
  | x::xs => p.cons x (p.build xs)

/-- Exact interface to this particular actual PR encoding and lookup, for
this model. There is no model equality assumed for arbitrary code. -/
structure Exact {M : Type} [Ops M] (p : RecordProgram n) (c : RecordCodec M) : Prop where
  nilEq : ∀ v : Fin n → M, eval p.nil v = c.nil
  consEq : ∀ x w (v : Fin n → M), eval (p.cons x w) v = c.cons (eval x v) (eval w v)
  fieldEq : ∀ w i (v : Fin n → M), eval (p.field w i) v = c.field (eval w v) i

variable {M : Type} [Ops M] {p : RecordProgram n} {c : RecordCodec M}

/-- Compile and read back every field in a described finite record. -/
theorem readback (h : Exact p c) (fields : List (PR n)) (v : Fin n → M) :
    eval (p.build fields) v = c.pack (fields.map (fun f => eval f v)) := by
  induction fields with
  | nil => exact h.nilEq _
  | cons f fs ih => rw [build, h.consEq, ih, List.map_cons, RecordCodec.pack]

/-- One theorem supplies every legal numerical field projection, using the
actual chosen `field` PR constructor rather than an external function. -/
theorem allFields (h : Exact p c) (fields : List (PR n)) (v : Fin n → M)
    (i : Fin fields.length) : eval (p.field (p.build fields) i.val) v = eval (fields.get i) v := by
  rw [h.fieldEq, readback h]
  have e := c.fieldAt (fields.map (fun f => eval f v))
    ⟨i.val, by simpa only [List.length_map] using i.isLt⟩
  exact e.trans (by simp)

/-- The tag is simply the first actual code field. No per-tag or per-arity
model lemmas are generated as axioms; both equations are theorem instances. -/
def node (p : RecordProgram n) (tag : PR n) (fields : List (PR n)) := p.build (tag::fields)

theorem nodeReadback (h : Exact p c) (tag : PR n) (fields : List (PR n)) (v : Fin n → M) :
    eval (p.node tag fields) v = c.node (eval tag v) (fields.map (fun f => eval f v)) :=
  readback h _ _

theorem tagReadback (h : Exact p c) (tag : PR n) (fields : List (PR n)) (v : Fin n → M) :
    eval (p.field (p.node tag fields) 0) v = eval tag v := allFields h (tag::fields) v 0

theorem payloadReadback (h : Exact p c) (tag : PR n) (fields : List (PR n))
    (v : Fin n → M) (i : Fin fields.length) :
    eval (p.field (p.node tag fields) (i.val+1)) v = eval (fields.get i) v :=
  allFields h (tag::fields) v i.succ

end RecordProgram
end PRALogic.ModelAutomation
