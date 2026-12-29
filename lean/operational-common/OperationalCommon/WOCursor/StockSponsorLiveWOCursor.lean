import OperationalCommon.WOWitness.StockSponsorLiveWOWitness


/-!
**Search terms** · live source cut occurrence, physical cursor, two graph
slots, totality instance, dropping only the old entry. No predicate test
or relation evaluator in the cursor transition.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Names (numeral)
open Tier.Source

variable {k : Nat}

inductive Cursor where
  | start
  | first (x : Nat)
  | edge (n x y : Nat)
  deriving DecidableEq, Repr

namespace Cursor

def goal (p : PR 2) : Cursor → Z3Source.Seq
  | .start => ⟨[packet],[output p]⟩
  | .first x => ⟨[entry 0 x,packet],[output p]⟩
  | .edge n x y => ⟨point n x y,[output p]⟩

def keep : Cursor → List Fm
  | .start => []
  | .first x => [entry 0 x]
  | .edge n _ y => [entry (n+1) y]

def index : Cursor → Nat
  | .start => 0
  | .first _ => 1
  | .edge n _ _ => n+2

def read : Cursor → Nat → Cursor
  | .start, x => .first x
  | .first x, y => .edge 0 x y
  | .edge n _ y, z => .edge (n+1) y z

def More (p : PR 2) : Cursor → Prop
  | .start | .first _ => True
  | .edge _ x y => test p y x = 1

def side (p : PR 2) (c : Cursor) : Z3Source.Seq := ⟨packet :: c.keep,[output p]⟩

/-- Exactly the ordered premise after consuming the answer. -/
theorem reply (p : PR 2) (c : Cursor) (y : Nat) :
    goal p (c.read y) = ⟨entry c.index y :: packet :: c.keep,[output p]⟩ := by
  cases c <;> rfl

theorem position (c : Cursor) (y : Nat) : (c.read y).index = c.index+1 := by cases c <;> rfl

theorem sideOK (g : 2 ≤ k) (p : PR 2) (c : Cursor) : (side p c).wf (context k) = true := by
  have a := scope g p
  cases c <;> simp only [side,keep,Seq.wf,List.all_cons,List.all_nil,a.1,a.2,entryOK g,Bool.and_self]

def retain (i : Target.Input k) : Cursor → Pf
  | .start => knot i
  | .first x => .unfocusL 1 (.wkL (entry 0 x) (knot i))
  | .edge n _ y => .unfocusL 1 (.wkL (entry (n+1) y) (knot i))

theorem retainOK (g : 2 ≤ k) (i : Target.Input k) (c : Cursor) :
    infer (context k) (retain i c) = some (side i.code c) := by
  cases c <;> simp only [side,keep,retain,infer,knotOK g,entryOK g,↓reduceIte,insertAt?,
    Option.map_some]

def trim : Cursor → Pf → Pf
  | .start, p => p
  | .first _, p => .unfocusL 1 p
  | .edge n x _, p => .unfocusL 2 (.wkL (entry n x) (.unfocusL 1 p))

theorem trimOK (g : 2 ≤ k) (p : PR 2) (c : Cursor) {q : Pf}
    (h : infer (context k) q = some (side p c)) :
    infer (context k) (c.trim q) = some (goal p c) := by
  unfold side at h
  cases c <;> simp only [keep] at * <;>
    simp only [trim,infer,entryOK g,h,insertAt?,Option.map_some,↓reduceIte,goal,point]

def pending (i : Target.Input k) (c : Cursor) : Pf := c.trim (retain i c)

theorem pendingOK (g : 2 ≤ k) (i : Target.Input k) (c : Cursor) :
    infer (context k) (pending i c) = some (goal i.code c) :=
  trimOK g _ _ (retainOK g i c)

/-- Actual open body of the left numerical existential after totality
is applied to j. -/
def cell (j : Nat) : Fm := Bridge.graph ((numeral j).lift 0) (.var 0)

theorem instanceAt (j : Nat) :
    graphBody.subst .nat 0 (.num (numeral j)) = .ex .nat (cell j) := rfl

theorem instantiateAt (j x : Nat) : (cell j).subst .nat 0 (.num (numeral x)) = entry j x :=
  congrArg (fun u => Bridge.graph u (numeral x)) (Names.strip (numeral j) (numeral x))

theorem parts (g : 2 ≤ k) :
    graphBody.wf ((context k).push .nat) = true ∧ unique.wf (context k) = true := by
  have a := packetOK g
  change (((context k).allows .nat && graphBody.wf ((context k).push .nat)) &&
    unique.wf (context k)) = true at a
  rw [Bool.and_eq_true,Bool.and_eq_true] at a
  exact ⟨a.1.2,a.2⟩

theorem cellOK (g : 2 ≤ k) (j : Nat) :
    (Fm.ex .nat (cell j)).wf (context k) = true :=
  Z3Source.Diagram.sub_fm (parts g).1 (natOK g) (witnessOK g j) (Nat.zero_le _)

def hole (p : PR 2) (c : Cursor) : Z3Source.Seq :=
  ⟨.ex .nat (cell c.index) :: packet :: c.keep,[output p]⟩

def request (c : Cursor) (q : Pf) : Pf :=
  c.trim (.ctrL (.andL1 unique (.allL .nat graphBody (.num (numeral c.index)) q)))

theorem requestOK (g : 2 ≤ k) (p : PR 2) (c : Cursor) {q : Pf}
    (h : infer (context k) q = some (hole p c)) :
    infer (context k) (c.request q) = some (goal p c) := by
  apply trimOK g
  have a := parts g
  simp only [infer,h,a.1,a.2,hole,natOK g,witnessOK g,instanceAt,side,packet,
    Bool.and_self,↓reduceIte]

/-- A finite cut-containing suspension for the open port, available
without the next number. -/
def suspend (i : Target.Input k) (c : Cursor) : Pf :=
  .wkL (.ex .nat (cell c.index)) (retain i c)

theorem suspendOK (g : 2 ≤ k) (i : Target.Input k) (c : Cursor) :
    infer (context k) (suspend i c) = some (hole i.code c) := by
  simp only [suspend,infer,retainOK g,side,hole,cellOK g,↓reduceIte]

end Cursor

end StockSponsor.Live.WOEditor
