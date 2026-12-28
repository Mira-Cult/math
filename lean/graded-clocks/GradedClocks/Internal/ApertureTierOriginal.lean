import GradedClocks.Internal.ApertureTwoColour
import GradedClocks.Internal.ApertureTierFThree

/-! Bound a graded program using the original Boolean clock.
This transports the deployment trace, not just a comparison of launch
heights. Only specialization grades are constrained. -/
namespace Aperture.Tier
open Aperture.Descent (Stream reads)
open Factor (program used)
variable {m : Pure.T} {d : Nat}

theorem lowFunding (D : Deriv [] m .ground) (grade : used D ≤ 1) (le : guardFor D ≤ d) :
    let ok := admits D le
    let t := Graded.Raw.runTree (program D) ok false
    Graded.Clean (Graded.Raw.rules (Graded.Raw.annotate (program D) ok)) Graded.start ∧
      Pure.Sees m t ∧ (∀ u, Pure.Sees m u ↔ u = t) ∧
      Tree.Below t (cap d false) ∧
      Tree.Below (Graded.Raw.runTree (program D) ok true) (cap d true) := by
  obtain ⟨clean,obs,unique,vis,full⟩ := bounded D grade le
  exact ⟨clean,obs,unique,Tree.trans vis (TwoColour.caps d false).2,
    Tree.trans full (TwoColour.caps d true).2⟩

theorem lowTrace (D : Deriv [] m .ground) (grade : used D ≤ 1) (le : guardFor D ≤ d)
    (g : Stream) :
    let ok := admits D le
    let t := Graded.Raw.runTree (program D) ok false
    let body := Graded.Raw.annotate (program D) ok
    Pure.Sees m t ∧
    ∃ (x : Graded.Raw.Value (used D) d) (y : V) (es xs : List Event),
      Graded.Trace (Graded.Raw.rules body) Graded.Raw.sourceLabel Graded.start es (.run x []) ∧
      Graded.Delivered d x ∧
      Trace (clock d) clockLabel start xs (.run y []) ∧
      atom (wrap d y) = some (false,0,.endMark) ∧
      Graded.Raw.erase x = TwoColour.box y ∧
      xs.map Event.external = es ∧ xs.length = es.length ∧
      es.flatMap Event.answers = Graded.prefixOf (reads t g) g ∧
      xs.flatMap Event.answers = Graded.prefixOf (reads t g) g := by
  intro ok t body
  obtain ⟨seen,x,es,ys,raw,del,clk,mark,ev,len,p,q⟩ := everyDelivery D grade le g
  obtain ⟨y,xs,er,clockRun,atomDone,events,size,answers⟩ := TwoColour.terminal clk mark
  exact ⟨seen,x,y,es,xs,raw,del,clockRun,atomDone,er,events.trans ev,size.trans len,p,
    answers.trans q⟩

namespace F3

theorem originalClock (D : Pure.Deriv [] m .ground) :
    let d := 32 * (Syntax.H D.rows + 1)
    let e := convert D
    let ok := admits e (original D)
    let tree := Graded.Raw.runTree (program e) ok false
    Graded.Clean (Graded.Raw.rules (Graded.Raw.annotate (program e) ok)) Graded.start ∧
      Pure.Sees m tree ∧ (∀ u, Pure.Sees m u ↔ u = tree) ∧
      Tree.Below tree (cap d false) ∧
      Tree.Below (Graded.Raw.runTree (program e) ok true) (cap d true) :=
  lowFunding (convert D) (F3.used D) (original D)

/-- One Boolean launch for the entire annotated F₃ family, before picking a term. -/
theorem originalFamily (H : Nat) (D : Pure.Deriv [] m .ground) (h : Syntax.H D.rows ≤ H) :
    let d := 30 * H + 6
    let e := convert D
    let ok := admits e (Nat.le_trans (guard D) (Nat.add_le_add_right (Nat.mul_le_mul_left 30 h) 6))
    let tree := Graded.Raw.runTree (program e) ok false
    Graded.Clean (Graded.Raw.rules (Graded.Raw.annotate (program e) ok)) Graded.start ∧
      Pure.Sees m tree ∧ (∀ u, Pure.Sees m u ↔ u = tree) ∧
      Tree.Below tree (cap d false) ∧
      Tree.Below (Graded.Raw.runTree (program e) ok true) (cap d true) :=
  lowFunding (convert D) (F3.used D) (Nat.le_trans (guard D) (Nat.add_le_add_right
    (Nat.mul_le_mul_left 30 h) 6))

theorem originalDelivery (D : Pure.Deriv [] m .ground) (g : Stream) :
    let d := 32 * (Syntax.H D.rows + 1)
    let e := convert D
    let ok := admits e (original D)
    let tree := Graded.Raw.runTree (program e) ok false
    let body := Graded.Raw.annotate (program e) ok
    Pure.Sees m tree ∧
    ∃ (x : Graded.Raw.Value (Factor.used e) d) (y : V) (es xs : List Event),
      Graded.Trace (Graded.Raw.rules body) Graded.Raw.sourceLabel Graded.start es (.run x []) ∧
      Graded.Delivered d x ∧
      Trace (clock d) clockLabel start xs (.run y []) ∧
      atom (wrap d y) = some (false,0,.endMark) ∧
      Graded.Raw.erase x = TwoColour.box y ∧
      xs.map Event.external = es ∧ xs.length = es.length ∧
      es.flatMap Event.answers = Graded.prefixOf (reads tree g) g ∧
      xs.flatMap Event.answers = Graded.prefixOf (reads tree g) g :=
  lowTrace (convert D) (F3.used D) (original D) g

end F3
end Aperture.Tier
