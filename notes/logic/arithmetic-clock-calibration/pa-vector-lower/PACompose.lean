import PACarrier
import PAPlaneChart
/-! Concrete iterative proof data. The old *guarded formula itself* is
wired to the axis, not a formula only equivalent on the standard model. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib

namespace Remap
open Aperture.Bridge Code

def sorted : F → Bool
  | .all x u => (2 ≤ x) && sorted u
  | .no u => sorted u
  | .arr u v => sorted u && sorted v
  | _ => true

theorem chartSorted (p : PA.Form) : above 2 (shift p) := by
  induction p with
  | all i p e => exact ⟨by omega,e⟩
  | imp _ _ a b => exact ⟨a,b⟩
  | neg _ a => exact a
  | _ => trivial

theorem keepSorted (A : Ports) (h : ∀ j, above 2 (A.rel j))
    (p : F) (g : sorted p) : above 2 (forget (p.read A)) := by
  induction p with
  | all y a i => simp [sorted] at g; exact ⟨g.1,i g.2⟩
  | arr _ _ a b => simp [sorted] at g; exact ⟨a g.1,b g.2⟩
  | no _ a => exact a g
  | pin j t u v =>
    rw [F.read,forget_lift,base]; split
    · trivial
    simp [above,Port,PA.Form.and,PA.Form.ex,h]
  | _ => trivial

structure Record where
  r : PR 2
  law : Linear r
  e : PA.Form
  named : Clean e
  lifted : above 2 e
  agree : ∀ ρ : Env, e.holds ρ ↔ Old r (ρ 0) (ρ 1)
  proof : Cert (TI e)

namespace Record

def slack (x : Record) : Nat :=
  let a := chart x.r false
  67 + max (scope (box a 20)) (scope (box a 21))

theorem spare (x : Record) : 66 < x.slack := Nat.le_add_right _ _

def portsAt (x : Record) : Ports :=
  adapter x.r (peg x.slack x.e) (pegClean _ x.named) (pegSafe x.lifted x.spare)

theorem feeds (x : Record) : Ready x.portsAt x.slack x.e where
  lo := x.spare
  mem := x.lifted
  free := x.named
  room := by
    change scope (box (chart x.r false) 20) ≤ 67+max _ _
    exact Nat.le_trans (Nat.le_max_left ..) (Nat.le_add_left ..)
  next := by
    change scope (box (chart x.r false) 21) ≤ 67+max _ _
    exact Nat.le_trans (Nat.le_max_right ..) (Nat.le_add_left ..)
  tap _ := rfl

theorem guard (x : Record) : above 2 (edge x.portsAt) := by
  apply keepSorted _ _ _ (by decide)
  intro j
  cases j
  · have h (p : PA.Form) (e : above (x.slack+2) p) : above 2 p := by
      induction p with
      | all _ _ i => exact ⟨Nat.le_trans (Nat.le_add_left ..) e.1,i e.2⟩
      | imp _ _ i j => exact ⟨i e.1,j e.2⟩
      | neg _ i => exact i e
      | _ => trivial
    exact h _ (highWire x.slack 64 65 x.lifted)
  · exact chartSorted (eval3 (ports x.r .before))
  · exact chartSorted (eval3 (ports x.r .cone))
  · exact chartSorted (eval3 (ports x.r .coeff))

def next (x : Record) : Record where
  r := liftOrder x.r
  law := ordered x.law
  e := edge x.portsAt
  named := adapterClosed _ _ _ _
  lifted := x.guard
  agree := adapterTruth _ _ _ _ x.law (fun ρ =>
    (pegEval x.spare ρ x.e).trans (x.agree _))
  proof := up x.feeds x.proof

def start : Record where
  r := natLT
  law := ltLinear
  e := Ordinary.natural
  named := by intro i h;simpa [Ordinary.natural,Ordinary.x,Ordinary.y,PA.Form.freeVars,Term.vars] using h
  lifted := trivial
  agree := fun ρ => (runNat (ρ 0) (ρ 1)).symm
  proof := Ordinary.proof

end Record
#print axioms Record.next
end Remap
end PALogic.Spec.PA.Unary.Fib
