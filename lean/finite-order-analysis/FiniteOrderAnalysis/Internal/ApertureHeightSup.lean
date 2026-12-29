import FiniteOrderAnalysis.Internal.ApertureHeightCalibration
import FiniteOrderAnalysis.Internal.ApertureTierProofOmega

/-! The first two dimensions are *external indices*. Flatten their root
choices to compare ordinal suprema, not suprema of successors. -/
namespace Aperture.Graded
open Tree

theorem moreMoves {P W : Type} {R : Rules P W} {t} (h : Stops R t)
    (keep : Op P W → Bool) :
    branch keep t (accessible h) ≼ branch (fun _ => true) t (accessible h) := by
  induction h with
  | blocked => generalize accessible (Stops.blocked (R := R)) = a; cases a; trivial
  | done x => generalize accessible (Stops.done (R := R) x) = a; cases a; trivial
  | @next x k op all ih =>
    rw [unfoldBranch,unfoldBranch (fun _ => true)]
    simp only [ite_true]
    split
    · exact fun a => ⟨a,ih a⟩
    · exact Tree.trans (ih 0) (child (fun a => branch (fun _ => true) _ (accessible (all a))) 0)

theorem fullBound (g d : Nat) (full : Bool) : cap g d full ≼ cap g d true :=
  moreMoves (clockStops g d) (fun op => full || prompt op)

theorem prompts (g d : Nat) (full : Bool) : cap g d false ≼ cap g d full := by
  cases full
  · exact Tree.refl _
  · exact fullBound _ _ _

theorem nonzero (g : Nat) (full : Bool) : cap g 0 full ≠ .leaf := by
  unfold cap
  change branch (fun op => full || prompt op) (.run .dot [.launch])
    (accessible (clockStops g 0)) ≠ Tree.leaf
  rw [unfoldBranch]
  cases full <;> simp [prompt]
end Aperture.Graded

namespace Aperture.Levels
open Tree Bridge Descent Tier.Source

noncomputable def level (k : Nat) (full : Bool) :=
  sup fun d => Graded.cap (k-2) d full

theorem levelSpec (k : Nat) (full : Bool) (u : Tree Nat) :
    level k full ≼ u ↔ ∀ d, Graded.cap (k-2) d full ≼ u :=
  ⟨fun h d => Tree.trans (member (fun n => Graded.cap (k-2) n full) d) h,least (f := fun n => Graded.cap (k-2) n full) (Graded.nonzero _ full)⟩

/-- Standard mathematical side conditions for the ordinal, not additional
inputs to the compiler. The strictness tests do not presume well-foundedness. -/
structure Present (k : Nat) extends Target.Input k where
  binary : ∀ y x, test code y x = 0 ∨ test code y x = 1
  irreflexive : ∀ x, test code x x ≠ 1
  transitive : ∀ {x y z}, test code x y = 1 → test code y z = 1 → test code x z = 1
  linear : ∀ x y, x = y ∨ test code x y = 1 ∨ test code y x = 1

variable {k : Nat}

def order (i : Present k) : Order :=
  ⟨fun y x => test i.code y x = 1,
    fun y x => inferInstanceAs (Decidable (test i.code y x = 1)),
    i.irreflexive,i.transitive,i.linear,Target.wellFounded i.toInput⟩

def Represents (p : PR 2) (E : Order) :=
  ∀ y x, test p y x = if E.lt y x then 1 else 0

theorem character {p E} (h : Represents p E) (x y) : test p x y = 1 ↔ E.lt x y := by
  rw [h]
  split <;> simp_all

theorem represents (i : Present k) : Represents i.code (order i) := by
  intro y x
  change test i.code y x = if test i.code y x = 1 then 1 else 0
  rcases i.binary y x with e|e <;> simp [e]

def present (i : Target.Input k) (E : Order) (h : Represents i.code E) : Present k where
  toInput := i
  binary y x := by rw [h]; split <;> simp
  irreflexive x hx := E.irrefl x ((character h x x).mp hx)
  transitive a b := (character h _ _).mpr (E.trans ((character h _ _).mp a) ((character h _ _).mp b))
  linear x y := by rw [character h,character h]; exact E.total _ _

theorem presentOrder (i : Target.Input k) (E : Order) (h : Represents i.code E) :
    order (present i E h) = E := orderExt (character h)

end Aperture.Levels
