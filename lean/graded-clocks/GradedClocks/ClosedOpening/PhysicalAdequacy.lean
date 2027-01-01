import GradedClocks.Realization.ParametricBuild
import GradedClocks.ClosedOpening.StaticModeRuntime

namespace Aperture.Graded.Port
open Aperture.Graded Aperture.Graded.Raw
open Aperture.Graded.ParametricRealize
set_option autoImplicit false

/-- Actual decorated physical edge witness. A private step chooses one
of the board's admitted numerical digits; an ask uses its literal
reply. The query tree retains exactly the paid branches. -/
inductive BoardShows (n d : Nat) : Position → Tree Nat → Prop where
  | done {x} : BoardShows n d (.run x []) .leaf
  | privateStep {x k op a s t} :
      ParametricRealize.visible op=false → next n d a (.run x (op::k))=some s →
      BoardShows n d s t → BoardShows n d (.run x (op::k)) t
  | ask {x k f u} (s : Nat→Position) :
      (∀ a, next n d a (.run x (.ask f::k))=some (s a)) →
      (∀ a, BoardShows n d (s a) (u a)) →
      BoardShows n d (.run x (.ask f::k)) (.node u)

variable {n d p : Nat}
theorem projectedVisible (op : StaticFrame n d) :
    ParametricRealize.visible ((projectStatic n d).frame op)=ParametricRealize.visible op := by
  cases op <;> rfl

theorem actualFromStatic (root : Static n d (Plan.initial p))
    {s : StaticState n d} {t : Tree Nat}
    (h : Shows (staticModeRuntime root).toRuntime s t) :
    BoardShows n d ((projectStatic n d).state s) t := by
  induction h with
  | done=>exact .done
  | @privateStep x k op t hidden _ ih=>
    exact .privateStep ((projectedVisible op).trans hidden) (strategyStep root 0 x k op) ih
  | @ask x k f u hs ih=>
    exact .ask _ (fun a=>strategyStep root a x k (.ask f)) ih

/-- Actual accepted grade-zero decorated plans realize the complete
query tree of the original typed pure term. The matching hypothesis
is finite structural equality of two mode-annotated syntax trees;
the actual runtime pool alignment follows from the selector receipts
through lambda, opening, feed, guards, Seal and replay. -/
theorem physicalAdequacy {m : Pure.T}
    (D : Tier.Deriv [] m .ground) (hc : (Tier.Factor.factor D).color≤0)
    (width : 3*Tier.Scan.height D+6≤d)
    (root : Static n d (Plan.initial p))
    (matchP : root.mode=modeErase id 0 (Tier.Factor.factor D) hc)
    {t : Tree Nat} (obs : Pure.Sees m t) :
    BoardShows n d start t := by
  have h : (staticModeRuntime root).fitsMode ((staticModeRuntime root).root 0)
      (modeErase id 0 (Tier.Factor.factor D) hc) 1 := ⟨rfl,matchP⟩
  exact actualFromStatic root (ParametricLive.realizes D width (staticModeRuntime root) hc h obs)

#print axioms actualFromStatic
#print axioms physicalAdequacy
end Aperture.Graded.Port
