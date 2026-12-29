import GradedClocks.Internal.ApertureTierProofBudget
import ArithmeticCalculus.Support

/-! A proof in the union of finite calculi is a single finite stock
proof, not an infinitary rule. Its syntactic support supplies a finite
ceiling. Both launch parameters below are functions of that proof and
the literal PR code. The cap for the union sits strictly above every
individual certified program; no cofinality converse is asserted. -/
namespace Aperture.Tier.Source.Target
open Z3Source Bridge Descent
open Z3Source.Support (level inferOmega finiteSupport)

variable {n : Nat} (i : Input n)

/-- Use the finite calculus ceiling directly, without requiring
monotonicity of caps across grades. -/
theorem fixed (pulse : Bool) :
    Tree.Below (tree i pulse) (Graded.cap (ceiling n) (budget i).2 pulse) := by
  have use := Nat.le_trans (Nat.le_of_eq (gradeEq i)) (gradeBound i)
  have h := bounded (typed i).proof use (Nat.le_of_eq (widthEq i))
  cases pulse with
  | false => exact h.2.2.2.1
  | true => exact h.2.2.2.2

theorem fixedOrder (hn : 3 ≤ n) (E : Order)
    (same : ∀ y x, test i.code y x = 1 ↔ E.lt y x) :
    Tree.Below (descent E) (Graded.Q (n-2) false (budget i).2) ∧
    ¬Tree.Below (Graded.Q (n-2) false ((budget i).2+1)) (descent E) := by
  have use := fixed i false
  rw [exactCeiling n hn,(orderCap i E same).1] at use
  have h := Tree.trans use (Graded.capQ _ _ _)
  exact ⟨h,fun e => (Graded.increasing _ _ _).2 (Tree.trans e h)⟩

def omega? (p : PR 2) (d : Pf) : Option (Nat × Nat) := budget? (level d) p d

theorem omegaDomain (p : PR 2) (d : Pf) :
    (∃ k b, omega? p d = some (k,b)) ↔
      ∃ n, infer (Ctx.empty n) d = some ⟨[],[WO (Formula.formula p)]⟩ := by
  rw [← finiteSupport]
  constructor
  · rintro ⟨k,b,h⟩
    obtain ⟨j,e,f,_⟩ := certified (level d) p d k b h
    change infer (Ctx.empty (level d)) d = _
    have hw := j.checked
    rw [e,f] at hw
    exact hw
  · intro h
    let j : Input (level d) := ⟨p,d,h⟩
    exact ⟨(budget j).1,(budget j).2,accepted j⟩

theorem strictOmega (pulse : Bool) :
    Tree.Below (tree i pulse) (Graded.capOmega pulse) ∧
      ¬Tree.Below (Graded.capOmega pulse) (tree i pulse) := by
  have a := (funded i).2.2 pulse
  have b := Graded.capToOmega (budget i).1 (budget i).2 pulse
  exact ⟨Tree.trans a b.1,fun e => b.2 (Tree.trans e a)⟩

theorem omegaCertified (p : PR 2) (d : Pf) (k b : Nat)
    (h : omega? p d = some (k,b)) :
    ∃ w : Input (level d), w.code = p ∧ w.proof = d ∧ budget w = (k,b) ∧
      k ≤ level d - 2 ∧ (program w).width ≤ b ∧
      Failure.Exact (test p) (tree w false) ∧
      (∀ pulse, Tree.Below (tree w pulse) (Graded.cap k b pulse)) ∧
      (∀ pulse, Tree.Below (tree w pulse) (Graded.capOmega pulse) ∧
        ¬Tree.Below (Graded.capOmega pulse) (tree w pulse)) := by
  obtain ⟨w,pw,dw,z,kg,sw,first,paid⟩ := certified (level d) p d k b h
  rw [exactCeiling (level d) (Nat.le_max_left 3 _)] at kg
  exact ⟨w,pw,dw,z,kg,sw,first,paid,strictOmega w⟩

theorem omegaOrder (p : PR 2) (d : Pf) (E : Order)
    (h : ∃ n, infer (Ctx.empty n) d = some ⟨[],[WO (Formula.formula p)]⟩)
    (same : ∀ y x, test p y x = 1 ↔ E.lt y x) :
    ∃ k b, omega? p d = some (k,b) ∧ k ≤ level d - 2 ∧
      Tree.Below (descent E) (Graded.cap k b false) ∧
      Tree.Below (descent E) (Graded.capOmega false) ∧
      ¬Tree.Below (Graded.capOmega false) (descent E) := by
  obtain ⟨k,b,z⟩ := (omegaDomain p d).mpr h
  obtain ⟨w,e,_,_,kg,_,_,paid,higher⟩ := omegaCertified p d k b z
  have eq := (orderCap w E (e.symm ▸ same)).1
  rw [← eq]
  exact ⟨k,b,z,kg,paid false,higher false⟩

end Aperture.Tier.Source.Target
