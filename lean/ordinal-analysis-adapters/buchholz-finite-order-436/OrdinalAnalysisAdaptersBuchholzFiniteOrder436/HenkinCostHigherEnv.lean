import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostHigherSemantics
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostFundamental
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteTrace.LazyNumeric
open Aperture.Tier
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA (Z)
noncomputable section
variable {B : Base}

/-- Environment capture uses only a type-indexed predicate. This
separates the original packed arithmetic from the choice of finite
kind interpretation. -/
def RawFits (P : Ty→Q B→Prop) (Γ : List Ty) (env e : Q B) : Prop :=
  widthM e≤ₚ width env ∧
  ∀ i a,Γ[i]?=some a→Aperture.PRA.lit i<ₚ widthM e→P a (slot (Aperture.PRA.lit i) env)

abbrev HigherFits (g : Nat) (Γ : List Ty) (α : Dict (Rel B)) (env e : Q B) :=
  RawFits (fun t=>HSem B g t α) Γ env e

theorem RawFits.var {P : Ty→Q B→Prop} {Γ : List Ty} {env : Q B} {i : Nat} {a : Ty}
    (h : RawFits P Γ env (exprM (.var i))) (ha : Γ[i]?=some a) :
    P a (slot (Aperture.PRA.lit i) env) := by
  apply h.2 i a ha
  rw [exprM,widthNode0]
  exact leR _

theorem RawFits.appl {P : Ty→Q B→Prop} {Γ : List Ty} {env f x : Q B}
    (h : RawFits P Γ env (nodeM 2 [f,x])) : RawFits P Γ env f := by
  have hi : widthM f≤ₚ widthM (nodeM 2 [f,x]) := by rw [widthNode2];exact maxLeftM _ _
  exact ⟨leTrans hi h.1,fun i a ha hi' =>h.2 i a ha (leTrans hi' hi)⟩

theorem RawFits.appr {P : Ty→Q B→Prop} {Γ : List Ty} {env f x : Q B}
    (h : RawFits P Γ env (nodeM 2 [f,x])) : RawFits P Γ env x := by
  have hi : widthM x≤ₚ widthM (nodeM 2 [f,x]) := by rw [widthNode2];exact maxRightM _ _
  exact ⟨leTrans hi h.1,fun i a ha hi' =>h.2 i a ha (leTrans hi' hi)⟩

theorem RawFits.body {P : Ty→Q B→Prop} {Γ : List Ty} {a : Ty} {env b v : Q B}
    (h : RawFits P Γ env (nodeM 1 [b])) (hv : P a v) :
    RawFits P (a::Γ) (consN v (takeM (Aperture.PRA.P (widthM b)) env)) b := by
  have hn : Aperture.PRA.P (widthM b)≤ₚ width env := by
    have hh := h.1; rw [widthNode1] at hh; exact hh
  refine ⟨?_,?_⟩
  · rw [widthCons,takeWidthM _ _ hn]
    exact predWidthM _
  · intro i t ht hi
    cases i with
    | zero =>
      have e : a=t := Option.some.inj ht
      subst t
      change P a (slot Z (consN v _))
      rw [slotZ];exact hv
    | succ i =>
      change Γ[i]?=some t at ht
      change Aperture.PRA.S (Aperture.PRA.lit i)<ₚ widthM b at hi
      have hl : Aperture.PRA.lit i<ₚ Aperture.PRA.P (widthM b) :=
        lePred (leTrans hi (predWidthM _))
      change P t (slot (Aperture.PRA.S (Aperture.PRA.lit i)) (consN v _))
      rw [slotS,takeSlotFrontM hn hl]
      exact h.2 i t ht (by rw [widthNode1];exact hl)

theorem HigherFits.bump {g : Nat} {Γ : List Ty} {α : Dict (Rel B)} {env e : Q B} {j : Nat}
    (h : HigherFits g Γ α env e) (x : Obj (Rel B) j) :
    HigherFits g (Γ.map (rename (Aperture.Tier.bump j))) (push α j x) env e := by
  refine ⟨h.1,?_⟩
  intro i t ht hi
  rw [List.getElem?_map] at ht
  cases he : Γ[i]? with
  | none=>simp [he] at ht
  | some a=>
    simp [he] at ht
    subst t
    have eq := viaSem (higherAlg B g) (Via.bumped α j x) a
    change sem (higherAlg B g) (rename (Aperture.Tier.bump j) a) (push α j x) _
    rw [eq]
    exact h.2 i a he hi

#print axioms HigherFits.bump
end
end FiniteOrderAnalysis.HenkinCostAccessibility
