import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostSystemF
import FiniteOrderCollapsing.PRA.LazyPRASemanticEnv
set_option autoImplicit false
open scoped Classical
namespace FiniteTrace.LazyNumeric
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
noncomputable section
variable {M : Type} [Ops M] [Model M]
theorem takeSlotFrontM {n w i : M} (hn : n≤ₚ width w) (hi : i<ₚ n) :
    slot i (takeM n w)=slot i w := by
  rw [takeEM]
  have hw : width (scanAccM n w Z)=n := by rw [scanWidthM _ _ _ hn,widthNil,addZ]
  rw [scanSlotFrontM (by rw [hw];exact leR _) hi,
    scanSlotFrontM hn (reflectLt hi),reflectTwice hi]
end
end FiniteTrace.LazyNumeric

namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteTrace.LazyNumeric FiniteTrace.GradeZeroProjection
open Aperture.Tier
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA (Z)
noncomputable section
variable {B : Base}
def exprM : Aperture.Pure.S → Q B
  | .var i=>nodeM 0 [Aperture.PRA.lit i]
  | .lam b=>nodeM 1 [exprM b]
  | .app f x=>nodeM 2 [exprM f,exprM x]
  | .draw=>nodeM 3 []

def Fits (Γ : List Ty) (α : Dict (Rel B)) (env e : Q B) : Prop :=
  widthM e ≤ₚ width env ∧
  ∀ i a,Γ[i]?=some a→Aperture.PRA.lit i<ₚ widthM e→CostSem B a α (slot (Aperture.PRA.lit i) env)

theorem Fits.var {Γ : List Ty} {α : Dict (Rel B)} {env : Q B} {i : Nat} {a : Ty}
    (h : Fits Γ α env (exprM (.var i))) (ha : Γ[i]?=some a) :
    CostSem B a α (slot (Aperture.PRA.lit i) env) := by
  apply h.2 i a ha
  rw [exprM,widthNode0]
  exact leR _

theorem Fits.appl {Γ : List Ty} {α : Dict (Rel B)} {env f x : Q B}
    (h : Fits Γ α env (nodeM 2 [f,x])) : Fits Γ α env f := by
  have hi : widthM f≤ₚ widthM (nodeM 2 [f,x]) := by rw [widthNode2];exact maxLeftM _ _
  exact ⟨leTrans hi h.1,fun i a ha hi' =>h.2 i a ha (leTrans hi' hi)⟩

theorem Fits.appr {Γ : List Ty} {α : Dict (Rel B)} {env f x : Q B}
    (h : Fits Γ α env (nodeM 2 [f,x])) : Fits Γ α env x := by
  have hi : widthM x≤ₚ widthM (nodeM 2 [f,x]) := by rw [widthNode2];exact maxRightM _ _
  exact ⟨leTrans hi h.1,fun i a ha hi' =>h.2 i a ha (leTrans hi' hi)⟩
theorem Fits.body {Γ : List Ty} {a : Ty} {α : Dict (Rel B)} {env b v : Q B}
    (h : Fits Γ α env (nodeM 1 [b])) (hv : CostSem B a α v) :
    Fits (a::Γ) α (consN v (takeM (Aperture.PRA.P (widthM b)) env)) b := by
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
      change CostSem B a α (slot Z (consN v _))
      rw [slotZ];exact hv
    | succ i =>
      change Γ[i]?=some t at ht
      change Aperture.PRA.S (Aperture.PRA.lit i)<ₚ widthM b at hi
      have hl : Aperture.PRA.lit i<ₚ Aperture.PRA.P (widthM b) :=
        lePred (leTrans hi (predWidthM _))
      change CostSem B t α (slot (Aperture.PRA.S (Aperture.PRA.lit i)) (consN v _))
      rw [slotS,takeSlotFrontM hn hl]
      exact h.2 i t ht (by rw [widthNode1];exact hl)

theorem Fits.bump {Γ : List Ty} {α : Dict (Rel B)} {env e : Q B}
    (h : Fits Γ α env e) (A : Nat) :
    Fits (Γ.map (rename (Aperture.Tier.bump 0))) (pushReal α A) env e := by
  refine ⟨h.1,?_⟩
  intro i t ht hi
  rw [List.getElem?_map] at ht
  cases he : Γ[i]? with
  | none=>simp [he] at ht
  | some a=>
    simp [he] at ht
    subst t
    have eq := viaSem (costAlg B) (Via.bumped α 0 (show Obj (Rel B) 0 from Mem B A)) a
    change sem (costAlg B) (rename (Aperture.Tier.bump 0) a) (push α 0 (Mem B A)) _; rw [eq]; exact h.2 i a he hi

#print axioms Fits.body
#print axioms Fits.bump
end
end FiniteOrderAnalysis.HenkinCostAccessibility
