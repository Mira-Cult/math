import StockProvability.DiagonalSemantics
import FiniteOrderAnalysis.Internal.ApertureChecked
import FiniteOrderAnalysis.Internal.ApertureDiagramExact

/-! Generic numerical Π₂ matrices and their literal representation in
the finite-order source calculus. The PR-expanded numerical language
has an exact model interpretation. A pure +/× bounded transcript
translation is a separate syntactic refinement. -/
namespace StockProvability.NumericalPi2
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics Aperture.PRA
open StockProvability.DiagonalSemantics
open Aperture.Model (Env)
noncomputable section
def sentence (p : PR 2) : Fm :=
  .all .nat (.ex .nat (represent p (terms (.var 0) (terms (.var 1) Fin.elim0)) (.succ .zero)))

theorem sentenceWf {k : Nat} (hk : 2 ≤ k) (p : PR 2) :
    (sentence p).wf (Ctx.empty k) = true := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  have h : Plane (sentence p) := Plane.every (Plane.some (Plane.represented _ _ _))
  refine (h 0 0 (List.replicate j 0)).trans ?_
  apply allN
  change FormOK 2 0 _
  apply representOK
  · intro i
    cases i using Fin.cases with
    | zero => exact varOK (by decide)
    | succ i =>
      cases i using Fin.cases with
      | zero => exact varOK (by decide)
      | succ i => exact Fin.elim0 i
  · rfl

theorem sentenceSays {k : Nat} (M : Henkin k) (hk : 2 ≤ k) (p : PR 2) :
    M.truth (sentence p) ↔ ∀ b : NumTm, ∃ n : NumTm,
      Graph M p (terms n (terms b Fin.elim0)) (.succ .zero) := by
  unfold sentence
  have d : SortTy.nat.level < k := by simp [SortTy.level]; omega
  apply Says.everyN (F := fun b => ∃ n : NumTm, Graph M p (terms n (terms b Fin.elim0)) (.succ .zero))
  · intro b _
    change M.truth (.ex .nat (fill 1 (b.lift 0) (represent p (terms (.var 0) (terms (.var 1) Fin.elim0)) (.succ .zero)))) ↔ _
    rw [fillRep,termsMap,termsMap]
    have e : Aperture.Names.slot 1 (b.lift 0) (.var 1) = b.lift 0 := by simp [Aperture.Names.slot,NumTm.subst]
    rw [Aperture.Names.first,e]
    have emp (w : NumTm) (i : Nat) : (fun j : Fin 0 => Aperture.Names.slot i w (Fin.elim0 j)) = Fin.elim0 := by funext j; exact Fin.elim0 j
    rw [emp]
    change M.truth (.ex .nat (represent p _ (.succ .zero))) ↔ _
    change M.truth (.ex .nat (represent p (terms (.var 0) (terms (b.lift 0) Fin.elim0)) (.succ .zero))) ↔ _
    apply Says.someN (F := fun n => Graph M p (terms n (terms b Fin.elim0)) (.succ .zero))
    · intro n _
      change M.truth (fill 0 n (represent p (terms (.var 0) (terms (b.lift 0) Fin.elim0)) (.succ .zero))) ↔ _
      rw [fillRep,termsMap,termsMap]
      unfold Graph
      rw [emp]
      have e : Aperture.Names.slot 0 n (b.lift 0) = b := Assign.num_strip _ _
      rw [e]
      rfl
    · exact Shape.ready ⟨d,graphShape hk _ _ _⟩
  · exact Shape.ready ⟨d,d,graphShape hk _ _ _⟩


def pi2 {M : Type} [Ops M] (p : PR 2) : Prop :=
  ∀ b : M, ∃ n : M, at2 p n b=O

theorem exactRepresentation (B : Base) (p : PR 2) :
    B.table.truth (sentence p) ↔ pi2 (M:=Q B) p := by
  rw [sentenceSays B.table B.enough]
  constructor
  · intro h b
    obtain ⟨n,hn⟩ := h (raw b)
    refine ⟨Numerics.lit B n,?_⟩
    have e := (graphAccept2 B p n (raw b)).mp hn
    rw [lit_raw] at e
    exact e
  · intro h b
    obtain ⟨n,hn⟩ := h (Numerics.lit B b)
    refine ⟨raw n,(graphAccept2 B p (raw n) b).mpr ?_⟩
    rw [lit_raw]
    exact hn

theorem standardTruth (p : PR 2) (v : Val) (S : Sets) :
    holds v S (sentence p) ↔ ∀ b, ∃ n, test p n b=1 := by
  unfold sentence holds
  apply forall_congr'
  intro b
  apply exists_congr
  intro n
  rw [Aperture.Formula.correct]
  change 1=p.eval (vals (Aperture.Formula.push n (Aperture.Formula.push b v))
    (terms (.var 0) (terms (.var 1) Fin.elim0))) ↔ _
  have eq : vals (Aperture.Formula.push n (Aperture.Formula.push b v))
      (terms (.var 0) (terms (.var 1) Fin.elim0))=cons n (cons b Fin.elim0) := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
  rw [eq]
  exact eq_comm

theorem literalTruth (p : PR 2) (h : ∀ b, ∃ n, test p n b=1) (ρ : Env) :
    Aperture.Model.holds ρ (sentence p) :=
  (Aperture.Model.allN (Aperture.Model.exN (Aperture.Model.represent p _ _)) ρ).mpr
    ((standardTruth p _ _).mpr h)


#print axioms sentenceWf
#print axioms sentenceSays
#print axioms exactRepresentation
#print axioms standardTruth
#print axioms literalTruth
end
end StockProvability.NumericalPi2

namespace StockProvability.StandardConsistency
open StockProvability.Logic StockProvability.Checker
theorem consistent (g : Nat) : ¬Prov (contradiction g) := by
  rintro ⟨p,h⟩
  have e := Aperture.Model.singleton h Aperture.Model.initial
  change (0:Nat)=1 at e
  omega
#print axioms consistent
end StockProvability.StandardConsistency
