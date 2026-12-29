import FiniteOrderAnalysis.Internal.ApertureDiagramChecker
import FiniteOrderAnalysis.Internal.ApertureDiagramBoardProof

/-! The order seen by the diagram's actual arithmetic formula is the quotient checker. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

theorem lit_add (B : Base) (x y : NumTm) :
    lit B (.add x y) = lit B x + lit B y := by
  refine Test.induct (M := B.table) (P := fun t => lit B (.add x t) = lit B x + lit B t)
    B.enough ?_ ?_ ?_ y
  · have p := (root.next .nat) .nat x
    exact same (Term.atom (p.add (.fresh _ _)))
      ((Term.fixed (root.next _) _).add (Term.here B _))
  · rw [lit_zero,add_zero]; exact lit_eq.mpr (addZero _ B.enough x)
  · intro i h
    have k := (lit_eq (B := B)).mpr (addNext _ B.enough x i)
    rw [k,lit_next,lit_next,h,add_s]

theorem relation_iff (B : Base) (p : PR 2) (y x : NumTm) :
    B.table.truth (relation p y x) ↔ two p (lit B y) (lit B x) = S 0 := by
  have u : lit B ∘ terms y (terms x Fin.elim0) =
      addArg (lit B y) (addArg (lit B x) Fin.elim0) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
  change Graph _ p (terms y (terms x Fin.elim0)) (.succ .zero) ↔ _
  rw [correct (B := B),u,lit_next,lit_zero]; rfl

def model (M : Henkin 3) : Base := ⟨3,by decide,M⟩
abbrev val (M : Henkin 3) := lit (model M)
variable {M : Henkin 3}

theorem val_eq {x y : NumTm} : val M x=val M y ↔ Equal M x y := lit_eq
@[simp] theorem val_raw (x : Q (model M)) : val M (raw x)=x := lit_raw _
@[simp] theorem val_zero (M : Henkin 3) : val M .zero = 0 := rfl
@[simp] theorem val_s (x : NumTm) : val M x.succ = S (val M x) := lit_next _ _

theorem val_lt {x y : NumTm} : Board.Lt M x y ↔ val M x < val M y := by
  constructor
  · rintro ⟨t,e⟩
    have h := (lit_eq (B := model M)).mpr e
    rw [lit_next,lit_add] at h
    exact ⟨val M t,(s_add _ _).trans h.symm⟩
  · rintro ⟨t,e⟩
    refine ⟨raw t,(lit_eq (B := model M)).mp ?_⟩
    rw [lit_next,lit_add,lit_raw,←s_add]; exact e.symm

theorem earlier_iff (F : Code.Family) (d : Nat) (y x : NumTm) :
    Board.Earlier M (Code.checkerCode F d) y x ↔ less F d (val M y) (val M x) :=
  relation_iff (model M) _ _ _

end
end Aperture.Names.Mixed.Numerics
