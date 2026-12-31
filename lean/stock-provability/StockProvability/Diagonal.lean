import StockProvability.LiteralEvaluation
import OriginalSeedRecoder.Transport.ReviewAxioms
import StockProvability.DiagonalSemantics

/-! The dynamic formula-code checker at a fixed canonical formula
literally agrees with the deployed static checker at all proof codes
of every Henkin arithmetic model. -/
namespace StockProvability.Diagonal
open Z3Source Aperture.Bridge
open Aperture.Names.Mixed Aperture.Names.Mixed.Numerics Aperture.PRA Aperture.Code
open Aperture.PRA.Finite.Checker DescentReview
open Aperture.Graded.PrimitiveDescent
open StockProvability.Logic StockProvability.Checker
open StockProvability.DiagonalSyntax StockProvability.DiagonalSemantics
open StockProvability.LiteralEvaluation
noncomputable section

theorem numeralLit (B : Base) (n : Nat) :
    Numerics.lit B (Aperture.Names.numeral n) = Aperture.PRA.lit n := by
  induction n with
  | zero => exact praZero B |>.symm
  | succ n ih =>
    change Numerics.lit B (.succ (Aperture.Names.numeral n)) =
      Aperture.PRA.S (Aperture.PRA.lit n)
    rw [lit_next,ih,praSucc]

theorem modelStable {M : Type} [Ops M] [Model M] (g : Nat) (a : Sentence (g+2)) (p : M) :
    at2 (checkerByCode g) p (lit (Walk.form a.form)) = at1 (checker g a) p := by
  let c := Q.check (constant g) Walk.arg
  let sd : PR 2 := inc (pair .zero (inc (pair (.proj 1) .zero)))
  let ss := inc (Q.seqLit ⟨[],[a.form]⟩)
  let v := push p Fin.elim0
  let w := push p (push (lit (Walk.form a.form)) Fin.elim0)
  change eval (eqIf (one c (.proj 0)) sd (constant 1) .zero) w =
    eval (eqIf c ss (constant 1) Q.fail) v
  have hc : eval (one c (.proj 0)) w=eval c v := by
    rw [oneE,Equations.proj]
    rfl
  have hs : eval sd w=eval ss v := by
    unfold sd ss
    rw [incE,pairE,Equations.zero,incE,pairE,Equations.proj,Equations.zero,incE,seqTarget]
    rfl
  by_cases h : eval c v=eval ss v
  · rw [eqIfSame _ _ _ _ _ (hc.trans (h.trans hs.symm)),eqIfSame _ _ _ _ _ h,constE,constE]
  · rw [eqIfDiff _ _ _ _ _ (by rw [hc,hs]; exact h),eqIfDiff _ _ _ _ _ h]
    simp only [Equations.zero,Q.fail,constE]
    rfl

theorem stable (g : Nat) : CodeCheckerLaw g := by
  intro a B p
  rw [numeralLit]
  exact modelStable g a p

theorem diagonalActual (g : Nat) :
    ∃ X, Prov (implies X (implies (box g X) (contradiction g))) ∧
      Prov (implies (implies (box g X) (contradiction g)) X) :=
  diagonal g (stable g)

#print axioms stable
#print axioms diagonalActual
end
end StockProvability.Diagonal
