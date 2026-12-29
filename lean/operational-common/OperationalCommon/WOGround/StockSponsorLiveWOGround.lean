import OperationalCommon.WOKnot.StockSponsorLiveWOKnot
import FiniteOrderAnalysis.Internal.ApertureDiagramStandard
import ArithmeticSemantics.Diagram.Semantics
/-!
**Search terms** · refuted standard pair, negative ground atom as an admissible
arithmetic leaf, Henkin completeness and the standard graph lemma. Only
existence of finitary Stock expansions is asserted by admissibility.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Names (numeral relation)
open Z3Source.Diagram

variable {k : Nat}

def negated (p : PR 2) (x y : Nat) : Fm := .neg (relation p (numeral y) (numeral x))

def entry (j x : Nat) := Bridge.graph (numeral j) (numeral x)

theorem numOK {c : Ctx} (a : c.allows .nat = true) (n : Nat) :
    (numeral n).wf c = true := by
  induction n with
  | zero => exact a
  | succ _ ih => exact ih

theorem groundOK (g : 2 ≤ k) (p : PR 2) (x y : Nat) :
    (relation p (numeral y) (numeral x)).wf (Ctx.empty k) = true := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [Nat.add_comm]
  refine (Names.Plane.represented p _ _ 0 0 (List.replicate j 0)).trans ?_
  refine Formula.representOK p ?_ rfl
  intro i
  cases i using Fin.cases with
  | zero => exact numOK (c := [0,0,0]) rfl _
  | succ l =>
    cases l using Fin.cases with
    | zero => exact numOK (c := [0,0,0]) rfl _
    | succ m => exact Fin.elim0 m

theorem ground (g : 2 ≤ k) (p : PR 2) (x y : Nat) (bad : test p y x ≠ 1) :
    ∃ q : Pf, infer (Ctx.empty k) q = some ⟨[],[negated p x y]⟩ := by
  have w := groundOK g p x y
  apply (iffHenkin (x := negated p x y) w).mpr
  intro M
  have l : (Ctx.empty k).length = k := by simp [Ctx.empty]
  exact ((M.laws l).neg w).mpr fun e => bad ((Names.standardLink g p x y).mp e)

theorem natOK (g : 2 ≤ k) : (context k).allows .nat = true := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [Nat.add_comm]
  rfl

theorem witnessOK (g : 2 ≤ k) (x : Nat) : (Tm.num (numeral x)).has (context k) .nat = true := by
  simp only [Tm.has,Tm.wf,Tm.ty,numOK (natOK g),decide_true,Bool.and_self]

theorem entryOK (g : 2 ≤ k) (j x : Nat) : (entry j x).wf (context k) = true := by
  have a : (context k).allows .real = true := (Ctx.allows_push _ _ _).trans (realOK g)
  change (((context k).allows .real && ((Tm.num _).has (context k) .nat)) &&
    (Tm.setVar .nat 0).has (context k) .real) = true
  rw [a,variableOK g]
  simp only [Tm.has,Tm.wf,Tm.ty,NumTm.wf,numOK (natOK g),
    decide_true,Bool.and_self]

theorem lifted (x k : Nat) : (numeral x).lift k = numeral x := by
  induction x with
  | zero => rfl
  | succ _ ih => exact congrArg NumTm.succ ih

theorem filled (x k : Nat) (w : NumTm) : NumTm.subst k w (numeral x) = numeral x := by
  induction x with
  | zero => rfl
  | succ _ ih => exact congrArg NumTm.succ ih

end StockSponsor.Live.WOEditor
