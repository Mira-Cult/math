import OrdinalAnalysisAdaptersTransfer436.NotationStages

/-!
# Well-foundedness from the individual conventional cuts
Search terms · relative well-foundedness | cofinal towers | finite exponents |
Bachmann–Howard comparator

The premise quantifies over the actual strict initial cuts in NotationStages.
The coverage argument for CNF inspects only the leading exponent. It is
independent of an ordinal interpretation or well-foundedness of the full syntax.
-/
set_option autoImplicit false
namespace OrdinalAnalysis.NotationStages.System
open BeeperPA.Ordinal BeeperPA.Ordinal.Coding BeeperPA.CutElim
open OrdinalAnalysisAdaptersVeblen436

private theorem bounded {e b : RawE0} (r : RawE0) (h : e.ltb b = true) :
    (RawE0.cons e r).ltb (.cons b .zero) = true := by
  have ne : e ≠ b := by
    rintro rfl
    rw [RawE0.ltb_irrefl] at h
    contradiction
  simp [RawE0.ltb, beq_false_of_ne ne, h]

private theorem belowTower (a : RawE0) : ∃ n, a.ltb (tower n) = true := by
  induction a with
  | zero => exact ⟨0,rfl⟩
  | cons e r ih _ =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n+1, bounded r h⟩

private theorem numeral (n : Nat) : finiteExpr n = (E0.ofNat n).val := by
  rw [ofNat_val]
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (RawE0.cons .zero) ih

theorem cuts (s : System) : Capability.Notation.InitialSegmentExhaustion
    s.presentation.order s.cut := by
  cases s with
  | towers =>
    apply towers.exhaustion
    intro a
    exact belowTower a.val
  | powers =>
    apply powers.exhaustion
    rintro ⟨a,ha⟩
    change RawE0 at a
    change a.isCNF = true ∧ a.ltb (tower 2) = true at ha
    cases a with
    | zero => exact ⟨0,rfl⟩
    | cons e r =>
      obtain ⟨n,h⟩ := (below_omega_finite e (E0.isCNF_tail ha.1).1).mp
        ((below_omegaOmega_head e r).mp ha.2)
      refine ⟨n+1,bounded r ?_⟩
      rw [h, numeral]
      exact ofNat_strictMono (Nat.lt_succ_self n)
  | veblen => exact gammaExhaustion
  | union => exact unionCuts
  | fresh m => exact freshCuts m

theorem relative (s : System) :
    Capability.Justification.RelativeWellFoundedness s.presentation.order
      (∀ n, WellFoundedSpec (s.presentation.order.cut (s.cut n))) :=
  ⟨s.cuts.wf⟩

end OrdinalAnalysis.NotationStages.System

namespace OrdinalAnalysisAdaptersParameterFree436.Tower
open OrdinalAnalysis OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive

/-- Run the actual serialized legality and guarded comparison programs. -/
def freshDecision (m : Nat) : DecisionOps (notationAt m).order where
  legalCheck n := abi.denote (decision m).legalIndex n == 1
  lessCheck a b := abi.denote (decision m).compareIndex (abi.pairInput a b) == 1
  legalExact n := by rw [beq_iff_eq]; exact (legality m).2 n
  lessExact a b ha hb := by rw [beq_iff_eq]; exact (comparison m).2 a b ha hb

theorem freshLegal (m : Nat) :
    Capability.Notation.LegalCheckExact (notationAt m).order (freshDecision m).legalCheck :=
  (freshDecision m).legalExact

theorem freshCompare (m : Nat) :
    Capability.Notation.ComparisonCheckExact (notationAt m).order (freshDecision m).lessCheck :=
  (freshDecision m).lessExact

end OrdinalAnalysisAdaptersParameterFree436.Tower
