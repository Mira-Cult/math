import LaverEmbeddingPeriods.RelReflect
import LaverEmbeddingPeriods.CutsPeriod

/-! End-to-end ambient trace theorem from a rank tower. There is
no satisfaction quoter, cofinal supply, or trace operation in the
hypotheses. The tower, its formula and initial embedding are inputs. -/
set_option autoImplicit false
open LaverCopy.SetImage
open LaverTools.FiniteLD.Doubling

namespace LaverCopy.Traces
universe u v
variable {V : Type u} {Index : Type v} {m : Rel V} {d : V → V → V}
    {D N cap : V} {L o : Index → V} {J : V → V}

theorem rank_tower_period (W : Tower m d D cap L o) (rank : Ranked m D L o)
    (full : Full m cap o) (step : StepUp m D L o)
    (cf : CountablyBounded m cap) (tr : Transitive m N)
    (dN : m D N) (inclN : Elementary m D N id)
    (E : Elementary m D N J)
    (pieces : ∀ i, ∃ g, m g N ∧ Graph m d (L i) g J)
    (l : Nat) (a : Nat → V)
    (fixed : ∀ x, m x (a 0) → J x=x)
    (next : ∀ i, i ≤ l → J (a i) = a (i+1))
    (proper : ∀ i, i ≤ l → m (a i) cap) (last : a (l+1) = cap) :
    ∃ n, 1 ≤ n ∧ 2^g l ≤ (firstPhase n).period := by
  have adm : Admissible m D L o (Real m d D N L) := real_adm W rank
  have cuts := elementary_cuts W rank full step cf tr dN inclN
  have supply := Binary.supplying W rank tr inclN (W.escapingCuts rank cf cuts)
  have r : Real m d D N L N J := ⟨tr,inclN,E,Or.inl rfl,pieces⟩
  exact geometric_period W adm supply (real_id W.toLayers tr dN) r l a
    (W.origin tr E l a fixed next proper last) next proper last

#print axioms rank_tower_period
#check rank_tower_period

end LaverCopy.Traces
