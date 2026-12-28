import LaverEmbeddingPeriods.RankTowerPeriod
import LaverEmbeddingPeriods.LevelDiagram

/-! Final ambient upper tail with no pure formula, set satisfaction
supplier, elementary cuts or trace-product assumptions. -/
set_option autoImplicit false
open LaverCopy.SetImage
open LaverTools.FiniteLD.Doubling

namespace LaverCopy.Traces
universe u v
variable {V : Type u} {Index : Type v} {m : Rel V} {d : V → V → V}
    {D N cap : V} {L o : Index → V} {J : V → V}

theorem upper_tail (W : Tower m d D cap L o)
    (full : Full m cap o) (step : StepUp m D L o)
    (cf : CountablyBounded m cap) (tr : Transitive m N)
    (dN : m D N) (inclN : Elementary m D N id)
    (E : Elementary m D N J)
    (pieces : ∀ i, ∃ g, m g N ∧ Graph m d (L i) g J)
    (l : Nat) (a : Nat → V)
    (fixed : ∀ x, m x (a 0) → J x=x)
    (next : ∀ i, i ≤ l → J (a i) = a (i+1))
    (proper : ∀ i, i ≤ l → m (a i) cap) (last : a (l+1) = cap) :
    ∃ n, 1 ≤ n ∧ 2^g l ≤ (firstPhase n).period :=
  rank_tower_period W (LevelDiagram.ranked W full step) full step cf tr dN
    inclN E pieces l a fixed next proper last

/-- A supply at one height, with all witnesses displayed. This is
not a definition of any external large-cardinal convention. -/
def AtHeight (l : Nat) : Prop :=
  ∃ (U : Type u) (I : Type v) (r : Rel U) (p : U → U → U)
    (D N γ : U) (L o : I → U) (J : U → U) (a : Nat → U),
    Tower r p D γ L o ∧ Full r γ o ∧ StepUp r D L o ∧
    CountablyBounded r γ ∧ Transitive r N ∧ r D N ∧
    Elementary r D N id ∧ Elementary r D N J ∧
    (∀ i, ∃ g, r g N ∧ Graph r p (L i) g J) ∧
    (∀ x, r x (a 0) → J x=x) ∧
    (∀ i, i ≤ l → J (a i) = a (i+1)) ∧
    (∀ i, i ≤ l → r (a i) γ) ∧ a (l+1) = γ

theorem AtHeight.period {l : Nat} (h : AtHeight.{u,v} l) :
    ∃ n, 1 ≤ n ∧ 2^g l ≤ (firstPhase n).period := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,a,w,full,step,cf,tr,dn,inc,e,pieces,fixed,next,proper,last⟩ := h
  exact upper_tail w full step cf tr dn inc e pieces l a fixed next proper last

theorem unbounded (cofinal : ∀ k : Nat, ∃ l, k ≤ l ∧ AtHeight.{u,v} l) :
    ∀ k : Nat, ∃ n, 1 ≤ n ∧ 2^k ≤ (firstPhase n).period := by
  intro k
  obtain ⟨l,kl,h⟩ := cofinal k
  obtain ⟨n,hn,period⟩ := Trace.recoverPeriod h.period
  exact ⟨n,hn,Nat.le_trans (Nat.pow_le_pow_right (by decide) kl) period⟩

#print axioms upper_tail
#print axioms AtHeight.period
#print axioms unbounded
#check upper_tail
#check unbounded

end LaverCopy.Traces
