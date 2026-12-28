import LaverEmbeddingPeriods.CutEscape
import LaverEmbeddingPeriods.GeometricPeriod

/-! From bounded graph pieces of the generator and source geometry
to a canonical row bound. No ordinal action or product law is supplied. -/
set_option autoImplicit false
open LaverCopy.SetImage
open LaverTools.FiniteLD.Doubling

namespace LaverCopy.Traces
universe u v
variable {V : Type u} {Index : Type v} {m : Rel V} {d : V → V → V}
    {D N cap : V} {L o : Index → V} {J : V → V}

/-- No a priori assertion about J on the tail from a₀ to the cap.
The first iterate above x automatically forces x∈J(x). -/
theorem Tower.origin (W : Tower m d D cap L o)
    (tr : Transitive m N) (E : Elementary m D N J)
    (l : Nat) (a : Nat → V)
    (fixed : ∀ x, m x (a 0) → J x=x)
    (next : ∀ i, i ≤ l → J (a i) = a (i+1))
    (proper : ∀ i, i ≤ l → m (a i) cap) (last : a (l+1) = cap) :
    Segment m cap (read m D J) (a 0) := by
  refine ⟨Or.inl (proper _ (Nat.zero_le _)),fun x xc => ?_⟩
  have ox := W.ord.child xc
  constructor
  · intro xx
    rcases (W.ord.child (proper 0 (Nat.zero_le _))).sub_or_lt ox W.wf W.ext with eq|lt
    · exact eq
    · have bad := xx.2.2
      rw [fixed x lt] at bad
      exact False.elim (no_self W.wf x bad)
  · intro base
    have cross (n : Nat) (nl : n ≤ l+1) (xn : m x (a n)) :
        ∃ i, i < n ∧ SetImage.Sub m (a i) x ∧ m x (a (i+1)) := by
      induction n with
      | zero => exact False.elim (no_self W.wf _ (base _ xn))
      | succ k ih =>
        have ok := W.ord.child (proper k (by omega))
        rcases ok.sub_or_lt ox W.wf W.ext with a'|lt
        · exact ⟨k,Nat.lt_succ_self _,a',xn⟩
        · obtain ⟨i,ik,step⟩ := ih (by omega) lt
          exact ⟨i,by omega,step⟩
    obtain ⟨i,il,below,above⟩ := cross (l+1) (Nat.le_refl _) (by rw [last]; exact xc)
    have xD := W.low x xc
    have img := (E.order W.trans tr (W.low _ (proper i (by omega))) xD).mpr below
    rw [next i (by omega)] at img
    exact ⟨xD,xD,img _ above⟩

/-- The source-level hypothesis ledger is exactly this signature.
The set-structure satisfaction quoter is used only at D and N. -/
theorem bounded_graph_period (W : Tower m d D cap L o) (rank : Ranked m D L o)
    (cf : CountablyBounded m cap) (cuts : Cuts m D cap L o)
    (tr : Transitive m N) (dN : m D N) (inclN : Elementary m D N id)
    (q : Form) (qD : Quoter m d D q) (qN : Quoter m d N q)
    (E : Elementary m D N J)
    (pieces : ∀ i, ∃ g, m g N ∧ Graph m d (L i) g J)
    (l : Nat) (a : Nat → V)
    (fixed : ∀ x, m x (a 0) → J x=x)
    (next : ∀ i, i ≤ l → J (a i) = a (i+1))
    (proper : ∀ i, i ≤ l → m (a i) cap) (last : a (l+1) = cap) :
    ∃ n, 1 ≤ n ∧ 2^g l ≤ (firstPhase n).period := by
  have adm : Admissible m D L o (Real m d D N L) := real_adm W rank
  have supply := real_supply W rank tr inclN q qD qN (W.escapingCuts rank cf cuts)
  have r : Real m d D N L N J := ⟨tr,inclN,E,Or.inl rfl,pieces⟩
  exact geometric_period W adm supply (real_id W.toLayers tr dN) r l a
    (W.origin tr E l a fixed next proper last) next proper last

#print axioms Tower.origin
#print axioms bounded_graph_period
#check bounded_graph_period

end LaverCopy.Traces
