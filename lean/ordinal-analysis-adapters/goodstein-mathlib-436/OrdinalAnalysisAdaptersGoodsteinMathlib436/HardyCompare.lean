import OrdinalAnalysisAdaptersGoodsteinMathlib436.HardyUpper

/-! Strict Hardy comparison on the actual bounded-coefficient terms.
This suffices for the tower comparisons used in Proposition 7.5; it
does not assert the external provably-total classification theorem. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein
open BeeperPA.Ordinal
open BlockTerm
open _root_.Ordinal

/-- The two exact Hardy iterates at their current base remain strictly
ordered or the lower one is already zero. -/
theorem pairedHardy (b i : Nat) (hb : 1<b) (a s : BlockTerm)
    (va : Valid b a) (vs : Valid b s) (lt : a.ord<s.ord) :
    ∃ t u : BlockTerm, Valid (b+i) t ∧ Valid (b+i) u ∧
      t.raw=hardyRun a.raw b i ∧ u.raw=hardyRun s.raw b i ∧
      (t.raw=.zero ∨ t.ord<u.ord) := by
  induction i with
  | zero => exact ⟨a,s,va,vs,rfl,rfl,Or.inr lt⟩
  | succ i ih =>
    obtain ⟨t,u,vt,vu,te,ue,below⟩ := ih
    let c := b+i
    let d := c+1
    have hc : 1<c := hb.trans_le (Nat.le_add_right _ _)
    obtain ⟨t',vt',et⟩ := fundRepresented c d (c-1) (Nat.le_succ _) (by dsimp [d,c]; omega) t vt
    obtain ⟨u',vu',eu⟩ := fundRepresented c d (c-1) (Nat.le_succ _) (by dsimp [d,c]; omega) u vu
    refine ⟨t',u',vt',vu',?_,?_,?_⟩
    · change t'.raw=E0.rawFund (c-1) (hardyRun a.raw b i)
      rw [et,te]
    · change u'.raw=E0.rawFund (c-1) (hardyRun s.raw b i)
      rw [eu,ue]
    · rcases below with zero|less
      · left
        rw [et,zero]
        rfl
      · by_cases z : t.raw=.zero
        · exact Or.inl (by rw [et,z]; rfl)
        · right
          have step := fundStrict t.raw (validRaw c t vt) z (c-1)
          have upper := boundedBelowFund c hc u t vu vt less
          change t'.raw.value<u'.raw.value
          rw [et,eu]
          exact step.trans_le upper

theorem hardyBoundedStrict (b : Nat) (hb : 1<b) (a s : BlockTerm)
    (va : Valid b a) (vs : Valid b s) (lt : a.ord<s.ord) :
    hardyAll ⟨a.raw,validRaw b a va⟩ b < hardyAll ⟨s.raw,validRaw b s vs⟩ b := by
  let ae : E0 := ⟨a.raw,validRaw b a va⟩
  let se : E0 := ⟨s.raw,validRaw b s vs⟩
  obtain ⟨i,z,h⟩ := hardyExact se b
  cases i with
  | zero =>
    have sz : s.raw=.zero := z
    change a.ord<s.raw.value at lt
    rw [sz,RawE0.value] at lt
    exact False.elim ((not_lt_of_ge zero_le) lt)
  | succ i =>
    obtain ⟨t,u,vt,vu,te,ue,below⟩ := pairedHardy b i hb a s va vs lt
    have zero : E0.rawFund (b+i-1) u.raw=.zero := by
      change E0.rawFund (b+i-1) (hardyRun s.raw b i)=.zero at z
      rwa [ue]
    have lowerZero : t.raw=.zero := by
      rcases below with zt|sm
      · exact zt
      · have bound := boundedBelowFund (b+i) (by omega) u t vu vt sm
        rw [zero,RawE0.value] at bound
        have ordzero : t.raw.value=0 := le_antisymm bound zero_le
        cases tr : t.raw with
        | zero => rfl
        | cons f r =>
          rw [tr] at ordzero
          exact False.elim ((ne_of_gt (RawE0.value_pos f r)) ordzero)
    have lowerBound := hardyOfZeroBound i ae b (te.symm.trans lowerZero)
    change hardyAll ae b<hardyAll se b
    omega

def towerE0 (n : Nat) : E0 := ⟨(termTower n).raw,validRaw 2 _ (termTowerValid 2 (by omega) n)⟩

theorem initialE0Exact (n : Nat) : initialE0 n=towerE0 (n+1) := by
  apply Subtype.ext
  exact RawE0.value_injective _ _ (rawMarkerCNF n 0) (towerE0 (n+1)).property (initialMarker n)

theorem towerLt {j k : Nat} (lt : j<k) : (termTower j).ord<(termTower k).ord := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eq : j=k
    · subst j; exact termTowerStrict k
    · exact (ih (by omega)).trans (termTowerStrict k)

theorem hardyTowerLess (b j k : Nat) (hb : 1<b) (lt : j<k) :
    hardyAll (towerE0 j) b < hardyAll (towerE0 k) b :=
  hardyBoundedStrict b hb _ _ (termTowerValid b hb j) (termTowerValid b hb k) (towerLt lt)

/-- Applying the separately stated standard PA provably-total Hardy
classification yields eventual domination by the actual Goodstein
first-zero clock. The classification premise is explicit, not a
new axiom or a theorem asserted about an unspecified proof system. -/
theorem dominatesFromTowerBound (f : Nat→Nat)
    (bound : ∃ k N, ∀ n≥N, f n+n+3 < hardyAll (towerE0 k) (n+2)) :
    ∃ N, ∀ n≥N, f n<goodsteinLength n := by
  obtain ⟨k,N,h⟩ := bound
  refine ⟨max k N,?_⟩
  intro n hn
  have hN := h n ((le_max_right _ _).trans hn)
  have hk : k<n+1 := by have := (le_max_left k N).trans hn; omega
  have tower := hardyTowerLess (n+2) k (n+1) (by omega) hk
  have lower := hardyLower n
  rw [initialE0Exact] at lower
  omega

#print axioms pairedHardy
#print axioms hardyBoundedStrict
#print axioms hardyTowerLess
#print axioms dominatesFromTowerBound
end OrdinalProperties.Goodstein
