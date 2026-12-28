namespace LaverTools.FiniteLD

/-- LL composition in the rank (label minus one) coordinates. -/
def rankComp {n : Nat} (op : Rank n → Rank n → Rank n)
    (a b : Rank n) : Rank n := back (op a (cycle b))

theorem rankComp_braid {n : Nat} {op : Rank n → Rank n → Rank n}
    (L : Laws op) (a b : Rank n) :
    rankComp op a b = rankComp op (op a b) a := by
  unfold rankComp
  rw [recurrence L]

theorem rankComp_app {n : Nat} {op : Rank n → Rank n → Rank n}
    (L : Laws op) (a b c : Rank n) :
    op (rankComp op a b) c = op a (op b c) := by
  have hc : cycle (rankComp op a b)=op a (cycle b) :=
    cycle_back _
  suffices core : ∀ k (hk : k<n+1),
      op (rankComp op a b) ⟨k,hk⟩=op a (op b ⟨k,hk⟩) by
    exact core c.val c.isLt
  intro k hk
  induction k with
  | zero =>
    change op (rankComp op a b) (first n)=op a (op b (first n))
    rw [L.gen, hc, L.gen]
  | succ k ih =>
    have hkn : k<n := by omega
    let z : Rank n := ⟨k,by omega⟩
    have he : cycle z=⟨k+1,hk⟩ := by apply Fin.ext; simp [cycle,z,hkn]
    rw [← he, recurrence L (rankComp op a b) z, recurrence L b z, hc]
    change op (op (rankComp op a b) ⟨k,by omega⟩) (op a (cycle b)) =
      op a (op (op b ⟨k,by omega⟩) (cycle b))
    rw [ih (by omega)]
    exact (L.ld a (op b z) (cycle b)).symm

theorem cycle_injective {n : Nat} {a b : Rank n} (h : cycle a=cycle b) : a=b := by
  have h' := congrArg back h
  rwa [back_cycle,back_cycle] at h'

theorem rankComp_assoc {n : Nat} {op : Rank n → Rank n → Rank n}
    (L : Laws op) (a b c : Rank n) :
    rankComp op (rankComp op a b) c = rankComp op a (rankComp op b c) := by
  apply cycle_injective
  simp only [rankComp, cycle_back]
  exact rankComp_app L a b (cycle c)

theorem residueColumn_cycle {n : Nat} (b : Rank n) :
    residueColumn n (cycle b).val=b := by
  apply cycle_injective
  apply Fin.ext
  rw [cycle_val_mod]
  change (((cycle b).val+n)%(n+1)+1)%(n+1) = (cycle b).val
  rw [shifted_phase_succ (Nat.dvd_refl _), Nat.mod_eq_of_lt (cycle b).isLt]

namespace Doubling

theorem project_cycle (n : Nat) (a : Rank (2*(n+1)-1)) :
    natColumn n (cycle a).val=cycle (natColumn n a.val) := by
  apply Fin.ext
  change (cycle a).val%(n+1)=(cycle (natColumn n a.val)).val
  rw [cycle_val_mod, cycle_val_mod]
  have hdiv : n+1 ∣ 2*(n+1)-1+1 := by
    rw [show 2*(n+1)-1+1=2*(n+1) by omega,Nat.mul_comm]
    exact ⟨2,rfl⟩
  rw [Nat.mod_mod_of_dvd _ hdiv, succ_mod_fold]
  rfl

theorem project_back (n : Nat) (a : Rank (2*(n+1)-1)) :
    natColumn n (back a).val=back (natColumn n a.val) := by
  apply cycle_injective
  rw [← project_cycle, cycle_back, cycle_back]

def CoherentRows.app (R S : CoherentRows) : CoherentRows where
  a := fun e => canonical e (R.a e) (S.a e)
  adjacent := fun e => by
    apply Fin.ext
    change (canonical (e+1) (R.a (e+1)) (S.a (e+1))).val%(canonicalRank e+1) = _
    rw [canonical_adjacent,R.adjacent,S.adjacent]

def CoherentRows.comp (R S : CoherentRows) : CoherentRows where
  a := fun e => rankComp (canonical e) (R.a e) (S.a e)
  adjacent := fun e => by
    unfold rankComp
    have he :
        natColumn (canonicalRank e)
          (canonical (e+1) (R.a (e+1)) (cycle (S.a (e+1)))).val =
        canonical e (R.a e) (cycle (S.a e)) := by
      apply Fin.ext
      change (canonical (e+1) (R.a (e+1)) (cycle (S.a (e+1)))).val%(canonicalRank e+1) = _
      have hc :
          natColumn (canonicalRank e) (cycle (S.a (e+1))).val =
            cycle (natColumn (canonicalRank e) (S.a (e+1)).val) :=
        project_cycle (canonicalRank e) (S.a (e+1))
      rw [canonical_adjacent,R.adjacent,hc,S.adjacent]
    calc
      _ = back (natColumn (canonicalRank e)
          (canonical (e+1) (R.a (e+1)) (cycle (S.a (e+1)))).val) :=
        project_back (canonicalRank e) _
      _ = _ := congrArg back he

def CoherentRows.one : CoherentRows where
  a := fun e => top (canonicalRank e)
  adjacent := fun e => by
    apply Fin.ext
    change (2*(canonicalRank e+1)-1)%(canonicalRank e+1)=canonicalRank e
    have hp := pred_mod_of_dvd (q:=canonicalRank e+1) (M:=2*(canonicalRank e+1))
      (by omega) (show canonicalRank e+1 ∣ 2*(canonicalRank e+1) from ⟨2,Nat.mul_comm _ _⟩)
    simpa using hp

theorem CoherentRows.ext' {R S : CoherentRows} (h : ∀ e, R.a e=S.a e) : R=S := by
  cases R
  cases S
  cases funext h
  rfl

theorem CoherentRows.ld (R S T : CoherentRows) : R.app (S.app T)=(R.app S).app (R.app T) := by
  apply CoherentRows.ext'
  intro e
  exact (canonical_laws e).ld _ _ _

theorem CoherentRows.comp_app (R S T : CoherentRows) :
    (R.comp S).app T=R.app (S.app T) := by
  apply CoherentRows.ext'
  intro e
  exact rankComp_app (canonical_laws e) _ _ _

theorem CoherentRows.braid (R S : CoherentRows) : R.comp S=(R.app S).comp R := by
  apply CoherentRows.ext'
  intro e
  exact rankComp_braid (canonical_laws e) _ _

theorem CoherentRows.one_app (R : CoherentRows) : CoherentRows.one.app R=R := by
  apply CoherentRows.ext'
  intro e
  exact top_row (canonical_laws e) (R.a e).val (R.a e).isLt

theorem CoherentRows.app_value (R S : CoherentRows) (e : Nat) :
    (R.app S).value e=R.periodTrace.row e (S.value e) := by
  change (cycle (canonical e (R.a e) (S.a e))).val =
    (cycle (canonical e (R.a e) (residueColumn _ (cycle (S.a e)).val))).val
  rw [residueColumn_cycle]

/-- Actual critical rank of application, given finite input rank and finite
    crossing witness for the left action. -/
theorem CoherentRows.critical_app (R S : CoherentRows) {r j : Nat}
    (hr : LaverGap.HasRank S.value r)
    (hj : LaverGap.Crossing R.periodTrace r j) :
    LaverGap.HasRank (R.app S).value j := by
  have h := LaverGap.rank_transport R.periodTrace hj S.value_coherent hr
  have hval : (R.app S).value = fun e => R.periodTrace.row e (S.value e) :=
    funext (R.app_value S)
  rwa [hval]

#print axioms CoherentRows.comp_app
#print axioms CoherentRows.braid
#print axioms CoherentRows.critical_app
end Doubling
end LaverTools.FiniteLD
