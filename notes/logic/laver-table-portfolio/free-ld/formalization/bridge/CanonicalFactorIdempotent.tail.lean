namespace LaverTools.FiniteLD.Doubling

theorem rankComp_idempotent_iff {n : Nat} {op : Rank n→Rank n→Rank n}
    (L : Laws op) (a : Rank n) :
    rankComp op a a=a ↔ op a a=top n := by
  constructor
  · intro he
    by_cases ha : a.val<n
    · by_cases hc : (op a a).val<n
      · have hh := (rankComp_braid L a a).symm.trans he
        have hz := congrArg cycle hh
        change cycle (rankComp op (op a a) a)=cycle a at hz
        rw [rankComp,cycle_back] at hz
        have h1 := growth L a a ha
        have h2 := growth L (op a a) (cycle a) hc
        rw [hz] at h2
        have h3 : (cycle a).val=a.val+1 := by simp [cycle,ha]
        omega
      · exact Fin.ext (by have := (op a a).isLt; simp [top]; omega)
    · have hh : a=top n := Fin.ext (by have := a.isLt; simp [top]; omega)
      rw [hh,rank_right_top L]
  · intro he
    rw [rankComp_braid L a a,he,rankComp_one_left L]

theorem residueColumn_one (n : Nat) : residueColumn n 1=first n := by
  apply Fin.ext
  change (1+n)%(n+1)=0
  rw [Nat.add_comm, Nat.mod_self]

theorem residueColumn_two {n : Nat} (hn : 1<n) :
    residueColumn n 2=cycle (first n) := by
  apply Fin.ext
  change (2+n)%(n+1)=(cycle (first n)).val
  have hh : 2+n=n+1+1 := by omega
  rw [hh,Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod]
  simp [cycle,first, Nat.mod_eq_of_lt (by omega : 1<n+1), show 0<n by omega]

theorem penultimate_period_zero {e r : Nat} {a : Rank (canonicalRank e)}
    (P : ExactRowPeriod (canonical e) a (2^r))
    (ha : a.val+1=canonicalRank e) : r=0 := by
  have htop : canonical e a (first (canonicalRank e))=top (canonicalRank e) := by
    have hg := growth (canonical_laws e) a (first _) (by omega)
    have hb := (canonical e a (first (canonicalRank e))).isLt
    exact Fin.ext (by simp [top]; omega)
  have hz : residueRow (canonical e) a 1=0 := by
    unfold residueRow
    rw [residueColumn_one,htop]
    simp [cycle,top,first]
  have he := (P.residue_zero 1).mp hz
  by_cases h : r=0
  · exact h
  · have hp := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega : 1≤r)
    rw [Nat.mod_eq_of_lt (by omega : 1<2^r)] at he
    omega

/-- The lower lift of the top-minus-two residue cannot be idempotent.
    Its successor row has exact dyadic period two, so its own second
    column is nonzero, and its period cannot divide a residue 2 mod 4. -/
theorem lower_lift_not_idempotent (e : Nat) (he : 2≤e)
    (a : Rank (canonicalRank (e+1))) (ha : (cycle a).val=2^e-2)
    (hmod : (cycle a).val%4=2) :
    rankComp (canonical (e+1)) a a≠a := by
  let M := 2^e
  have hM : 4≤M := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) he
  have hsizelo : canonicalRank e+1=M := canonical_size e
  have hsizehi : canonicalRank (e+1)+1=2*M := by
    rw [canonical_size,Nat.pow_succ,Nat.mul_comm]
  let b := cycle a
  let b0 := natColumn (canonicalRank e) b.val
  have hb : b.val=M-2 := ha
  have hb0 : b0.val=M-2 := by
    change b.val%(canonicalRank e+1)=_
    rw [hb,hsizelo,Nat.mod_eq_of_lt (by omega)]
  -- Note b is the successor of a; its rank is the *residue* of a.
  -- Its own residue is M-1, and b0 is the lower penultimate rank.
  have hpen : b0.val+1=canonicalRank e := by omega
  obtain ⟨r,_,P⟩ := canonical_exact_period e b0
  obtain ⟨s,_,Q⟩ := canonical_exact_period (e+1) b
  have hr := penultimate_period_zero P hpen
  have hadj := canonical_exact_adjacent b P Q
  rw [hr] at hadj
  have hbcycle : (cycle b).val=M-1 := by
    rw [cycle_val_mod,hb,Nat.mod_eq_of_lt (by omega)]
    omega
  have hz1 : residueRow (canonical (e+1)) b 1≠0 := by
    unfold residueRow
    rw [residueColumn_one,(canonical_laws (e+1)).gen]
    rw [cycle_val_mod,hbcycle,Nat.mod_eq_of_lt (by omega)]
    omega
  have hs : s=1 := by
    rcases hadj with hs | hs
    · rw [hs] at Q
      exact False.elim (hz1 ((Q.residue_zero 1).mpr (by decide)))
    · exact hs
  have hodd : (cycle b).val%2=1 := by
    rw [hbcycle]
    have hd : 2∣M := by
      change 2^1∣2^e
      exact Nat.pow_dvd_pow 2 (by omega)
    exact pred_mod_of_dvd (by omega) hd
  have hbb : residueRow (canonical (e+1)) b (cycle b).val≠0 := by
    intro hz
    have hh := (Q.residue_zero _).mp hz
    rw [hs] at hh
    change (cycle b).val%2=0 at hh
    omega
  have h2 : residueRow (canonical (e+1)) a 2≠0 := by
    unfold residueRow at *
    rw [residueColumn_two (by omega),recurrence (canonical_laws (e+1)),
      (canonical_laws (e+1)).gen]
    change (cycle (canonical (e+1) b b)).val≠0
    rwa [residueColumn_cycle] at hbb
  obtain ⟨t,_,T⟩ := canonical_exact_period (e+1) a
  have ht : 2≤t := by
    by_cases hh : 2≤t
    · exact hh
    · have hd : 2^t ∣ 2 := by
        change 2^t∣2^1
        exact Nat.pow_dvd_pow 2 (by omega)
      exact False.elim (h2 ((T.residue_zero 2).mpr (Nat.dvd_iff_mod_eq_zero.mp hd)))
  intro hid
  have hzero := (rankComp_idempotent_iff (canonical_laws (e+1)) a).mp hid
  have hreszero : residueRow (canonical (e+1)) a (cycle a).val=0 := by
    unfold residueRow
    rw [residueColumn_cycle,hzero]
    simp [cycle,top,first]
  have hres := (T.residue_zero _).mp hreszero
  have hd : 4∣2^t := by change 2^2∣2^t; exact Nat.pow_dvd_pow 2 ht
  have hh := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans hd (Nat.dvd_iff_mod_eq_zero.mpr hres))
  omega

#print axioms lower_lift_not_idempotent
end LaverTools.FiniteLD.Doubling

namespace LaverTools.FiniteLD.Doubling

theorem finite_rankComp_adjacent (e : Nat) (a b : Rank (canonicalRank (e+1))) :
    natColumn (canonicalRank e) (rankComp (canonical (e+1)) a b).val =
      rankComp (canonical e) (natColumn (canonicalRank e) a.val) (natColumn (canonicalRank e) b.val) := by
  unfold rankComp
  have he :
      natColumn (canonicalRank e) (canonical (e+1) a (cycle b)).val =
      canonical e (natColumn (canonicalRank e) a.val) (cycle (natColumn (canonicalRank e) b.val)) := by
    apply Fin.ext
    change (canonical (e+1) a (cycle b)).val%(canonicalRank e+1)=_
    have hc : natColumn (canonicalRank e) (cycle b).val=cycle (natColumn (canonicalRank e) b.val) :=
      project_cycle (canonicalRank e) b
    rw [canonical_adjacent,hc]
  calc
    _ = back (natColumn (canonicalRank e) (canonical (e+1) a (cycle b)).val) :=
      project_back (canonicalRank e) _
    _ = _ := congrArg back he

theorem finite_residue_adjacent (e : Nat) (a : Rank (canonicalRank (e+1))) :
    (cycle (natColumn (canonicalRank e) a.val)).val=(cycle a).val%2^e := by
  have hh := congrArg (fun x : Rank (canonicalRank e) => x.val) (project_cycle (canonicalRank e) a)
  change (cycle a).val%(canonicalRank e+1)=(cycle (natColumn (canonicalRank e) a.val)).val at hh
  exact hh.symm.trans (congrArg (fun w : Nat => (cycle a).val%w) (canonical_size e))

/-- The only composition idempotent of residue 2 mod 4 at width 2^e is
    the top-minus-two residue. This specialized uniqueness is enough for
    the high-factor existence argument. -/
theorem canonical_idempotent_res2_unique (e : Nat) (he : 2≤e)
    (a : Rank (canonicalRank e)) (ha : (cycle a).val%4=2)
    (hid : rankComp (canonical e) a a=a) :
    (cycle a).val=2^e-2 := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases hsmall : e=1
    · subst e
      have hb : (cycle a).val<4 := (cycle a).isLt
      change (cycle a).val=2
      rw [Nat.mod_eq_of_lt hb] at ha
      exact ha
    · have he' : 2≤e := by omega
      let M := 2^e
      let b := natColumn (canonicalRank e) a.val
      have hM : 4≤M := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) he'
      have hb : (cycle b).val=(cycle a).val%M := finite_residue_adjacent e a
      have hmod : (cycle b).val%4=2 := by
        rw [hb,Nat.mod_mod_of_dvd]
        · exact ha
        · change 2^2∣2^e
          exact Nat.pow_dvd_pow 2 he'
      have hbid : rankComp (canonical e) b b=b := by
        have hh := finite_rankComp_adjacent e a a
        rw [hid] at hh
        exact hh.symm
      have hval := ih he' b hmod hbid
      rw [hb] at hval
      change (cycle a).val%M=M-2 at hval
      have hbound : (cycle a).val<2*M := by
        have hh := canonical_size (e+1)
        rw [Nat.pow_succ,Nat.mul_comm] at hh
        exact Nat.lt_of_lt_of_eq (cycle a).isLt hh
      by_cases hlow : (cycle a).val<M
      · rw [Nat.mod_eq_of_lt hlow] at hval
        exact False.elim (lower_lift_not_idempotent e he' a hval ha hid)
      · have hge : M≤(cycle a).val := by omega
        rw [Nat.mod_eq_sub_mod hge,Nat.mod_eq_of_lt (by omega)] at hval
        change (cycle a).val=2^(e+1)-2
        rw [Nat.pow_succ,Nat.mul_comm]
        change (cycle a).val=2*M-2
        omega

#print axioms canonical_idempotent_res2_unique
end LaverTools.FiniteLD.Doubling
