import LaverTools.FiniteLD.Doubling.Correct

/-! Computable dyadic tables, exact projections, least periods and their adjacent growth. -/

namespace LaverTools.FiniteLD.Doubling

/-- One less than the cardinality of the table at level e. -/
def canonicalRank : Nat → Nat
  | 0 => 0
  | e+1 => 2*(canonicalRank e+1)-1

/-- Computes the rank-indexed table at an arbitrary finite level. -/
def canonical : (e : Nat) → Rank (canonicalRank e) → Rank (canonicalRank e) → Rank (canonicalRank e)
  | 0 => fun a _ => a
  | e+1 => doubleOp (canonicalRank e+1)

/-- The canonical level e has cardinality two to the power e. -/
theorem canonical_size (e : Nat) : canonicalRank e+1=2^e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change 2*(canonicalRank e+1)-1+1=2^(e+1)
    rw [show 2*(canonicalRank e+1)-1+1=2*(canonicalRank e+1) by omega,
      ih,Nat.pow_succ,Nat.mul_comm]

/-- The executable finite table satisfies both defining laws. -/
theorem canonical_laws (e : Nat) : Laws (canonical e) := by
  induction e with
  | zero =>
    constructor
    · intro a
      apply Fin.ext
      have h := a.isLt
      have a0 : a.val=0 := by change a.val<1 at h; omega
      have z : cycle a = first 0 := by
        simp only [cycle, canonicalRank, a0, Nat.lt_irrefl, dite_false]
      rw [z]
      exact a0
    · intros
      rfl
  | succ e ih => exact doubling ih

/-- Reduction to the preceding level is a homomorphism on ranks. -/
theorem canonical_adjacent (e : Nat) (a b : Rank (canonicalRank (e+1))) :
    (canonical (e+1) a b).val%(canonicalRank e+1) =
      (canonical e (natColumn (canonicalRank e) a.val)
        (natColumn (canonicalRank e) b.val)).val :=
  double_projection (canonical_laws e) a b

end LaverTools.FiniteLD.Doubling

namespace LaverTools.FiniteLD.Doubling

/-- A shift preserving all values of the given row. -/
def IsPeriod (row : Nat → Nat) (q : Nat) : Prop :=
  ∀ k, row (k+q)=row k

theorem Phase.isPeriod {N : Nat} {row : Nat → Nat} (S : Phase N row) :
    IsPeriod row S.period := by
  intro k
  have e : (k+S.period)%S.period=k%S.period := by
    rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
  rw [← S.repeats (k+S.period), e, S.repeats]

/-- For rank input k, the top output occurs exactly when the period divides k+1. -/
theorem Phase.topPositive {N : Nat} {row : Nat → Nat} (S : Phase N row)
    (k : Nat) : row k=N-1 ↔ S.period ∣ k+1 := by
  rw [S.top, Nat.dvd_iff_mod_eq_zero, succ_mod_fold]
  have h := Nat.mod_lt k S.pos
  constructor
  · intro e
    rw [e, show S.period-1+1=S.period by have z := S.pos; omega, Nat.mod_self]
  · intro e
    by_cases ht : k%S.period+1<S.period
    · rw [Nat.mod_eq_of_lt ht] at e
      omega
    · omega

theorem Phase.dividesEveryPositivePeriod {N q : Nat} {row : Nat → Nat}
    (S : Phase N row) (hq : 0<q) (candidate : IsPeriod row q) :
    S.period ∣ q := by
  have ppos := S.pos
  have t : row (S.period-1)=N-1 :=
    (S.top _).mpr (Nat.mod_eq_of_lt (by omega))
  have e : q-1+S.period=S.period-1+q := by omega
  have step := S.isPeriod (q-1)
  have wr := candidate (S.period-1)
  rw [e, wr, t] at step
  have rr := (S.topPositive (q-1)).mp step.symm
  simpa only [show q-1+1=q by omega] using rr

/-- A certified phase period is at most any positive period. -/
theorem Phase.leastPositive {N q : Nat} {row : Nat → Nat}
    (S : Phase N row) (hq : 0<q) (candidate : IsPeriod row q) :
    S.period ≤ q := Nat.le_of_dvd hq (S.dividesEveryPositivePeriod hq candidate)

theorem Phase.samePeriod {N : Nat} {row : Nat → Nat} (S T : Phase N row) :
    S.period=T.period :=
  Nat.le_antisymm (S.leastPositive T.pos T.isPeriod) (T.leastPositive S.pos S.isPeriod)

theorem actualRowPhase {n : Nat} {op : Rank n → Rank n → Rank n}
    (L : Laws op) (a : Rank n) :
    Nonempty (Phase (n+1) (fun k => (op a (natColumn n k)).val)) := by
  by_cases h : a.val<n
  · obtain ⟨m,_,⟨S⟩⟩ := actual_image L a h
    refine ⟨⟨m+1,by omega,S.width_dvd,?_,S.phase_top L h⟩⟩
    intro k
    have eq : natColumn m (k%(m+1))=natColumn m k :=
      Fin.ext (Nat.mod_mod _ _)
    exact congrArg Fin.val ((S.orbit _).symm.trans ((congrArg S.emb eq).trans (S.orbit _)))
  · have av := a.isLt
    have e : a=top n := Fin.ext (by simp [top]; omega)
    subst a
    refine ⟨⟨n+1,by omega,Nat.dvd_refl _,?_,?_⟩⟩
    · intro k
      have q : natColumn n (k%(n+1))=natColumn n k :=
        Fin.ext (Nat.mod_mod _ _)
      rw [q]
    · intro k
      rw [top_row L]
      rfl

def canonicalRow (e : Nat) (a : Rank (canonicalRank e)) (k : Nat) : Nat :=
  (canonical e a (natColumn (canonicalRank e) k)).val

/-- Every canonical row has a positive period dividing the table width, and it divides any positive period. -/
theorem canonical_has_least_period (e : Nat) (a : Rank (canonicalRank e)) :
    ∃ p, 0<p ∧ p ∣ 2^e ∧ IsPeriod (canonicalRow e a) p ∧
      (∀ q, 0<q → IsPeriod (canonicalRow e a) q → p ∣ q) ∧
      ∀ k, canonicalRow e a k=canonicalRank e ↔ p ∣ k+1 := by
  obtain ⟨S⟩ := actualRowPhase (canonical_laws e) a
  have d := S.divides
  have dd := (congrArg (fun z => S.period ∣ z) (canonical_size e)).mp d
  exact ⟨S.period,S.pos,dd,S.isPeriod,(fun _ h k => S.dividesEveryPositivePeriod h k),S.topPositive⟩

end LaverTools.FiniteLD.Doubling
namespace LaverTools.FiniteLD.Doubling

theorem phase_unique_rebase {N : Nat} {r s : Nat → Nat}
    (P : Phase N r) (Q : Phase N s) (same : ∀ k, r k=s k) :
    P.period=Q.period := by
  have e : r=s := funext same
  subst s
  exact P.samePeriod Q

theorem descending_row {N a : Nat} (h : a<2*N-1) (b : Nat) :
    descend N (2*N-1) a b=extension a (descend N (2*N-1-(a+1))) b := by
  let f := 2*N-1-(a+1)
  have live : f<2*N-1 := by dsimp [f]; omega
  have eq : 2*N-1-(f+1)=a := by dsimp [f]; omega
  have born := commits_new live b
  rw [eq] at born
  have hstay : 2*N-1-(f+1)≤a := by omega
  have stay := later_keeps_committed hstay (2*N-1-(f+1)) b
  have e : f+1+(2*N-1-(f+1))=2*N-1 := by omega
  rw [e] at stay
  exact stay.trans born

/-- For a non-top doubled row, the least period stays or doubles relative to its projected row. -/
theorem period_adjacent {n : Nat} {op : Rank n → Rank n → Rank n}
    (L : Laws op) (a : Rank (2*(n+1)-1)) (ha : a.val<2*(n+1)-1)
    (old : Phase (n+1) (fun k => (op (natColumn n a.val) (natColumn n k)).val))
    (new : Phase (2*(n+1)) (fun k =>
      (doubleOp (n+1) a (natColumn (2*(n+1)-1) k)).val)) :
    new.period=old.period ∨ new.period=2*old.period := by
  let N := n+1
  let f := 2*N-1-(a.val+1)
  let T := descend N f
  have S := old_support L
  have P := prefix_partial (Nat.zero_lt_succ n) S f (by dsimp [f]; omega)
  have cut : 2*N-1-f=a.val+1 := by dsimp [f]; omega
  change Partial N (2*N-1-f) (oldLow op) T at P
  rw [cut] at P
  have phase : ∀ k, walk ((a.val+1)%N) (fun x => oldLow op x ((a.val+1)%N)) k=N-1 ↔
      k%old.period=old.period-1 := by
    intro k
    rw [old_walk L]
    exact old.top k
  obtain ⟨Q, dis⟩ := extension_phase (Nat.zero_lt_succ n) old.pos old.divides ha P.upper phase
  have all := full_partial (Nat.zero_lt_succ n) S
  have width : 2*N-1+1=2*N := by dsimp [N]; omega
  have shared (k : Nat) :
      (doubleOp N a (natColumn (2*N-1) k)).val=extension a.val T k := by
    let b := natColumn (2*N-1) k
    have bv : b.val<2*N := Nat.lt_of_lt_of_eq b.isLt width
    have nb : a.val<2*N := by omega
    have z : (doubleOp N a b).val=descend N (2*N-1) a.val b.val :=
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq (all.bound _ _ (Nat.zero_le a.val) nb bv) width.symm)
    change (doubleOp N a b).val=extension a.val T k
    rw [z, descending_row ha b.val]
    change extension a.val T (k%(2*N-1+1))=extension a.val T k
    have e : k%(2*N-1+1)=k%(2*N) := congrArg (k%·) width
    rw [e]
    calc
      extension a.val T (k%(2*N)) =
          extension a.val T ((k%(2*N))%Q.period) := (Q.repeats _).symm
      _ = extension a.val T (k%Q.period) := by rw [Nat.mod_mod_of_dvd _ Q.divides]
      _ = extension a.val T k := Q.repeats _
  have eq := phase_unique_rebase new Q shared
  rw [eq]
  exact dis

end LaverTools.FiniteLD.Doubling


namespace LaverTools.FiniteLD.Doubling

/-- Canonical proof-selected phase; computation of the finite table does
not use this choice. Its period is uniquely characterized above. -/
noncomputable def canonicalPhase (e : Nat) (a : Rank (canonicalRank e)) :
    Phase (canonicalRank e+1) (canonicalRow e a) :=
  Classical.choice (actualRowPhase (canonical_laws e) a)

def Phase.changeWidth {N M : Nat} {row : Nat → Nat} (P : Phase N row) (width : N=M) :
    Phase M row where
  period := P.period
  pos := P.pos
  divides := (congrArg (fun w => P.period ∣ w) width).mp P.divides
  repeats := P.repeats
  top := by intro k; rw [← width]; exact P.top k

theorem canonical_phase_step (e : Nat) (a : Rank (canonicalRank (e+1)))
    (ha : a.val<canonicalRank (e+1)) :
    let old := canonicalPhase e (natColumn (canonicalRank e) a.val)
    let new := canonicalPhase (e+1) a
    new.period=old.period ∨ new.period=2*old.period := by
  let old := canonicalPhase e (natColumn (canonicalRank e) a.val)
  let rawNew := canonicalPhase (e+1) a
  have w : canonicalRank (e+1)+1=2*(canonicalRank e+1) := by
    change 2*(canonicalRank e+1)-1+1=2*(canonicalRank e+1)
    omega
  exact period_adjacent (canonical_laws e) a ha old (rawNew.changeWidth w)

noncomputable def firstPhase : (e : Nat) → Phase (canonicalRank e+1)
    (canonicalRow e (first (canonicalRank e))) :=
  fun e => canonicalPhase e (first (canonicalRank e))

/-- Adjacent first-row periods differ by a factor of one or two. -/
theorem first_phase_stay_or_double (e : Nat) :
    (firstPhase (e+1)).period=(firstPhase e).period ∨
      (firstPhase (e+1)).period=2*(firstPhase e).period := by
  have h : (first (canonicalRank (e+1))).val<canonicalRank (e+1) := by
    change 0<2*(canonicalRank e+1)-1
    omega
  have s := canonical_phase_step e (first (canonicalRank (e+1))) h
  have z : natColumn (canonicalRank e) (first (canonicalRank (e+1))).val =
      first (canonicalRank e) := natColumn_zero _
  dsimp only at s
  rw [z] at s
  exact s

end LaverTools.FiniteLD.Doubling

namespace LaverTools.FiniteLD.Doubling

/-- A classical positive-column index j is terminal residue zero iff the
least period divides j. The positive guard avoids identifying j−1 with 0
at j=0; operational zero residue is represented by index N. -/
theorem canonical_zero_iff {e j : Nat} (hj : 0<j) (a : Rank (canonicalRank e)) :
    (cycle (canonical e a (natColumn (canonicalRank e) (j-1)))).val=0 ↔
      (canonicalPhase e a).period ∣ j := by
  let c := canonical e a (natColumn (canonicalRank e) (j-1))
  have z : (cycle c).val=0 ↔ c.val=canonicalRank e := by
    have cv := c.isLt
    by_cases lt : c.val<canonicalRank e
    · simp [cycle,lt]
      omega
    · have e : c.val=canonicalRank e := by omega
      simp [cycle,first,e]
  change (cycle c).val=0 ↔ (canonicalPhase e a).period ∣ j
  rw [z]
  have h := (canonicalPhase e a).topPositive (j-1)
  simpa only [canonicalRow, c, show canonicalRank e+1-1=canonicalRank e by omega,
    show j-1+1=j by omega] using h

end LaverTools.FiniteLD.Doubling
