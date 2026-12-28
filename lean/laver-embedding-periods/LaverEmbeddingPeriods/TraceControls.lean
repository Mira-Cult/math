import LaverEmbeddingPeriods.TraceEnd

/-! Exact finite sanity models and an obstruction to replacing the
untruncated last equality by the clipped product returning identity.
These are not models of the large-cardinal hypotheses. -/
set_option autoImplicit false
open LaverTools.FiniteLD
open LaverTools.FiniteLD.Doubling
open LaverCopy.Canonical

namespace LaverCopy.Trace.Controls

variable {n : Nat}

/-- Retain the strict prefix of the action. From the first clip onward
continue as n,n+1,… so the whole map strictly preserves proper inputs. -/
noncomputable def observe (x : Row n) (i : Nat) :=
  if i < pLevel x n then action n x i else n+(i-pLevel x n)

theorem observe_strict (x : Row n) {i k : Nat} (ik : i < k) (kn : k < n) :
    observe x i < observe x k := by
  unfold observe
  by_cases h : k < pLevel x n
  · rw [ite_eq_left h,ite_eq_left (Nat.lt_trans ik h)]
    exact (actionLaws n).strict x ik kn ((clip x k (Nat.le_of_lt kn)).mpr h)
  · rw [ite_eq_right h]
    by_cases p : i < pLevel x n
    · rw [ite_eq_left p]
      have lo := (clip x i (by omega)).mpr p
      omega
    · rw [ite_eq_right p]; omega

theorem value (x y : Row n) : critical (canonical n x y) =
    action n x (critical y) :=
  (actionLaws n).2.2.2.2.2.1 _ _

theorem represents (x : Row n) :
    Represents (canonical n) (top (canonicalRank n)) (· ≤ ·) critical n x (observe x) := by
  constructor
  · intro y z hy hz
    have yn := (critical_proper _).mpr hy
    have zn := (critical_proper _).mpr hz
    constructor
    · intro le
      exact Nat.le_of_not_gt (fun lt => Nat.not_le_of_gt (observe_strict x lt yn) le)
    · intro le
      rcases Nat.eq_or_lt_of_le le with eq|lt
      · rw [eq]; exact Nat.le_refl _
      · exact Nat.le_of_lt (observe_strict x lt zn)
  · intro y _
    have hi := critical_le y
    rw [value]
    unfold observe
    split
    next yes =>
      right
      exact ⟨Nat.not_le_of_gt ((clip x _ hi).mpr yes),rfl⟩
    next no =>
      left
      have hi' : action n x (critical y) ≤ n := critical_le _
      have lo := Nat.le_of_not_gt (fun lt => no ((clip x _ hi).mp lt))
      exact ⟨Nat.le_add_right _ _, Nat.le_antisymm hi' lo⟩

theorem threshold (x : Row n) {i : Nat} (le : i ≤ n) :
    observe x i = n ↔ i = pLevel x n := by
  unfold observe
  split
  next yes =>
    have lo := (clip x i le).mpr yes
    omega
  next no => omega

theorem identity (x : Row n) : critical x = n ↔ x = top (canonicalRank n) := by
  constructor
  · intro eq
    exact Classical.byContradiction (fun ne => Nat.ne_of_lt ((critical_proper x).mpr ne) eq)
  · intro eq
    have no := Nat.le_of_not_gt (fun lt => (critical_proper x).mp lt eq)
    exact Nat.le_antisymm (critical_le x) no

def ht (x : Row n) := canonicalRank n - x.val

theorem drop (x : Row n) (ne : x ≠ top (canonicalRank n)) :
    ht (canonical n x (gen n)) < ht x := by
  have h : x.val < canonicalRank n :=
    Nat.lt_of_le_of_ne (Nat.le_of_lt_succ x.isLt) (fun e => ne (Fin.ext e))
  have larger := growth (canonical_laws n) x (gen n) h
  unfold ht
  omega

/-- The last right image stays untruncated in this sequence. -/
noncomputable def route (n l i : Nat) :=
  if i ≤ l then critical (rightPower n i)
  else observe (gen n) (critical (rightPower n l))

theorem begin_route (n l : Nat) : critical (gen n) = route n l 0 := by
  rw [route,ite_eq_left (Nat.zero_le l)]
  rfl

theorem before {l : Nat} (ok : rightPower n l ≠ top (canonicalRank n)) :
    ∀ i, i ≤ l → ¬ n ≤ route n l i := by
  intro i le
  rw [route,ite_eq_left le]
  exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt ((actionLaws n).earlier (gen n) le)
    ((critical_proper _).mpr ok))

theorem move {l : Nat} (ok : rightPower n l ≠ top (canonicalRank n)) :
    ∀ i, i ≤ l → observe (gen n) (route n l i) = route n l (i+1) := by
  intro i le
  rw [route, ite_eq_left le]
  rcases Nat.eq_or_lt_of_le le with eq|lt
  · subst i
    rw [route,ite_eq_right (Nat.not_le_of_gt (Nat.lt_succ_self _))]
  · have sv : action n (gen n) (critical (rightPower n i))
        = critical (rightPower n (i+1)) := (actionLaws n).step _ _
    have bound := before ok _ lt
    rw [route,ite_eq_left (show i+1 ≤ l from lt)] at bound
    have hyp := (clip (gen n) _ (critical_le (rightPower n i))).mp
      (Nat.lt_of_not_ge (by rw [sv]; exact bound))
    rw [route,ite_eq_left (show i+1 ≤ l from lt),observe,ite_eq_left hyp,sv]

theorem exact_last {l : Nat} :
    route n l (l+1) = n ↔ critical (rightPower n l) = pLevel (gen n) n := by
  rw [route,ite_eq_right (Nat.not_le_of_gt (Nat.lt_succ_self l))]
  exact threshold (gen n) (critical_le _)

theorem instantiate {l : Nat} (ok : rightPower n l ≠ top (canonicalRank n))
    (last : route n l (l+1)=n) :
    ∃ k, 1 ≤ k ∧ 2^g l ≤ (firstPhase k).period :=
  finiteTrace (rel:=(· ≤ ·)) (C:=@critical n) (cap:=n) (J:=observe (gen n))
    Nat.lt Nat.lt_wfRel.wf ht drop (fun x => top_row (canonical_laws n) x.val x.isLt)
    (canonical_laws n).ld (fun _ _ _ => Nat.le_trans) (Nat.le_refl _) identity
    (fun x _ => ⟨_,represents x⟩) (represents (gen n))
    l (route n l) (begin_route n l) (move ok) (before ok) last

theorem index_of_last {x y : Row n} {F : Nat → Nat}
    (H : Represents (canonical n) (top (canonicalRank n)) (· ≤ ·) critical n x F)
    (proper : y ≠ top (canonicalRank n)) (last : F (critical y) = n) :
    critical y = pLevel x n := by
  have eq := (H.cut identity (Nat.le_refl _) y proper).mpr (Nat.le_of_eq last.symm)
  have lo := (test x y n (Nat.le_refl _)).mp (Nat.le_of_eq ((identity _).mpr eq).symm)
  apply Nat.le_antisymm _ lo
  apply Nat.le_of_not_gt
  intro bad
  have pn := Nat.lt_trans bad ((critical_proper _).mpr proper)
  let z := rep n (pLevel x n)
  have cz : critical z = pLevel x n := rep_critical (Nat.le_of_lt pn)
  have nz := (critical_proper _).mp (Nat.lt_of_le_of_lt (Nat.le_of_eq cz) pn)
  have hi := (test x z n (Nat.le_refl _)).mpr (Nat.le_of_eq cz.symm)
  have ti := (identity _).mp (Nat.le_antisymm (critical_le _) hi)
  have sent := (H.cut identity (Nat.le_refl _) _ nz).mp ti
  have rev := (H.1 y z proper nz).mp (Nat.le_trans (Nat.le_of_eq last) sent)
  exact Nat.not_le_of_gt bad (Nat.le_trans rev (Nat.le_of_eq cz))

theorem exact_possible (x y : Row n) (proper : y ≠ top (canonicalRank n)) :
    (∃ F, Represents (canonical n) (top (canonicalRank n)) (· ≤ ·) critical n x F ∧
        F (critical y)=n) ↔ critical y = pLevel x n := by
  constructor
  · rintro ⟨_,H,last⟩
    exact index_of_last H proper last
  · intro eq
    exact ⟨_,represents x,(threshold x (critical_le y)).mpr eq⟩

/-- One proper dyadic input followed by one clipped dyadic input
certifies the exact period exponent. -/
theorem twoCells (k : Nat) (le : k+1 ≤ n)
    (lo : canonical n (gen n) (rep n k) ≠ top (canonicalRank n))
    (hi : canonical n (gen n) (rep n (k+1)) = top (canonicalRank n)) :
    pLevel (gen n) n = k+1 := by
  have a := (clip (gen n) k (Nat.le_of_succ_le le)).mp ((critical_proper _).mpr lo)
  have b := (test (gen n) (rep n (k+1)) n (Nat.le_refl _)).mp
    (Nat.le_of_eq ((identity _).mpr hi).symm)
  rw [rep_critical le] at b
  exact Nat.le_antisymm b a

theorem positive :
    rightPower 3 2 ≠ top (canonicalRank 3) ∧ route 3 2 3 = 3 ∧
    (∃ k, 1 ≤ k ∧ 2^g 2 ≤ (firstPhase k).period) := by
  have ok : rightPower 3 2 ≠ top (canonicalRank 3) := by decide +kernel
  have crit : critical (rightPower 3 2)=2 := by
    have eq : (rightPower 3 2).val+1=2^2 := by decide +kernel
    rw [critical,eq,val2_pow]
  have p : pLevel (gen 3) 3 = 2 := twoCells 1 (by decide)
    (by decide +kernel) (by decide +kernel)
  have last : route 3 2 3 = 3 := exact_last.mpr (crit.trans p.symm)
  exact ⟨ok,last,instantiate ok last⟩

set_option maxHeartbeats 1500000 in
theorem negative :
    rightPower 5 3 ≠ top (canonicalRank 5) ∧
    rightPower 5 4 = top (canonicalRank 5) ∧
    critical (rightPower 5 3)=4 ∧ route 5 3 4 = 6 ∧
    (firstPhase 5).period=8 ∧ (firstPhase 5).period < 2^(g 3) ∧
    (¬∃ F, Represents (canonical 5) (top (canonicalRank 5)) (· ≤ ·) critical 5 (gen 5) F ∧
        F (critical (rightPower 5 3)) = 5) := by
  have ok : rightPower 5 3 ≠ top (canonicalRank 5) := by decide +kernel
  have clip4 : rightPower 5 4 = top (canonicalRank 5) := by decide +kernel
  have crit : critical (rightPower 5 3)=4 := by
    have eq : (rightPower 5 3).val+1=2^4 := by decide +kernel
    rw [critical,eq,val2_pow]
  have p : pLevel (gen 5) 5 = 3 := twoCells 2 (by decide)
    (by decide +kernel) (by decide +kernel)
  have last : route 5 3 4 = 6 := by
    rw [route,ite_eq_right (by decide : ¬ (4:Nat) ≤ 3),crit,observe,p]
    decide
  have low : (firstPhase 5).period=8 := by rw [generator_period,p]
  refine ⟨ok,clip4,crit,last,low,?_,?_⟩
  · rw [low]; decide
  · rw [exact_possible _ _ ok,crit,p]; decide

#check exact_possible
#print axioms exact_possible
#check positive
#print axioms positive
#check negative
#print axioms negative

universe u

/-- The negative control is not just a failure of our chosen finite
observation rule. Any realization respecting all rows' order and
clipping would contradict the actual canonical period at A₅ if its
distinguished last image were the cutoff. -/
theorem no_rescue {Y : Type u} (rel : Y → Y → Prop)
    (trans : ∀ a b d, rel a b → rel b d → rel a d)
    (C : Row 5 → Y) (F : Row 5 → Y → Y) (cap : Y)
    (order : ∀ x y z, y ≠ top (canonicalRank 5) → z ≠ top (canonicalRank 5) →
      (rel (F x (C y)) (F x (C z)) ↔ rel (C y) (C z)))
    (clipped : ∀ x y, y ≠ top (canonicalRank 5) →
      (canonical 5 x y = top (canonicalRank 5) ↔ rel cap (F x (C y))))
    (refl : rel cap cap) :
    F (gen 5) (C (rightPower 5 3)) ≠ cap := by
  intro last
  obtain ⟨ok,_,_,_,_,low,_⟩ := negative
  exact Nat.not_le_of_gt low (ranked 5 3 rel trans C F cap order clipped refl ok last)

#print axioms no_rescue

end LaverCopy.Trace.Controls
