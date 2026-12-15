import PACompare
/-! Compute an index for a given canonical CNF. The bound on the vector
length is obtained by traversing this CNF's list of exponents. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib.Powers
open BeeperPA.Ordinal Chart

def width (f : RawE0 → Nat) : RawE0 → Nat
  | .zero => 0
  | .cons a b => width f b + f a + 1

def locate : Nat → RawE0 → Nat
  | 0, t => tally .zero t
  | n+1, t => Coeff.pack (fun i => tally (mark n i).val t) (width (locate n) t)

theorem fits {n : Nat} (prev : ∀ a : E0, a < E0.tau (n+2) → mark n (locate n a.val) = a)
    (a : RawE0) (nf : a.isCNF = true)
    (small : Rank.L a (.cons (E0.tau (n+2)).val .zero))
    (i : Nat) (l : width (locate n) a ≤ i) : tally (mark n i).val a = 0 := by
  induction a with
  | zero => rfl
  | cons e t _ ih =>
    have u : Rank.L e (E0.tau (n+2)).val := Rank.under small
    have v : Rank.L t (.cons (E0.tau (n+2)).val .zero) := by
      have h := RawE0.cnf_tail_exp_le e t nf _ u
      cases t with
      | zero => rfl
      | cons r _ => exact Rank.left _ _ ((Bool.and_eq_true_iff.mp h).1)
    have q := prev ⟨e,(E0.isCNF_tail nf).1⟩ u
    rw [width] at l
    have unequal : (mark n i).val ≠ e := by
      intro he
      have g := sameLabel (linear n) (sheet n) ((Subtype.ext he).trans q.symm)
      change i = locate n e at g
      omega
    simp [tally,unequal,ih (E0.isCNF_tail nf).2 v (by omega)]

theorem recovered (n : Nat) (a : E0) (b : a < E0.tau (n+2)) :
    mark n (locate n a.val) = a := by
  induction n generalizing a with
  | zero =>
    change mono 0 (coeff a 0) = a
    apply Chart.ext
    intro j
    rw [monomial]
    split
    · subst j; rfl
    next u =>
      by_cases p : 0 < coeff a j
      · exact (u (oneTiny ((cut_iff a 1).mp b _ p))).elim
      omega
  | succ n ih =>
    apply Chart.ext
    intro j
    by_cases p : j < E0.tau (n+2)
    · obtain ⟨i,rfl⟩ := (sheet n).onto _ p
      change coeff (polynomial (sheet n) _ _) _ = _
      rw [evaluate (linear n)]
      exact Coeff.covers (fun k => tally (mark n k).val a.val) _
        (fits ih a.val a.property b) i
    have z (t : E0) (h : t < E0.tau (n+1+2)) : coeff t j = 0 :=
      Nat.eq_zero_of_not_pos (fun s => p ((cut_iff t (E0.tau (n+2))).mp h _ s))
    exact (z _ ((sheet _).bound _)).trans (z _ b).symm

theorem nilLabel (n : Nat) : mark n 0 = 0 := by
  cases n <;> rfl

theorem finiteLabel (n i : Nat) :
    mark (n+1) (Aperture.Batch.encode i 0) = mono 0 i := by
  apply Chart.ext
  intro a
  rw [monomial]
  by_cases h : a < E0.tau (n+2)
  · obtain ⟨j,rfl⟩ := (sheet n).onto _ h
    change coeff (polynomial (sheet n) _ _) _ = if mark n j = 0 then i else 0
    rw [evaluate (linear n)]
    cases j with
    | zero => simp [nilLabel]
    | succ j =>
      have k : mark n (j+1) ≠ 0 := by
        intro he
        have := sameLabel (linear n) (sheet n) (he.trans (nilLabel n).symm)
        omega
      simp [Coeff.at_next,k]
  have w : coeff (mark (n+1) (Aperture.Batch.encode i 0)) a = 0 :=
    Nat.eq_zero_of_not_pos (fun t => h ((cut_iff _ (E0.tau (n+2))).mp ((sheet _).bound _) _ t))
  have l : a ≠ 0 := fun s => h (by rw [s,←nilLabel n];exact (sheet n).bound 0)
  rw [w,ite_eq_right l]

#print axioms locate
#print axioms recovered
#print axioms finiteLabel
end PALogic.Spec.PA.Unary.Fib.Powers
