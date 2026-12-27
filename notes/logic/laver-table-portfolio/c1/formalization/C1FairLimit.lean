import Lean
import C1DirectLimit
import C1Elementarity

namespace C1FairLimit
open C1DirectLimit
universe u
variable {α : Type u}
variable (op : α → α → α)
variable (ld : ∀ a b c : α, op a (op b c) = op (op a b) (op a c))
variable (cancel : ∀ a b c : α, op a b = op a c → b = c)

def maps (s : Nat → α) : Nat → α → α := fun i a => op (s i) a
include ld in
theorem maps_hom (s : Nat → α) (i : Nat) (a b : α) :
    maps op s i (op a b) = op (maps op s i a) (maps op s i b) :=
  ld _ _ _
include cancel in
theorem maps_inj (s : Nat → α) (i : Nat) : Function.Injective (maps op s i) :=
  fun _ _ h => cancel _ _ _ h

def Fair (s : Nat → α) : Prop :=
  ∀ i a, ∃ j : Nat, i≤j ∧ s j = trans (maps op s) i j a

variable (s : Nat → α)
def Q := Limit (maps op s)
def qMul : Q op s → Q op s → Q op s :=
  mul (maps op s) op (maps_hom op ld s)
def qIncl : Nat → α → Q op s := incl (maps op s)
theorem q_ld (a b c : Q op s) :
    qMul op ld s a (qMul op ld s b c) =
      qMul op ld s (qMul op ld s a b) (qMul op ld s a c) :=
  limit_ld _ _ _ ld a b c
include cancel in
theorem q_cancel (a b c : Q op s) :
    qMul op ld s a b = qMul op ld s a c → b = c :=
  limit_cancel _ (maps_inj op cancel s) _ _ cancel a b c

theorem qIncl_next (i : Nat) (a : α) :
    qIncl op s i a = qIncl op s (i+1) (op (s i) a) := by
  have h := incl_advance (maps op s) (Nat.le_succ i) a
  have he : trans (maps op s) i (i+1) a = op (s i) a := by
    have hs : i+1-i=1 := by omega
    simp [C1DirectLimit.trans,hs,advance,maps]
  rw [he] at h
  exact h

theorem finite_common_stage (n lower : Nat) (env : Fin n → Q op s) :
    ∃ i : Nat, lower≤i ∧ ∀ k, ∃ b : α, qIncl op s i b = env k := by
  induction n generalizing lower with
  | zero =>
    exact ⟨lower,Nat.le_refl _,fun k => Fin.elim0 k⟩
  | succ n ih =>
    obtain ⟨i,hi,a,ha⟩ := exists_at_after (maps op s) (env 0) lower
    obtain ⟨j,hij,h⟩ := ih i (fun k => env k.succ)
    refine ⟨j,by omega,?_⟩
    intro k
    refine Fin.cases ?_ (fun l => h l) k
    exact ⟨trans (maps op s) i j a,
      (incl_advance (maps op s) hij a).symm.trans ha⟩

theorem fair_finite_range (fair : Fair op s) :
    C1Elementarity.FiniteRange (qMul op ld s) := by
  intro a n env
  obtain ⟨i,x,hx⟩ := exists_at (maps op s) a
  obtain ⟨j,hij,envj⟩ := finite_common_stage op s n i env
  let y := trans (maps op s) i j x
  obtain ⟨k,hjk,hs⟩ := fair j y
  have ha : qIncl op s k (s k) = a := by
    rw [hs]
    exact (incl_advance (maps op s) hjk y).symm.trans
      ((incl_advance (maps op s) hij x).symm.trans hx)
  let r := qIncl op s (k+1) (s k)
  refine ⟨r,?_ ,?_⟩
  · change qMul op ld s (incl (maps op s) (k+1) (s k))
        (incl (maps op s) (k+1) (s k)) = a
    unfold qMul
    rw [incl_mul]
    exact (qIncl_next op s k (s k)).symm.trans ha
  · intro l
    obtain ⟨b,hb⟩ := envj l
    let c := trans (maps op s) j k b
    refine ⟨qIncl op s (k+1) c,?_⟩
    change qMul op ld s (incl (maps op s) (k+1) (s k))
        (incl (maps op s) (k+1) c) = _
    unfold qMul
    rw [incl_mul]
    exact (qIncl_next op s k c).symm.trans
      ((incl_advance (maps op s) hjk b).symm.trans hb)

include cancel in
theorem fair_elementary (fair : Fair op s) {n : Nat}
    (f : C1Elementarity.Formula n) (z : Q op s) (env : Fin n → Q op s) :
    C1Elementarity.Formula.sat (qMul op ld s)
      (C1Elementarity.applyEnv (qMul op ld s) z env) f ↔
    C1Elementarity.Formula.sat (qMul op ld s) env f :=
  C1Elementarity.elementary (qMul op ld s) (q_ld op ld s)
    (q_cancel op ld cancel s) (fair_finite_range op ld s fair) f z env

#print axioms fair_elementary

-- A diagonal enumeration of (source stage, source element index).
def nextPair (p : Nat × Nat) : Nat × Nat :=
  if p.2 = 0 then (0,p.1+1) else (p.1+1,p.2-1)
def obligation : Nat → (Nat × Nat)
  | 0 => (0,0)
  | j+1 => nextPair (obligation j)
theorem obligation_first_le (j : Nat) : (obligation j).1 ≤ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    change (nextPair (obligation j)).1 ≤ j+1
    unfold nextPair
    split <;> simp_all <;> omega

def diagStart : Nat → Nat
  | 0 => 0
  | d+1 => diagStart d + d + 1
theorem diagonal_walk (d j : Nat) (h : j ≤ d)
    (hstart : obligation (diagStart d) = (0,d)) :
    obligation (diagStart d+j) = (j,d-j) := by
  induction j with
  | zero => simpa using hstart
  | succ j ih =>
    have ih' := ih (by omega)
    change nextPair (obligation (diagStart d+j)) = _
    rw [ih']
    have hn : ¬ d-j=0 := by omega
    simp [nextPair, hn]
    omega

theorem diagonal_start (d : Nat) : obligation (diagStart d) = (0,d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change nextPair (obligation (diagStart d+d)) = _
    rw [diagonal_walk d d (Nat.le_refl _) ih]
    simp [nextPair]

theorem obligation_surj (i n : Nat) : ∃ j, obligation j = (i,n) := by
  refine ⟨diagStart (i+n)+i,?_⟩
  rw [diagonal_walk (i+n) i (by omega) (diagonal_start _)]
  exact congrArg (fun n' : Nat => (i,n')) (by omega)

section Schedule
variable (enum : Nat → α)

-- Each finite history ends by satisfying the next diagonal obligation.
-- List lookup is total using enum 0; the proof excludes fallback on the
-- active history.
def choose (j : Nat) (p : List α) : α :=
  trans (maps op (fun k => p.getD k (enum 0))) (obligation j).1 j (enum (obligation j).2)
def history : Nat → List α
  | 0 => []
  | j+1 => history j ++ [choose op enum j (history j)]
def schedule (j : Nat) : α := choose op enum j (history op enum j)

theorem prefix_len (j : Nat) : (history op enum j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [history,ih]

theorem prefix_get (j k : Nat) (h : k<j) :
    (history op enum j).getD k (enum 0) = schedule op enum k := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hk : k<j
    · change (history op enum j ++ [schedule op enum j]).getD k (enum 0) = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [prefix_len]; exact hk)]
      rw [← List.getD_eq_getElem?_getD]
      exact ih hk
    · have he : k=j := by omega
      subst k
      change (history op enum j ++ [schedule op enum j]).getD j (enum 0) = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [prefix_len]; exact Nat.le_refl _)]
      simp [prefix_len]

theorem advance_agree {f g : Nat → α → α} (i n : Nat) (a : α)
    (h : ∀ k, i≤k → k<i+n → ∀ x, f k x = g k x) :
    advance f i n a = advance g i n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (i+n) (advance f i n a) = g (i+n) (advance g i n a)
    rw [h (i+n) (by omega) (by omega), ih (fun k hk hk' => h k hk (by omega))]

theorem schedule_eq (j : Nat) :
    schedule op enum j =
      trans (maps op (schedule op enum)) (obligation j).1 j (enum (obligation j).2) := by
  unfold schedule choose C1DirectLimit.trans
  apply advance_agree
  intro k hk hk' a
  have h := obligation_first_le j
  change op ((history op enum j).getD k (enum 0)) a = _
  rw [prefix_get op enum j k (by omega)]
  rfl

theorem schedule_fair (surj : Function.Surjective enum) : Fair op (schedule op enum) := by
  intro i a
  obtain ⟨n,hn⟩ := surj a
  obtain ⟨j,hj⟩ := obligation_surj i n
  have hi := obligation_first_le j
  rw [hj] at hi
  refine ⟨j,hi,?_⟩
  rw [schedule_eq, hj]
  exact congrArg (trans (maps op (schedule op enum)) i j) hn

include cancel in
theorem countable_elementary (surj : Function.Surjective enum) {n : Nat}
    (f : C1Elementarity.Formula n) (z : Q op (schedule op enum))
    (env : Fin n → Q op (schedule op enum)) :
    C1Elementarity.Formula.sat (qMul op ld (schedule op enum))
      (C1Elementarity.applyEnv (qMul op ld (schedule op enum)) z env) f ↔
    C1Elementarity.Formula.sat (qMul op ld (schedule op enum)) env f :=
  fair_elementary op ld cancel _ (schedule_fair op enum surj) f z env

include cancel in
theorem scheduled_base_embedding (i : Nat) :
    Function.Injective (qIncl op (schedule op enum) i) :=
  incl_inj _ (maps_inj op cancel _) i

def limitEnum (j : Nat) : Q op (schedule op enum) :=
  qIncl op (schedule op enum) (obligation j).1 (enum (obligation j).2)

theorem limitEnum_surj (surj : Function.Surjective enum) :
    Function.Surjective (limitEnum op enum) := by
  intro a
  obtain ⟨i,x,hx⟩ := exists_at (maps op (schedule op enum)) a
  obtain ⟨n,hn⟩ := surj x
  obtain ⟨j,hj⟩ := obligation_surj i n
  refine ⟨j,?_⟩
  unfold limitEnum
  rw [hj]
  change qIncl op (schedule op enum) i (enum n) = a
  rw [hn]
  exact hx

#print axioms scheduled_base_embedding
#print axioms limitEnum_surj
#print axioms schedule_fair
#print axioms countable_elementary
end Schedule
end C1FairLimit

