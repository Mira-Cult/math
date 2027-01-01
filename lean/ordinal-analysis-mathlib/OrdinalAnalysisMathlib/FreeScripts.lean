import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Rank

/-!
# Free bounded-loop scripts

Search terms · countdown script | Tick Sequence Repeat | free prompt tree |
continuation grafting | exact query rank | finite nesting depth

The abstract machine from §4 of the research edition's ground-script compiler.
Each prompt takes an unrestricted natural number. Sequencing itself costs
no prompt. The continuation stack contains precisely the remaining finite
script. These are bounds on free scripts, before scheduling and early exits.
-/

set_option autoImplicit false
namespace Ground.Free
open Ordinal

inductive Script where
  | tick
  | seq (a b : Script)
  | loop (body : Script)
  deriving DecidableEq

abbrev State := List Script

def next (s : Script) (k : State) (n : Nat) : State :=
  match s with
  | .tick => k
  | .seq a b => next a (b :: k) n
  | .loop a => List.replicate n a ++ k

inductive Step : State → State → Prop where
  | prompt (s : Script) (k : State) (n : Nat) : Step (next s k n) (s :: k)

def depth : Script → Nat
  | .tick => 0
  | .seq a b => max (depth a) (depth b)
  | .loop a => depth a + 1

def tower : Nat → Script
  | 0 => .tick
  | n+1 => .loop (tower n)

noncomputable section

def weight : Script → Ordinal.{0}
  | .tick => 1
  | .seq a b => weight b + weight a
  | .loop a => weight a * ω

def rank : State → Ordinal.{0}
  | [] => 0
  | s :: k => rank k + weight s

@[simp] theorem rank_nil : rank [] = 0 := rfl

@[simp] theorem rank_cons (s : Script) (k : State) :
    rank (s :: k) = rank k + weight s := rfl

theorem weight_pos (s : Script) : 0 < weight s := by
  induction s with
  | tick => exact zero_lt_one
  | seq a b ha _ => exact add_pos_of_right ha _
  | loop a ha => exact mul_pos ha omega0_pos

theorem rank_replicate (s : Script) (k : State) (n : Nat) :
    rank (List.replicate n s ++ k) = rank k + weight s * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, rank_cons, ih, Nat.cast_succ,
      mul_add, mul_one, add_assoc]

theorem seq_eq (a b : Script) (k : State) :
    rank (.seq a b :: k) = rank (a :: b :: k) := by
  rw [rank_cons, weight, ← add_assoc]
  rfl

theorem next_lt (s : Script) (k : State) (n : Nat) :
    rank (next s k n) < rank (s :: k) := by
  induction s generalizing k with
  | tick => exact lt_add_one (rank k)
  | seq a b ih _ =>
    rw [seq_eq]
    exact ih _
  | loop a =>
    rw [next, rank_replicate, rank_cons, weight]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (natCast_lt_omega0 _) (weight_pos a)) _

theorem smaller {t s : State} (h : Step t s) : rank t < rank s := by
  cases h with
  | prompt => exact next_lt _ _ _

instance wf : WellFounded Step :=
  Subrelation.wf (fun h => smaller h) (InvImage.wf rank Ordinal.lt_wf)

/-- The nontrivial half of the rank formula. For a Repeat prompt the
continuation and the repeated body both act continuously on the right. -/
theorem covers (s : Script) (k : State) {o : Ordinal}
    (h : o < rank (s :: k)) : ∃ n, o ≤ rank (next s k n) := by
  induction s generalizing k with
  | tick =>
    rw [rank_cons, weight, ← Order.succ_eq_add_one, Order.lt_succ_iff] at h
    exact ⟨0,h⟩
  | seq a b ih _ =>
    rw [seq_eq] at h
    exact ih _ h
  | loop a =>
    rw [rank_cons, weight] at h
    obtain ⟨x,hx,hy⟩ := (((isNormal_add_right (rank k)).comp
      (isNormal_mul_right (weight_pos a))).lt_iff_exists_lt isSuccLimit_omega0).mp h
    obtain ⟨n,rfl⟩ := lt_omega0.mp hx
    exact ⟨n,by rw [next, rank_replicate]; exact hy.le⟩

theorem rank_eq (s : State) : WellFounded.rank Step s = rank s := by
  induction s using wf.induction with
  | h s ih =>
    apply le_antisymm
    · rw [WellFounded.rank_eq, Ordinal.iSup_le_iff]
      intro t
      rw [Order.succ_le_iff, ih t.val t.property]
      exact smaller t.property
    · by_contra! h
      cases s with
      | nil => exact (not_lt_of_ge zero_le) h
      | cons s k =>
        obtain ⟨n,hn⟩ := covers s k h
        have lt := WellFounded.rank_lt_of_rel (Step.prompt s k n)
        rw [ih _ (Step.prompt s k n)] at lt
        exact (not_lt_of_ge hn) lt

theorem weight_lt (s : Script) : weight s < ω ^ ((depth s : Ordinal) + 1) := by
  induction s with
  | tick => simp [weight,depth]
  | seq a b ha hb =>
    rw [weight, depth]
    apply isPrincipal_add_omega0_opow
    · exact hb.trans_le (opow_le_opow_right omega0_pos
        (add_le_add_left (Nat.cast_le.mpr (le_max_right _ _)) _))
    · exact ha.trans_le (opow_le_opow_right omega0_pos
        (add_le_add_left (Nat.cast_le.mpr (le_max_left _ _)) _))
  | loop a ha =>
    rw [weight, depth, Nat.cast_add_one]
    apply lt_of_le_of_lt _ ((opow_lt_opow_iff_right one_lt_omega0).mpr
      (lt_add_one ((depth a : Ordinal) + 1)))
    apply (mul_le_iff_of_isSuccLimit isSuccLimit_omega0).mpr
    intro n hn
    exact (mul_lt_omega0_opow (add_pos_of_right zero_lt_one _) ha hn).le

theorem rank_lt (s : State) : rank s < ω ^ ω := by
  induction s with
  | nil => exact opow_pos _ omega0_pos
  | cons x xs ih =>
    rw [rank_cons]
    exact isPrincipal_add_omega0_opow _ ih ((weight_lt x).trans
      ((opow_lt_opow_iff_right one_lt_omega0).mpr (by
        rw [← Nat.cast_add_one]
        exact natCast_lt_omega0 _)))

@[simp] theorem depth_tower (n : Nat) : depth (tower n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tower, depth, ih]

@[simp] theorem weight_tower (n : Nat) : weight (tower n) = ω ^ (n : Ordinal) := by
  induction n with
  | zero => simp [tower, weight]
  | succ n ih => rw [tower, weight, ih, Nat.cast_succ, opow_add_one]


/-- Concatenating continuation stacks adds the later rank on the left. -/
theorem rank_append (u v : State) : rank (u ++ v) = rank v + rank u := by
  induction u with
  | nil => simp
  | cons a u ih => rw [List.cons_append, rank_cons, ih, add_assoc, rank_cons]

def Within (d : Nat) (k : State) := ∀ s ∈ k, depth s ≤ d

theorem rank_within {d : Nat} {k : State} (h : Within d k) :
    rank k < ω ^ ((d : Ordinal) + 1) := by
  induction k with
  | nil => exact opow_pos _ omega0_pos
  | cons s k ih =>
    rw [rank_cons]
    exact isPrincipal_add_omega0_opow _
      (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))
      ((weight_lt s).trans_le (opow_le_opow_right omega0_pos
        (add_le_add_left (Nat.cast_le.mpr (h s List.mem_cons_self)) _)))

theorem towerCopies (d n : Nat) :
    Within d (List.replicate n (tower d)) ∧
    rank (List.replicate n (tower d)) = ω ^ (d : Ordinal) * n := by
  constructor
  · intro s hs
    rw [(List.mem_replicate.mp hs).2, depth_tower]
  · simpa using rank_replicate (tower d) [] n

/-- Every ordinal in the depth cut occurs. Use its finite coefficient
of ω^d on the right of the stack, with the remainder executed first. -/
theorem realize (d : Nat) {o : Ordinal.{0}} (h : o < ω ^ ((d : Ordinal) + 1)) :
    ∃ k : State, Within d k ∧ rank k = o := by
  induction d generalizing o with
  | zero =>
    simp only [Nat.cast_zero,zero_add,opow_one] at h
    obtain ⟨n,rfl⟩ := lt_omega0.mp h
    exact ⟨_,(towerCopies 0 n).1,by simpa using (towerCopies 0 n).2⟩
  | succ d ih =>
    rw [opow_add_one] at h
    obtain ⟨q,hq,r,hr,rfl⟩ := Ordinal.lt_mul_iff.mp h
    obtain ⟨n,rfl⟩ := lt_omega0.mp hq
    rw [Nat.cast_succ] at hr
    obtain ⟨k,hk,e⟩ := ih hr
    obtain ⟨hc,f⟩ := towerCopies (d+1) n
    refine ⟨k ++ List.replicate n (tower (d+1)), ?_, ?_⟩
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact Nat.le_succ_of_le (hk _ hs)
      · exact hc _ hs
    · rw [rank_append, f, e]

/-- Convert a nonempty stack to one finite script without introducing
any new prompts. -/
def pack (s : Script) : State → Script
  | [] => s
  | t :: k => .seq s (pack t k)

theorem pack_spec {d : Nat} (s : Script) (k : State) (h : Within d (s :: k)) :
    depth (pack s k) ≤ d ∧ weight (pack s k) = rank (s :: k) := by
  induction k generalizing s with
  | nil => exact ⟨h s List.mem_cons_self,by simp [pack]⟩
  | cons t k ih =>
    obtain ⟨l,e⟩ := ih t (fun a ha => h _ (List.mem_cons_of_mem _ ha))
    rw [pack, depth, weight, e]
    exact ⟨max_le (h s List.mem_cons_self) l,rfl⟩

theorem depth_range (d : Nat) (o : Ordinal.{0}) :
    (0 < o ∧ o < ω ^ ((d : Ordinal) + 1)) ↔
    ∃ s : Script, depth s ≤ d ∧ WellFounded.rank Step [s] = o := by
  constructor
  · rintro ⟨pos,lt⟩
    obtain ⟨k,hk,rfl⟩ := realize d lt
    cases k with
    | nil => exact (lt_irrefl _ pos).elim
    | cons s k =>
      obtain ⟨l,e⟩ := pack_spec s k hk
      exact ⟨_,l,by rw [rank_eq, rank_cons, rank_nil, zero_add, e]⟩
  · rintro ⟨s,h,rfl⟩
    rw [rank_eq, rank_cons, rank_nil, zero_add]
    exact ⟨weight_pos s, (weight_lt s).trans_le (opow_le_opow_right omega0_pos
      (add_le_add_left (Nat.cast_le.mpr h) _))⟩

theorem depth_sharp (d : Nat) (upper : Ordinal.{0}) :
    ω ^ ((d : Ordinal) + 1) ≤ upper ↔
      ∀ s : Script, depth s ≤ d → WellFounded.rank Step [s] ≤ upper := by
  constructor
  · intro le s hs
    exact (((depth_range d _).mpr ⟨s,hs,rfl⟩).2.le.trans le)
  · intro bound
    by_contra! lt
    have lim := isSuccLimit_opow_left isSuccLimit_omega0
      (add_pos_of_right zero_lt_one (d : Ordinal.{0})).ne'
    obtain ⟨s,l,e⟩ := (depth_range d (Order.succ upper)).mp
      ⟨lt_of_le_of_lt zero_le (Order.lt_succ _),lim.succ_lt lt⟩
    exact (Order.lt_succ upper).not_ge (e ▸ bound s l)

theorem sharp (upper : Ordinal.{0}) :
    ω ^ ω ≤ upper ↔ ∀ s : Script, WellFounded.rank Step [s] ≤ upper := by
  constructor
  · intro le s
    rw [rank_eq]
    exact (rank_lt _).le.trans le
  · intro bound
    by_contra! lt
    obtain ⟨x,hx,h⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).mp lt
    obtain ⟨n,rfl⟩ := lt_omega0.mp hx
    exact h.not_ge (by simpa [rank_eq] using bound (tower n))

end
end Ground.Free
