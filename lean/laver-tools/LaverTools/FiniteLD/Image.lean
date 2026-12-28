import LaverTools.FiniteLD.Basic

/-! Proper cyclic left images and exact finite divisibility obstructions. -/

namespace LaverTools.FiniteLD

theorem succ_mod_fold (k w : Nat) :
    (k+1)%w = ((k%w)+1)%w := by
  calc
    (k+1)%w = ((k%w)+(1%w))%w := Nat.add_mod _ _ _
    _ = ((k%w)+1)%w := by
      simpa only [Nat.mod_mod] using (Nat.add_mod (k%w) 1 w).symm

def intervalStep (base width value : Nat) : Nat :=
  if value+1 < base+width then value+1 else base

theorem interval_walk {f : Nat → Nat} (base width : Nat) (hw : 0<width)
    (start : f 0=base) (next : ∀ k, f (k+1)=intervalStep base width (f k)) :
    ∀ k, f k = base + k%width := by
  intro k
  induction k with
  | zero => simpa using start
  | succ k ih =>
    rw [next, ih, succ_mod_fold]
    have bd := Nat.mod_lt k hw
    by_cases h : k%width+1<width
    · rw [Nat.mod_eq_of_lt h]
      have hh : base + k%width +1 < base + width := by omega
      rw [intervalStep, ite_eq_left hh]
      omega
    · have e : k%width+1=width := by omega
      have hh : ¬base + k%width +1 < base + width := by omega
      simp [intervalStep, hh, e]

theorem exact_interval_return {f : Nat → Nat} (base width : Nat) (hw : 0<width)
    (start : f 0=base) (next : ∀ k, f (k+1)=intervalStep base width (f k))
    (k : Nat) : f k=f 0 ↔ width ∣ k := by
  rw [interval_walk base width hw start next k, start, Nat.dvd_iff_mod_eq_zero]
  omega


def natColumn (n k : Nat) : Rank n :=
  ⟨k % (n+1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

theorem natColumn_zero (n : Nat) : natColumn n 0 = first n := by
  apply Fin.ext
  simp [natColumn, first]

theorem natColumn_wrap (n : Nat) : natColumn n (n+1) = first n := by
  apply Fin.ext
  simp [natColumn, first]

theorem natColumn_succ (n k : Nat) : natColumn n (k+1) = cycle (natColumn n k) := by
  apply Fin.ext
  change (k+1)%(n+1) = (cycle (natColumn n k)).val
  rw [succ_mod_fold]
  have hh : k%(n+1)<n+1 := Nat.mod_lt k (Nat.zero_lt_succ n)
  by_cases h : k%(n+1)<n
  · have h1 : k%(n+1)+1<n+1 := by omega
    simp [cycle, natColumn, h, Nat.mod_eq_of_lt h1]
  · have e : k%(n+1)+1=n+1 := by omega
    simp [cycle, natColumn, h, first, e]

/-- Once all non-top rows collapse the column successor of a to
the first column, that row is the exact contiguous upper interval cycle. -/
theorem forced_period_dvd {n} {op : Rank n → Rank n → Rank n}
    (law : Laws op) (a : Rank n) (ha : a.val<n)
    (collapse : ∀ c : Rank n, c.val<n → op c (cycle a)=op c (first n)) :
    (n-a.val) ∣ (n+1) := by
  let f (k : Nat) := (op a (natColumn n k)).val
  have hw : 0<n-a.val := by omega
  have start : f 0 = a.val+1 := by
    dsimp [f]
    rw [natColumn_zero, law.gen]
    simp [cycle, ha]
  have next : ∀ k, f (k+1)=intervalStep (a.val+1) (n-a.val) (f k) := by
    intro k
    let c := op a (natColumn n k)
    have cv := c.isLt
    calc
      f (k+1) = (op c (cycle a)).val := by
        dsimp [f, c]
        rw [natColumn_succ, recurrence law]
      _ = intervalStep (a.val+1) (n-a.val) c.val := by
        by_cases cn : c.val<n
        · rw [collapse c cn, law.gen]
          have bb : c.val+1<a.val+1+(n-a.val) := by omega
          simp [intervalStep, bb, cycle, cn]
        · have ce : c=top n := Fin.ext (by simp [top]; omega)
          rw [ce, top_row law (cycle a).val (cycle a).isLt]
          have bb : ¬(top n).val+1<a.val+1+(n-a.val) := by simp [top]; omega
          simp [intervalStep, bb, cycle, ha]
  apply (exact_interval_return _ _ hw start next (n+1)).mp
  change (op a (natColumn n (n+1))).val = (op a (natColumn n 0)).val
  rw [natColumn_wrap, natColumn_zero]


theorem double_period_obstruction {n B : Nat} {op : Rank n → Rank n → Rank n}
    (law : Laws op) (hB : 0<B) (below : 2*B<n+1) (d : B ∣ n+1)
    (columnPeriod : ∀ c : Rank n, c.val<n → ∀ b : Rank n,
      B ∣ b.val → op c b=op c (first n)) :
    (2*B) ∣ (n+1) := by
  let a : Rank n := ⟨n-2*B,by omega⟩
  have ha : a.val<n := by change n-2*B<n; omega
  have da : B ∣ (cycle a).val := by
    have dd : B ∣ 2*B := ⟨2, Nat.mul_comm _ _⟩
    have delta := Nat.dvd_sub d dd
    have e : (n+1)-2*B = a.val+1 := by dsimp [a]; omega
    rw [e] at delta
    simpa [cycle, ha] using delta
  have div := forced_period_dvd law a ha
    (fun c hc => columnPeriod c hc (cycle a) da)
  have e : n-a.val = 2*B := by dsimp [a]; omega
  rwa [e] at div


end LaverTools.FiniteLD
namespace LaverTools.FiniteLD

/-- Finite orbit factorization of a genuine left image, without a chosen inverse. -/
structure ImageRoster {n : Nat} (op : Rank n → Rank n → Rank n)
    (a : Rank n) (m : Nat) where
  emb : Rank m → Rank n
  inj : ∀ {i j}, emb i = emb j → i = j
  orbit : ∀ k, emb (natColumn m k) = op a (natColumn n k)

theorem natColumn_val {n : Nat} (x : Rank n) : natColumn n x.val = x := by
  exact Fin.ext (Nat.mod_eq_of_lt x.isLt)

/-- Produce an ID by applying the paid table on input representatives and
reducing its output index. Neither choice nor a search over the range. -/
def ImageRoster.product {n m : Nat} {op : Rank n → Rank n → Rank n}
    {a : Rank n} (_S : ImageRoster op a m) (i j : Rank m) : Rank m :=
  natColumn m (op (natColumn n i.val) (natColumn n j.val)).val

theorem ImageRoster.emb_product {n m : Nat} {op : Rank n → Rank n → Rank n}
    {a : Rank n} (S : ImageRoster op a m) (law : Laws op) (i j : Rank m) :
    S.emb (S.product i j) = op (S.emb i) (S.emb j) := by
  have ei : S.emb i = op a (natColumn n i.val) := by
    simpa only [natColumn_val] using S.orbit i.val
  have ej : S.emb j = op a (natColumn n j.val) := by
    simpa only [natColumn_val] using S.orbit j.val
  unfold ImageRoster.product
  rw [S.orbit, natColumn_val, ei, ej, law.ld]

theorem ImageRoster.laws {n m : Nat} {op : Rank n → Rank n → Rank n}
    {a : Rank n} (S : ImageRoster op a m) (law : Laws op) :
    Laws S.product := by
  constructor
  · intro i
    apply S.inj
    have ei : S.emb i = op a (natColumn n i.val) := by
      simpa only [natColumn_val] using S.orbit i.val
    have ef : S.emb (first m) = op a (first n) := by
      simpa only [natColumn_zero] using S.orbit 0
    have ec : S.emb (cycle i) = op a (cycle (natColumn n i.val)) := by
      simpa only [natColumn_succ, natColumn_val] using S.orbit (i.val+1)
    rw [S.emb_product law, ei, ef, ec, law.gen]
    exact (recurrence law a (natColumn n i.val)).symm
  · intro i j k
    apply S.inj
    simp only [S.emb_product law]
    exact law.ld _ _ _

/-- Every old column whose rank is a multiple of the image width has the
first-column value. -/
theorem ImageRoster.column_alias {n m : Nat} {op : Rank n → Rank n → Rank n}
    {a b : Rank n} (S : ImageRoster op a m) (hd : (m+1) ∣ b.val) :
    op a b = op a (first n) := by
  have eq : natColumn m b.val = first m := by
    apply Fin.ext
    exact Nat.dvd_iff_mod_eq_zero.mp hd
  have q := S.orbit b.val
  rw [eq, natColumn_val] at q
  have z := S.orbit 0
  rw [natColumn_zero, natColumn_zero] at z
  exact q.symm.trans z

theorem ImageRoster.width_dvd {n m : Nat} {op : Rank n → Rank n → Rank n}
    {a : Rank n} (S : ImageRoster op a m) : (m+1) ∣ n+1 := by
  have t := S.orbit (n+1)
  rw [natColumn_wrap] at t
  have z := S.orbit 0
  rw [natColumn_zero, natColumn_zero] at z
  exact Nat.dvd_iff_mod_eq_zero.mpr (congrArg Fin.val (S.inj (t.trans z.symm)))


end LaverTools.FiniteLD
namespace LaverTools.FiniteLD

section Walk
variable {A : Type} {f : Nat → A} (step : A → A) (run : ∀ k, f (k+1)=step (f k))
include step run

theorem walk_congr {i j : Nat} (e : f i=f j) (d : Nat) :
    f (i+d)=f (j+d) := by
  induction d with
  | zero => simpa only [Nat.add_zero] using e
  | succ d ih =>
    change f ((i+d)+1)=f ((j+d)+1)
    rw [run, run, ih]

theorem walk_period {p : Nat} (ret : f p=f 0) (k : Nat) :
    f (k+p)=f k := by
  simpa only [Nat.add_comm k p, Nat.zero_add] using walk_congr step run ret k

theorem walk_mul_period {p : Nat} (ret : f p=f 0) (k d : Nat) :
    f (k+p*d)=f k := by
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.mul_succ, ← Nat.add_assoc, walk_period step run ret, ih]

theorem walk_mod {p : Nat} (ret : f p=f 0) (k : Nat) :
    f (k%p)=f k := by
  have eq := walk_mul_period step run ret (k%p) (k/p)
  rw [Nat.mod_add_div] at eq
  exact eq.symm

theorem walk_firstCycle_inj {p i j : Nat} (ret : f p=f 0)
    (firstReturn : ∀ r, 0<r → r<p → f r ≠ f 0)
    (hi : i<p) (hj : j<p) (e : f i=f j) : i=j := by
  suffices noLess : ∀ a b : Nat, a<b → b<p → f a=f b → False by
    obtain h|h|h := Nat.lt_trichotomy i j
    · exact False.elim (noLess i j h hj e)
    · exact h
    · exact False.elim (noLess j i h hi e.symm)
  intro a b hab hb habf
  have eq := walk_congr step run habf (p-b)
  have ep : b+(p-b)=p := by omega
  rw [ep, ret] at eq
  exact firstReturn (a+(p-b)) (by omega) (by omega) eq

end Walk

/-- Construct the finite roster from a first positive row return.
The determining step is the actual LD recurrence at columns modulo N. -/
def rosterOfFirstReturn {n p : Nat} {op : Rank n → Rank n → Rank n}
    (law : Laws op) (a : Rank n) (hp : 0<p)
    (ret : op a (natColumn n p)=op a (first n))
    (early : ∀ r, 0<r → r<p → op a (natColumn n r) ≠ op a (first n)) :
    ImageRoster op a (p-1) where
  emb i := op a (natColumn n i.val)
  inj := by
    intro i j e
    let f (k : Nat) := op a (natColumn n k)
    have run : ∀ k, f (k+1) = op (f k) (cycle a) := by
      intro k
      dsimp [f]
      rw [natColumn_succ, recurrence law]
    have r : f p=f 0 := by simpa [f, natColumn_zero] using ret
    have h : ∀ k, 0<k → k<p → f k≠f 0 := by
      simpa [f, natColumn_zero] using early
    have hi := i.isLt
    have hj := j.isLt
    exact Fin.ext (walk_firstCycle_inj (fun c => op c (cycle a)) run r h
        (by omega) (by omega) e)
  orbit k := by
    let f (k : Nat) := op a (natColumn n k)
    have run : ∀ k, f (k+1) = op (f k) (cycle a) := by
      intro k
      dsimp [f]
      rw [natColumn_succ, recurrence law]
    have r : f p=f 0 := by simpa [f, natColumn_zero] using ret
    change f (k%(p-1+1))=f k
    rw [show p-1+1=p by omega]
    exact walk_mod (fun c => op c (cycle a)) run r k

end LaverTools.FiniteLD

namespace LaverTools.FiniteLD

theorem leastPositive (P : Nat → Prop) (N : Nat) (pos : 0<N) (hit : P N) :
    ∃ p, 0<p ∧ p≤N ∧ P p ∧ ∀ q, 0<q → q<p → ¬P q := by
  classical
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases h : ∃ q, 0<q ∧ q<N ∧ P q
    · obtain ⟨q,qpos,qlt,hq⟩ := h
      obtain ⟨p,ppos,ple,hp,early⟩ := ih q qlt qpos hq
      exact ⟨p,ppos,Nat.le_trans ple (Nat.le_of_lt qlt),hp,early⟩
    · exact ⟨N,pos,Nat.le_refl _,hit,fun q qpos qlt hq => h ⟨q,qpos,qlt,hq⟩⟩

theorem period_proper {n p : Nat} {op : Rank n → Rank n → Rank n}
    (law : Laws op) (a : Rank n) (ha : a.val<n) (hp : 0<p)
    (early : ∀ r, 0<r → r<p → op a (natColumn n r) ≠ op a (first n)) :
    p ≤ n-a.val := by
  let f (k : Nat) := op a (natColumn n k)
  have before : ∀ k, k<p → a.val+1+k ≤ (f k).val := by
    intro k kp
    induction k with
    | zero =>
      dsimp [f]
      rw [natColumn_zero, law.gen]
      simp [cycle, ha]
    | succ k ih =>
      let c := f k
      have cv := c.isLt
      have step : f (k+1) = op c (cycle a) := by
        dsimp [f, c]
        rw [natColumn_succ, recurrence law]
      have cn : c.val<n := by
        by_cases h : c.val<n
        · exact h
        ·
          have ce : c=top n := Fin.ext (by simp [top]; omega)
          rw [ce, top_row law (cycle a).val (cycle a).isLt, ← law.gen] at step
          exact False.elim (early (k+1) (by omega) kp step)
      have inc := growth law c (cycle a) cn
      have old := ih (by omega)
      change a.val+1+k ≤ c.val at old
      rw [step]
      omega
  have h := before (p-1) (by omega)
  have b := (f (p-1)).isLt
  omega

theorem actual_image {n : Nat} {op : Rank n → Rank n → Rank n}
    (law : Laws op) (a : Rank n) (ha : a.val<n) :
    ∃ m, m<n ∧ Nonempty (ImageRoster op a m) := by
  let P (k : Nat) : Prop := op a (natColumn n k)=op a (first n)
  have ret : P (n+1) := by simp [P, natColumn_wrap]
  obtain ⟨p,hp,_,hr,he⟩ := leastPositive P (n+1) (by omega) ret
  have le := period_proper law a ha hp he
  exact ⟨p-1,by omega,⟨rosterOfFirstReturn law a hp hr he⟩⟩

end LaverTools.FiniteLD

