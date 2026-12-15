import Lean
import Z2LexicalBM4Shadow

namespace Z2LexicalBM4ShadowTotal
open Z2LexicalBM4Shadow

theorem greatestBelow_spec {p : Nat → Bool} {n i : Nat}
    (h : greatestBelow p n = some i) :
    i < n ∧ p i = true ∧ ∀ j, j < n → p j = true → j ≤ i := by
  induction n with
  | zero => simp [greatestBelow] at h
  | succ n ih =>
    by_cases hn : p n = true
    · simp [greatestBelow, hn] at h
      subst i
      exact ⟨Nat.lt_succ_self n, hn, fun j hj _ => Nat.le_of_lt_succ hj⟩
    · simp [greatestBelow, hn] at h
      obtain ⟨hi, hp, hmax⟩ := ih h
      refine ⟨by omega, hp, ?_⟩
      intro j hj hj'
      have jn : j < n := by
        by_cases he : j = n
        · subst j; contradiction
        · omega
      exact hmax j jn hj'

theorem greatestBelow_exists {p : Nat → Bool} {n j : Nat}
    (hj : j < n) (hp : p j = true) : ∃ i, greatestBelow p n = some i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : p n = true
    · exact ⟨n, by simp [greatestBelow, hn]⟩
    · have hj' : j < n := by
        by_cases h : j = n
        · subst j; contradiction
        · omega
      obtain ⟨i, hi⟩ := ih hj'
      exact ⟨i, by simp [greatestBelow, hn, hi]⟩

theorem ancestors_head_exists {p : Nat → Option Nat} {z i fuel : Nat}
    (h : i ∈ ancestors p z fuel) : ∃ y, p z = some y := by
  cases fuel with
  | zero => simp [ancestors] at h
  | succ f =>
    cases he : p z with
    | none => simp [ancestors, he] at h
    | some y => exact ⟨y, rfl⟩

theorem entryLt_digit {a : Matrix} {k i z : Nat} (h : entryLt a k i z = true) :
    digit a i k < digit a z k := by
  cases hi : entry a i k <;> cases hz : entry a z k <;>
    simp_all [entryLt, digit]

theorem parent_spec {a : Matrix} {r z i : Nat} (h : parent a r z = some i) :
    i < z ∧ entryLt a r i z = true := by
  cases r with
  | zero =>
    by_cases hz : z < a.length
    · simp [parent, hz] at h
      exact ⟨(greatestBelow_spec h).1, (greatestBelow_spec h).2.1⟩
    · simp [parent, hz] at h
  | succ r =>
    by_cases hz : z < a.length
    · simp [parent, hz] at h
      obtain ⟨hi, hp, _⟩ := greatestBelow_spec h
      exact ⟨hi, (Bool.and_eq_true_iff.mp hp).2⟩
    · simp [parent, hz] at h

theorem parent_gap {a : Matrix} {r z i : Nat} (h : parent a r z = some i) :
    i < z ∧ digit a i r < digit a z r :=
  ⟨(parent_spec h).1, entryLt_digit (parent_spec h).2⟩

theorem ancestor_gap {a : Matrix} {r z i : Nat}
    (h : ancestor a r i z = true) :
    i < z ∧ digit a i r < digit a z r := by
  have aux : ∀ n z, i ∈ ancestors (parent a r) z n →
      i < z ∧ digit a i r < digit a z r := by
    intro n
    induction n with
    | zero => simp [ancestors]
    | succ n ih =>
      intro z hz
      cases hp : parent a r z with
      | none => simp [ancestors, hp] at hz
      | some p =>
        simp only [ancestors, hp, List.mem_cons] at hz
        have hp' := parent_gap hp
        rcases hz with he | rest
        · subst p; exact hp'
        · have hi := ih p rest
          exact ⟨Nat.lt_trans hi.1 hp'.1, Nat.lt_trans hi.2 hp'.2⟩
  exact aux z z (List.contains_iff_mem.mp h)

theorem parent_row_exists {a : Matrix} {r z i : Nat}
    (h : parent a r z = some i) : ∃ col val,
    a[z]? = some col ∧ col[r]? = some val := by
  have hlt := (parent_spec h).2
  cases hv : entry a z r with
  | none =>
    cases he : entry a i r <;> simp [entryLt, he, hv] at hlt
  | some val =>
    cases hc : a[z]? with
    | none => simp [entry, hc] at hv
    | some col => exact ⟨col, val, rfl, by simpa [entry, hc] using hv⟩

theorem topAt_of_ancestor {a : Matrix} {row binder z : Nat}
    (h : ancestor a row binder z = true) :
    ∃ p, topAt a z = some p ∧ row ≤ p.row ∧ p.binder < z := by
  obtain ⟨i, hi⟩ := ancestors_head_exists (List.contains_iff_mem.mp h)
  obtain ⟨col, val, hc, hcell⟩ := parent_row_exists hi
  obtain ⟨hrow, _⟩ := List.getElem?_eq_some_iff.mp hcell
  have hs : (parent a row z).isSome = true := by simp [hi]
  obtain ⟨r, hr⟩ := greatestBelow_exists (p := fun k => (parent a k z).isSome) hrow hs
  obtain ⟨_, hsome, hmax⟩ := greatestBelow_spec hr
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨⟨r,b⟩, by simp [topAt, hc, hr, hb], hmax row hrow hs, (parent_spec hb).1⟩

theorem countBelow_mono {x y : Nat} (h : x ≤ y) (ds : List Nat) :
    ds.countP (· < x) ≤ ds.countP (· < y) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    by_cases hdx : d < x
    · have hdy : d < y := Nat.lt_of_lt_of_le hdx h
      simp [hdx,hdy]; omega
    · simp [hdx]; omega

theorem countBelow_strict {x y : Nat} {ds : List Nat}
    (m : x ∈ ds) (lt : x < y) :
    ds.countP (· < x) < ds.countP (· < y) := by
  induction ds with
  | nil => simp at m
  | cons d ds ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    rcases List.mem_cons.mp m with he | mem
    · subst d
      have mono := countBelow_mono (Nat.le_of_lt lt) ds
      simp [lt]; omega
    · have rest := ih mem
      by_cases hdx : d < x
      · have hdy : d < y := Nat.lt_trans hdx lt
        simp [hdx,hdy]; omega
      · simp [hdx]; omega

theorem countBelow_lt {x : Nat} {ds : List Nat} (m : x ∈ ds) :
    ds.countP (· < x) < ds.length := by
  have hw := countBelow_strict m (Nat.lt_succ_self x)
  have bound : ds.countP (· < x.succ) ≤ ds.length := List.countP_le_length
  omega

def advance (s : Snap) (acc : Nat) (f : Nat × List Nat) : Nat :=
  acc * f.2.length + f.2.countP (· < digit s.matrix s.active f.1)

theorem advance_lt {t s : Snap} {x y : Nat} (h : x < y)
    {k : Nat} {ds : List Nat} (m : digit t.matrix t.active k ∈ ds) :
    advance t x (k,ds) < advance s y (k,ds) := by
  have small := countBelow_lt m
  have prod := Nat.mul_le_mul_right ds.length (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at prod
  unfold advance
  dsimp
  omega

/-- Strict lexicographic comparison for covered finite alphabets. The
list order is the significance order, not reverse matrix rows. -/
inductive DigitLex (t s : Snap) : List (Nat × List Nat) → Prop
  | first {k ds rest} :
      digit t.matrix t.active k < digit s.matrix s.active k →
      DigitLex t s ((k,ds)::rest)
  | tie {k ds rest} :
      digit t.matrix t.active k = digit s.matrix s.active k →
      DigitLex t s rest → DigitLex t s ((k,ds)::rest)

theorem fold_advance_lt {t s : Snap} {x y : Nat} (h : x < y)
    {alpha : List (Nat × List Nat)} (m : covered alpha t = true) :
    alpha.foldl (advance t) x < alpha.foldl (advance s) y := by
  induction alpha generalizing x y with
  | nil => simpa using h
  | cons a as ih =>
    rcases a with ⟨k,ds⟩
    simp only [covered, List.all_cons, Bool.and_eq_true_iff] at m
    simp only [List.foldl_cons]
    exact ih (advance_lt h (List.contains_iff_mem.mp m.1)) m.2

theorem index_lt_of_digitLex {t s : Snap} {alpha : List (Nat × List Nat)}
    (rel : DigitLex t s alpha) (m : covered alpha t = true) :
    index alpha t < index alpha s := by
  have aux : ∀ x, alpha.foldl (advance t) x < alpha.foldl (advance s) x := by
    induction rel with
    | first h =>
      intro x
      simp only [covered, List.all_cons, Bool.and_eq_true_iff] at m
      simp only [List.foldl_cons]
      have step := countBelow_strict (List.contains_iff_mem.mp m.1) h
      exact fold_advance_lt (by unfold advance; dsimp; omega) m.2
    | @tie k ds rest e _ ih =>
      intro x
      simp only [covered, List.all_cons, Bool.and_eq_true_iff] at m
      simp only [List.foldl_cons]
      have eq : advance t x (k,ds) = advance s x (k,ds) := by
        unfold advance
        dsimp
        rw [e]
      rw [eq]
      exact ih m.2 _
  exact aux 0


private theorem mem_dedup {x : Nat} (xs : List Nat) :
    x ∈ xs.eraseDups ↔ x ∈ xs := by
  cases xs with
  | nil => simp
  | cons y ys =>
    rw [List.eraseDups_cons, List.mem_cons, List.mem_cons,
      mem_dedup (ys.filter (fun b => !b == y)), List.mem_filter]
    by_cases e : x = y
    · simp [e]
    · simp [e]
termination_by xs.length
decreasing_by
  simp_wf
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem initial_alphabet_covered (s : Snap) (row : Nat) :
    covered (alphabets s row) s = true := by
  simp only [covered, alphabets, List.all_map, List.all_eq_true]
  intro k _
  exact List.contains_iff_mem.mpr ((mem_dedup _).mpr
    (List.mem_map.mpr ⟨s.active, by simp, rfl⟩))

/-- The static set of digits available at each row is all that is needed
for the bound. Digits need not be monotone above the pivot row. -/
theorem covered_of_old_digits {s t : Snap} {row : Nat}
    (uses : ∀ k, (∃ i, i ≤ s.active ∧ digit t.matrix t.active k = digit s.matrix i k)) :
    covered (alphabets s row) t = true := by
  simp only [covered, alphabets, List.all_map, List.all_eq_true]
  intro k _
  obtain ⟨i, hi, value⟩ := uses k
  exact List.contains_iff_mem.mpr ((mem_dedup _).mpr
    (List.mem_map.mpr ⟨i, by simpa using (Nat.lt_succ_of_le hi), value.symm⟩))

theorem digitLex_of_pivot {s t : Snap} {alpha : List (Nat × List Nat)} {q : Nat}
    (ties : ∀ k, k < q → digit t.matrix t.active k = digit s.matrix s.active k)
    (pivot : digit t.matrix t.active q < digit s.matrix s.active q)
    (ordered : alpha.Pairwise (fun a b => a.1 < b.1))
    (present : ∃ ds, (q,ds) ∈ alpha) : DigitLex t s alpha := by
  induction alpha with
  | nil => simp at present
  | cons x xs ih =>
    obtain ⟨r, rs⟩ := x
    obtain ⟨ds, m⟩ := present
    rw [List.mem_cons] at m
    rcases m with he | mem
    · cases he
      exact .first pivot
    · have hrq := (List.pairwise_cons.mp ordered).1 (q,ds) mem
      exact .tie (ties r hrq) (ih (List.pairwise_cons.mp ordered).2 ⟨ds,mem⟩)


theorem topAt_parent {a : Matrix} {z : Nat} {p : Pivot} (h : topAt a z = some p) :
    parent a p.row z = some p.binder := by
  cases hc : a[z]? with
  | none => simp [topAt, hc] at h
  | some col =>
    cases hr : greatestBelow (fun k => (parent a k z).isSome) col.length with
    | none => simp [topAt, hc, hr] at h
    | some row =>
      cases hb : parent a row z with
      | none => simp [topAt, hc, hr, hb] at h
      | some binder =>
        simp [topAt, hc, hr, hb] at h
        cases h
        exact hb

theorem length_trim (a : Matrix) : (trim a).length = a.length := by
  simp [trim]

theorem length_block {xs : List α} {b z : Nat} (h : z ≤ xs.length) :
    (block xs b z).length = z-b := by
  simp [block, List.length_take, List.length_drop, Nat.min_eq_left (by omega : z-b ≤ xs.length-b)]

private theorem length_flatMap_const {xs : List α} {f : α → List β} {k : Nat}
    (h : ∀ i, (f i).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons i rest ih => simp [List.flatMap_cons, h, ih, Nat.succ_mul, Nat.add_comm]

theorem expand_width_of_pivot {a : Matrix} {p : Pivot} {n : Nat}
    (h : topAt a (a.length-1) = some p) :
    (expand a n).length = p.binder + (n+1)*(a.length-1-p.binder) := by
  have hlt := (parent_spec (topAt_parent h)).1
  simp only [expand, h, length_trim, List.length_append, List.length_take,
    Nat.min_eq_left (by omega : p.binder ≤ a.length)]
  rw [length_flatMap_const (k := a.length-1-p.binder)]
  · simp
  · intro j
    simp [length_block (by omega : a.length-1 ≤ a.length)]

theorem expandTwo_changes {s : Snap} {p : Pivot}
    (prepared : s.matrix.length = s.active+1)
    (top : topAt s.matrix s.active = some p) :
    s.matrix ≠ (s.expandAt 2 s.active).matrix := by
  have hp := (parent_spec (topAt_parent top)).1
  have eq : s.matrix.length-1 = s.active := by omega
  have width := expand_width_of_pivot (n := 2) (eq ▸ top)
  rw [eq] at width
  intro h
  have same := congrArg List.length h
  change s.matrix.length = (expand s.matrix 2).length at same
  omega

theorem take_block {xs : List α} {b z : Nat} (h : b ≤ z) :
    xs.take b ++ block xs b z = xs.take z := by
  have eq : b + (z-b) = z := by omega
  simpa [block, eq] using (List.take_add (l := xs) (i := b) (j := z-b)).symm

/-- Literal zero is a deletion of the last column followed by normalization,
regardless of whether the last column has a parent. -/
theorem expand_zero (a : Matrix) : expand a 0 = trim (a.take (a.length-1)) := by
  cases h : topAt a (a.length-1) with
  | none => simp [expand, h]
  | some p =>
    have hb : p.binder ≤ a.length-1 := Nat.le_of_lt (parent_spec (topAt_parent h)).1
    have cols (c : List Nat) (i : Nat) :
        (c.zipIdx.map fun (x,k) =>
          if k < p.row && (i == 0 || ancestor a k p.binder (p.binder+i)) then
            x + 0 * (digit a (a.length-1) k - digit a p.binder k) else x) = c := by
      simp only [Nat.zero_mul, Nat.add_zero, ite_self]
      exact List.zipIdx_map_fst _ _
    simp only [expand, h, Nat.zero_add, List.range_one, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, cols, List.zipIdx_map_fst, take_block hb]

theorem expandLabels_zero {a : Matrix} {xs : List Nat} :
    expandLabels a xs 0 = xs.take (a.length-1) := by
  cases h : topAt a (a.length-1) with
  | none => simp [expandLabels, h]
  | some p =>
    have hb : p.binder ≤ a.length-1 := Nat.le_of_lt (parent_spec (topAt_parent h)).1
    simp [expandLabels, h, take_block hb]

theorem expand_zero_changes {a : Matrix} (h : 0 < a.length) : a ≠ expand a 0 := by
  intro hd
  have he := congrArg List.length hd
  rw [expand_zero, length_trim, List.length_take] at he
  simp only [Nat.min_eq_left (by omega : a.length-1 ≤ a.length)] at he
  omega

open Lean Elab Term in
/-- Resolve the one private helper of the frozen legacy module, uniformly
also for the native concatenated replay (which has a different module name).
The resulting term is the ordinary kernel constant, not an oracle. -/
local elab "frozenPeel" : term => do
  let info ← getConstInfo `Z2LexicalBM4Shadow.expose
  let some body := info.value? | throwError "frozen expose has no definition"
  let some n := body.find? (fun e => e.isConst &&
      privateToUserName e.constName! == `Z2LexicalBM4Shadow.peelLoop)
    | throwError "frozen expose does not use the expected peel helper"
  return n


private theorem peel_zero (row binder : Nat) (alpha : List (Nat × List Nat))
    (s : Snap) (word : List Nat) (used : Nat) :
    frozenPeel row binder alpha 0 s word used = (do
      require (s.valid && covered alpha s && ancestor s.matrix row binder s.active)
      let p ← topAt s.matrix s.active
      if p = ⟨row,binder⟩ then pure ⟨s,word,used⟩ else none) := rfl

private theorem peel_succ (row binder : Nat) (alpha : List (Nat × List Nat))
    (n : Nat) (s : Snap) (word : List Nat) (used : Nat) :
    frozenPeel row binder alpha (n+1) s word used = (do
      require (s.valid && covered alpha s && ancestor s.matrix row binder s.active)
      let p ← topAt s.matrix s.active
      if p = ⟨row,binder⟩ then pure ⟨s,word,used⟩ else
        let t := s.expandAt 2 s.active
        let u := t.prepare
        require (t.valid && u.valid && decide (s.matrix ≠ t.matrix) &&
          covered alpha u && decide (index alpha u < index alpha s))
        frozenPeel row binder alpha n u (word ++ (2 :: t.trimWord)) (used+1)) := rfl

/-- A peel specifies the one computed index-2 copy and zero trim,
not a choice of a smaller state. No successful expose is a field. -/
structure PeelFrame (row binder : Nat) (alpha : List (Nat × List Nat))
    (Inv : Snap → Prop) (s : Snap) : Prop where
  expandedValid : (s.expandAt 2 s.active).valid = true
  preparedValid : (s.expandAt 2 s.active).prepare.valid = true
  physicalChange : s.matrix ≠ (s.expandAt 2 s.active).matrix
  coveredNext : covered alpha (s.expandAt 2 s.active).prepare = true
  lexNext : DigitLex (s.expandAt 2 s.active).prepare s alpha
  stays : Inv (s.expandAt 2 s.active).prepare
  localPath : Path s.matrix (2 :: (s.expandAt 2 s.active).trimWord)
    (s.expandAt 2 s.active).prepare.matrix

/-- Explicit local compatibility laws. No route, certificate, or
global well-foundedness assumption is a field. -/
structure PeelLaws (row binder : Nat) (alpha : List (Nat × List Nat))
    (Inv : Snap → Prop) : Prop where
  valid (s : Snap) : Inv s → s.valid = true
  covered (s : Snap) : Inv s → Z2LexicalBM4Shadow.covered alpha s = true
  edge (s : Snap) : Inv s → ancestor s.matrix row binder s.active = true
  peel (s : Snap) (p : Pivot) : Inv s → topAt s.matrix s.active = some p →
    p ≠ ⟨row,binder⟩ → PeelFrame row binder alpha Inv s

private theorem loop_success {row binder : Nat} {alpha : List (Nat × List Nat)}
    {Inv : Snap → Prop} (L : PeelLaws row binder alpha Inv)
    (fuel : Nat) (s : Snap) (word : List Nat) (used : Nat)
    (hInv : Inv s) (budget : index alpha s ≤ fuel) :
    ∃ e : Exposure, frozenPeel row binder alpha fuel s word used = some e ∧
      Inv e.ready ∧ topAt e.ready.matrix e.ready.active = some ⟨row,binder⟩ ∧
      ∃ suffix, e.word = word ++ suffix ∧ Path s.matrix suffix e.ready.matrix := by
  induction fuel generalizing s word used with
  | zero =>
    obtain ⟨p, hp, _, _⟩ := topAt_of_ancestor (L.edge s hInv)
    by_cases hit : p = ⟨row,binder⟩
    · subst p
      refine ⟨⟨s,word,used⟩, ?_, hInv, hp, [], by simp, .nil (by
        exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (L.valid s hInv)).1).1)⟩
      simp [peel_zero, require, hp, L.valid s hInv, L.covered s hInv, L.edge s hInv]
    · have step := L.peel s p hInv hp hit
      have down := index_lt_of_digitLex step.lexNext step.coveredNext
      omega
  | succ n ih =>
    obtain ⟨p, hp, _, _⟩ := topAt_of_ancestor (L.edge s hInv)
    by_cases hit : p = ⟨row,binder⟩
    · subst p
      refine ⟨⟨s,word,used⟩, ?_, hInv, hp, [], by simp, .nil (by
        exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (L.valid s hInv)).1).1)⟩
      simp [peel_succ, require, hp, L.valid s hInv, L.covered s hInv, L.edge s hInv]
    · have step := L.peel s p hInv hp hit
      have down := index_lt_of_digitLex step.lexNext step.coveredNext
      let t := s.expandAt 2 s.active
      obtain ⟨e, he, hready, target, tail, wt, path⟩ :=
        ih t.prepare (word ++ 2 :: t.trimWord) (used+1) step.stays (by
          change index alpha (s.expandAt 2 s.active).prepare ≤ n
          omega)
      refine ⟨e, ?_, hready, target, (2 :: t.trimWord) ++ tail, ?_, step.localPath.append path⟩
      · simpa [peel_succ, require, hp, hit, L.valid s hInv, L.covered s hInv, L.edge s hInv,
          step.expandedValid, step.preparedValid, step.physicalChange, step.coveredNext,
          down, t] using he
      · simpa [List.append_assoc] using wt

theorem expose_success {s : Snap} {row binder : Nat} {Inv : Snap → Prop}
    (h : s.valid = true) (initial : Inv s.prepare)
    (L : PeelLaws row binder (alphabets s.prepare row) Inv) :
    ∃ e : Exposure, expose s row binder = some e ∧
      Inv e.ready ∧ topAt e.ready.matrix e.ready.active = some ⟨row,binder⟩ := by
  obtain ⟨e, h', hr, target, _, _, _⟩ :=
    loop_success L _ _ s.trimWord 0 initial (Nat.le_refl _)
  exact ⟨e, by simpa [expose, require, h] using h', hr, target⟩

theorem call_build_success {s : Snap} {row binder grade : Nat} {Inv : Snap → Prop}
    (h : s.valid = true) (initial : Inv s.prepare)
    (L : PeelLaws row binder (alphabets s.prepare row) Inv)
    (terminal : ∀ t, Inv t → topAt t.matrix t.active = some ⟨row,binder⟩ →
      (t.expandAt (grade+2) t.active).valid = true) :
    ∃ c : Cert, build s (.call row binder grade) = some c ∧ c.word.isEmpty = false := by
  obtain ⟨e, er, ei, et⟩ := expose_success h initial L
  have done := terminal e.ready ei et
  let c : Cert := ⟨e.ready.expandAt (grade+2) e.ready.active,
    e.word ++ [grade+2],e.peels,[],none⟩
  exact ⟨c, by simp [build, er, require, done, c], by simp [c]⟩


theorem expose_path_success {s : Snap} {row binder : Nat} {Inv : Snap → Prop}
    (h : s.valid = true) (initial : Inv s.prepare)
    (L : PeelLaws row binder (alphabets s.prepare row) Inv)
    (preparePath : Path s.matrix s.trimWord s.prepare.matrix) :
    ∃ e : Exposure, expose s row binder = some e ∧ Inv e.ready ∧
      topAt e.ready.matrix e.ready.active = some ⟨row,binder⟩ ∧
      Path s.matrix e.word e.ready.matrix := by
  obtain ⟨e, h', hr, target, suff, word, path⟩ :=
    loop_success L _ _ s.trimWord 0 initial (Nat.le_refl _)
  refine ⟨e, by simpa [expose, require, h] using h', hr, target, ?_⟩
  rw [word]
  exact preparePath.append path

/-- All terminal obligations independent of the prior peel trace. The
computed endpoint and exact checker transport, not a returned certificate,
are tested here. -/
structure CallEnd (start t : Snap) (row binder grade : Nat) : Prop where
  valid : (t.expandAt (grade+2) t.active).valid = true
  physicalChange : t.matrix ≠ (t.expandAt (grade+2) t.active).matrix
  transport : fitsOp start ⟨t.expandAt (grade+2) t.active,[],0,[],none⟩
    (.call row binder grade) = true

theorem call_certify_success {s : Snap} {row binder grade : Nat} {Inv : Snap → Prop}
    (h : s.valid = true) (initial : Inv s.prepare)
    (L : PeelLaws row binder (alphabets s.prepare row) Inv)
    (preparePath : Path s.matrix s.trimWord s.prepare.matrix)
    (terminal : ∀ t, Inv t → topAt t.matrix t.active = some ⟨row,binder⟩ →
      CallEnd s t row binder grade) :
    ∃ c : {c : Cert // Accepted s (.call row binder grade) c},
      certify s (.call row binder grade) = some c := by
  obtain ⟨e, er, ei, et, path⟩ := expose_path_success h initial L preparePath
  have done := terminal e.ready ei et
  let c : Cert := ⟨e.ready.expandAt (grade+2) e.ready.active,
    e.word ++ [grade+2],e.peels,[],none⟩
  have readyOK := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (L.valid e.ready ei)).1).1
  have endOK := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp done.valid).1).1
  have term : Path e.ready.matrix [grade+2] c.after.matrix :=
    .step readyOK done.physicalChange (.nil endOK)
  have accept : Accepted s (.call row binder grade) c :=
    ⟨by simp [build, er, require, done.valid, c], path.append term,
      by simp [c], done.transport⟩
  exact ⟨⟨c, accept⟩, by simp [certify, accept.route, check_complete accept]⟩


def lexTest (t s : Snap) : List (Nat × List Nat) → Bool
  | [] => false
  | (k,_)::as =>
    let x := digit t.matrix t.active k
    let y := digit s.matrix s.active k
    decide (x < y) || (decide (x = y) && lexTest t s as)

theorem lexTest_sound {t s : Snap} {alpha : List (Nat × List Nat)}
    (ok : lexTest t s alpha = true) : DigitLex t s alpha := by
  induction alpha with
  | nil => simp [lexTest] at ok
  | cons head tail ih =>
    rcases head with ⟨k,ds⟩
    simp only [lexTest, Bool.or_eq_true, Bool.and_eq_true_iff,
      decide_eq_true_eq] at ok
    rcases ok with lt | ⟨eq, rest⟩
    · exact .first lt
    · exact .tie eq (ih rest)

def checkPeel (alpha : List (Nat × List Nat)) (states : List Snap) (s : Snap) : Bool :=
  let t := s.expandAt 2 s.active
  let u := t.prepare
  t.valid && u.valid && decide (s.matrix ≠ t.matrix) &&
    covered alpha u && lexTest u s alpha && states.contains u &&
    decide (replay s.matrix (2 :: t.trimWord) = some u.matrix)

theorem checkPeel_sound {row binder : Nat} {alpha : List (Nat × List Nat)}
    {states : List Snap} {s : Snap} (h : checkPeel alpha states s = true) :
    PeelFrame row binder alpha (· ∈ states) s := by
  simp only [checkPeel, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨ve, vp⟩, change⟩, cov⟩, lx⟩, inside⟩, path⟩
  exact ⟨ve, vp, change, cov, lexTest_sound lx, List.contains_iff_mem.mp inside,
    replay_sound path⟩

def checkEnd (start t : Snap) (row binder grade : Nat) : Bool :=
  let u := t.expandAt (grade+2) t.active
  u.valid && decide (t.matrix ≠ u.matrix) &&
    fitsOp start ⟨u,[],0,[],none⟩ (.call row binder grade)

theorem checkEnd_sound {start t : Snap} {row binder grade : Nat}
    (h : checkEnd start t row binder grade = true) : CallEnd start t row binder grade := by
  simp only [checkEnd, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

def checkCell (start : Snap) (row binder grade : Nat) (states : List Snap) (s : Snap) : Bool :=
  let alpha := alphabets start.prepare row
  s.valid && covered alpha s && ancestor s.matrix row binder s.active &&
  (match topAt s.matrix s.active with
    | none => false
    | some p => if p = ⟨row,binder⟩ then checkEnd start s row binder grade
                else checkPeel alpha states s)

/-- A finite envelope is a set of candidate snapshots in any order, not a
sequence of successful proposals. The verifier tests the one successor for
every nonterminal cell and the unmodified terminal copy for every hit. -/
def checkEnvelope (start : Snap) (row binder grade : Nat) (states : List Snap) : Bool :=
  start.valid && states.contains start.prepare &&
    decide (replay start.matrix start.trimWord = some start.prepare.matrix) &&
    states.all (checkCell start row binder grade states)

theorem checkEnvelope_sound {start : Snap} {row binder grade : Nat}
    {states : List Snap} (h : checkEnvelope start row binder grade states = true) :
    ∃ c : {c : Cert // Accepted start (.call row binder grade) c},
      certify start (.call row binder grade) = some c := by
  simp only [checkEnvelope, Bool.and_eq_true_iff, decide_eq_true_eq,
    List.all_eq_true] at h
  have cell := fun t (m : t ∈ states) => h.2 t m
  have reads : ∀ t, t ∈ states → t.valid = true ∧
      covered (alphabets start.prepare row) t = true ∧
      ancestor t.matrix row binder t.active = true := by
    intro t m
    have eq := cell t m
    simp only [checkCell, Bool.and_eq_true_iff] at eq
    exact ⟨eq.1.1.1, eq.1.1.2, eq.1.2⟩
  have L : PeelLaws row binder (alphabets start.prepare row) (· ∈ states) :=
    ⟨fun t m => (reads t m).1, fun t m => (reads t m).2.1,
      fun t m => (reads t m).2.2, by
      intro t p m hp nh
      have eq := cell t m
      simp only [checkCell, hp, if_neg nh, Bool.and_eq_true_iff] at eq
      exact checkPeel_sound eq.2⟩
  apply call_certify_success h.1.1.1 (List.contains_iff_mem.mp h.1.1.2) L
    (replay_sound h.1.2)
  intro t m hp
  have eq := cell t m
  simp only [checkCell, hp, Bool.and_eq_true_iff] at eq
  exact checkEnd_sound eq.2

def columns (alpha : List (Nat × List Nat)) : List (List Nat) :=
  match alpha with
  | [] => [[]]
  | (_,ds)::as => ds.flatMap fun d => (columns as).map (d :: ·)

/-- Work envelope for one fixed active column, generated without running
the search or supplying a trace. It enumerates the product of old-row
alphabets and the original possible active labels. Earlier columns and
labels remain fixed. Eligibility is tested
at the requested current edge; no change to canonical output ordering. -/
def digitBox (start : Snap) (row binder : Nat) : List Snap :=
  let s := start.prepare
  (columns (alphabets s 0)).flatMap fun col =>
    s.labels.eraseDups.filterMap fun label =>
      let t : Snap := ⟨trim (s.matrix.take s.active ++ [col]),s.active,
        s.labels.take s.active ++ [label]⟩
      if ancestor t.matrix row binder t.active then some t else none


end Z2LexicalBM4ShadowTotal
