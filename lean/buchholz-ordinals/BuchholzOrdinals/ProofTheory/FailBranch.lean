import BuchholzOrdinals.ProofTheory.SearchTreeSound

/-!
# Canonical Leftmost Failing Branch (`onFailBranchForm` & `SetCode.failBranch`, `§4.13b` Part 2a)

Establishes the pure combinatorics and `InfProof` lemmas for `onFailBranchForm` and
`SetCode.failBranch`:
1. Prefix/incompatibility trichotomy on paths, 4-phase bit determination at `4 * k + 1`,
   queue-drain depth `popDepth d0 idx`, and `.mem _ _ YVar` persistence below `4 * m + 1`.
2. `InfProof` combinators on `onFailBranchForm`: `fb_put_W`, `fb_stateAt_some`,
   `fb_prefix`, `fb_incompat`, `onFailBranch_step`, `onFailBranch_exists`,
   `failBranch_mem_pos`, `failBranch_mem_neg`, and `fb_all0_witness_N`.
-/
set_option autoImplicit false

namespace BuchholzOrdinals.ProofTheory

open PALogic.Spec
open L2Logic
open BuchholzOrdinals
open BuchholzOrdinals.Ordinal

/-! ## 1. Pure Path Prefix, Queue-Drain, and `4 * k + 1` Bit Lemmas -/

theorem take_succ_eq_snoc_getD : (p : List Nat) → (idx : Nat) → idx < p.length →
    p.take (idx + 1) = p.take idx ++ [p.getD idx 0]
  | [], _, h => nomatch h
  | x :: xs, 0, _ => by simp [List.getD]
  | x :: xs, idx + 1, h => by
    simp only [List.length_cons] at h
    have ih := take_succ_eq_snoc_getD xs idx (by omega)
    simp [List.take, List.getD, ih]

theorem list_prefix_or_diff : (p1 p2 : List Nat) →
    p1.take (min p1.length p2.length) = p2.take (min p1.length p2.length) ∨
    ∃ idx : Nat, idx < p1.length ∧ idx < p2.length ∧
      p1.take idx = p2.take idx ∧ p1.getD idx 0 ≠ p2.getD idx 0
  | [], _ => .inl (by simp)
  | _, [] => .inl (by simp)
  | x :: xs, y :: ys => by
    by_cases hxy : x = y
    · subst hxy
      have hmin : min (x :: xs).length (x :: ys).length = min xs.length ys.length + 1 := by
        simp [Nat.succ_min_succ]
      rcases list_prefix_or_diff xs ys with heq | ⟨idx, h1, h2, htake, hne⟩
      · left
        rw [hmin]; simp [List.take, heq]
      · right
        refine ⟨idx + 1, by simp; omega, by simp; omega, ?_, ?_⟩
        · simp [List.take, htake]
        · simpa [List.getD] using hne
    · right
      exact ⟨0, by simp, by simp, rfl, by simpa [List.getD] using hxy⟩

theorem eq_take_of_le {p1 p2 : List Nat} (hle : p1.length ≤ p2.length)
    (heq : p1.take (min p1.length p2.length) = p2.take (min p1.length p2.length)) :
    p2.take p1.length = p1 := by
  have hm : min p1.length p2.length = p1.length := Nat.min_eq_left hle
  rw [hm, List.take_length] at heq
  exact heq.symm

/-- Depth at which item at `st.queue[idx]?` (at depth `d0`) reaches `queue[0]?` on an odd step. -/
def popDepth (d0 idx : Nat) : Nat :=
  (if d0 % 2 == 1 then d0 else d0 + 1) + 2 * idx

theorem popDepth_odd (d0 idx : Nat) : popDepth d0 idx % 2 = 1 := by
  unfold popDepth
  by_cases h : d0 % 2 == 1
  · have h1 : d0 % 2 = 1 := beq_iff_eq.mp h
    simp [h]; omega
  · have h0 : d0 % 2 = 0 := by
      have : d0 % 2 ≠ 1 := fun hh => h (beq_iff_eq.mpr hh)
      omega
    simp [h]; omega

theorem popDepth_ge (d0 idx : Nat) : d0 ≤ popDepth d0 idx := by
  unfold popDepth; split <;> omega

theorem popDepth_bound {d0 idx : Nat} (hidx : idx ≤ d0) :
    popDepth d0 idx + 1 ≤ 3 * d0 + 2 := by
  unfold popDepth; split <;> omega

theorem stepTreeState_even_queue_get {YVar : Nat} {baseEnv0 : PA.Env}
    {d : Nat} {st st' : TreeState} {c idx : Nat}
    {item : ArithNNF × List (Nat × Nat)}
    (heven : d % 2 = 0)
    (hStep : stepTreeState YVar baseEnv0 d st c = some st')
    (hq : st.queue[idx]? = some item) :
    st'.queue[idx]? = some item := by
  have hlt : idx < st.queue.length := by
    apply Classical.byContradiction; intro hge
    rw [List.getElem?_eq_none (by omega)] at hq; nomatch hq
  unfold stepTreeState at hStep
  by_cases hd0 : d % 4 == 0
  · simp only [hd0, ↓reduceIte] at hStep
    cases c with
    | zero => injection hStep with h; subst h; exact hq
    | succ c1 =>
      cases c1 with
      | zero => injection hStep with h; subst h; exact hq
      | succ _ => nomatch hStep
  · have hd2 : (d % 4 == 2) = true := by
      have hne0 : d % 4 ≠ 0 := fun hh => hd0 (beq_iff_eq.mpr hh)
      exact beq_iff_eq.mpr (by omega)
    simp only [hd0, Bool.false_eq_true, hd2, ↓reduceIte] at hStep
    by_cases hc0 : c == 0
    · simp only [hc0, ↓reduceIte] at hStep
      cases hex : st.exPool[(nUnpair (nUnpair (d / 4)).1).1]? with
      | none => rw [hex] at hStep; injection hStep with h; subst h; exact hq
      | some tr =>
        rcases tr with ⟨z, A, loc⟩
        rw [hex] at hStep; injection hStep with h; subst h
        dsimp only
        rw [List.getElem?_append_left hlt, hq]
    · simp [hc0] at hStep

theorem stepTreeState_odd_queue_shift {YVar : Nat} {baseEnv0 : PA.Env}
    {d : Nat} {st st' : TreeState} {c idx : Nat}
    {item : ArithNNF × List (Nat × Nat)}
    (hodd : d % 2 = 1)
    (hStep : stepTreeState YVar baseEnv0 d st c = some st')
    (hq : st.queue[idx + 1]? = some item) :
    st'.queue[idx]? = some item := by
  have hd0 : (d % 4 == 0) = false := Bool.eq_false_iff.mpr fun h => by
    have := beq_iff_eq.mp h; omega
  have hd2 : (d % 4 == 2) = false := Bool.eq_false_iff.mpr fun h => by
    have := beq_iff_eq.mp h; omega
  unfold stepTreeState at hStep
  simp only [hd0, hd2, Bool.false_eq_true, ↓reduceIte] at hStep
  cases hq_st : st.queue with
  | nil => rw [hq_st] at hq; nomatch hq
  | cons hd rest =>
    rw [hq_st] at hq hStep
    simp only [List.getElem?_cons_succ] at hq
    have hlt : idx < rest.length := by
      apply Classical.byContradiction; intro hge
      rw [List.getElem?_eq_none (by omega)] at hq; nomatch hq
    have happ : ∀ sfx, (rest ++ sfx)[idx]? = some item := fun sfx => by
      rw [List.getElem?_append_left hlt, hq]
    rcases hd with ⟨φ, loc⟩
    cases φ with
    | eq _ _ _ | lt _ _ _ =>
      by_cases hc0 : c == 0
      · simp only [hc0, ↓reduceIte, Option.some.injEq] at hStep; subst hStep; exact hq
      · simp [hc0] at hStep
    | mem pos t Z =>
      by_cases hc0 : c == 0
      · simp only [hc0, ↓reduceIte] at hStep
        by_cases hZY : Z == YVar
        · simp only [hZY, ↓reduceIte] at hStep
          cases hbit : st.bits[t.eval (applyLoc baseEnv0 loc)]? with
          | some _ => rw [hbit] at hStep; injection hStep with h; subst h; exact hq
          | none => rw [hbit] at hStep; injection hStep with h; subst h; exact happ _
        · simp only [hZY, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
          subst hStep; exact hq
      · simp [hc0] at hStep
    | or _ _ =>
      by_cases hc0 : c == 0
      · simp only [hc0, ↓reduceIte, Option.some.injEq] at hStep; subst hStep; exact happ _
      · simp [hc0] at hStep
    | and _ _ =>
      cases c with
      | zero => injection hStep with h; subst h; exact happ _
      | succ c1 =>
        cases c1 with
        | zero => injection hStep with h; subst h; exact happ _
        | succ _ => nomatch hStep
    | ex0 _ _ =>
      by_cases hc0 : c == 0
      · simp only [hc0, ↓reduceIte, Option.some.injEq] at hStep; subst hStep; exact hq
      · simp [hc0] at hStep
    | all0 _ _ =>
      injection hStep with h; subst h; exact happ _

private theorem stateAtAux_odd_drain [HydraRule] {YVar : Nat} {baseEnv0 : PA.Env}
    {item : ArithNNF × List (Nat × Nat)} :
    ∀ (idx d : Nat) (st : TreeState) (sfx : List Nat) {st_end : TreeState},
    d % 2 = 1 →
    sfx.length = 2 * idx →
    st.queue[idx]? = some item →
    stateAtAux YVar baseEnv0 d st sfx = some st_end →
    ∃ rest, st_end.queue = item :: rest
  | 0, _, st, [], _, _, _, hq, hEq => by
    injection hEq with h; subst h
    cases hq_st : st.queue with
    | nil => rw [hq_st] at hq; nomatch hq
    | cons hd tl =>
      rw [hq_st, List.getElem?_cons_zero, Option.some.injEq] at hq
      subst hq; exact ⟨tl, rfl⟩
  | 0, _, _, _ :: _, _, _, hlen, _, _ => by simp at hlen
  | idx + 1, _, _, [], _, _, hlen, _, _ => by simp at hlen
  | idx + 1, _, _, [_], _, _, hlen, _, _ => by simp at hlen; omega
  | idx + 1, d, st, c1 :: c2 :: cs, _, hodd, hlen, hq, hEq => by
    simp only [stateAtAux] at hEq
    cases hst1 : stepTreeState YVar baseEnv0 d st c1 with
    | none => rw [hst1] at hEq; nomatch hEq
    | some st1 =>
      rw [hst1] at hEq
      dsimp only at hEq
      cases hst2 : stepTreeState YVar baseEnv0 (d + 1) st1 c2 with
      | none => rw [hst2] at hEq; nomatch hEq
      | some st2 =>
        rw [hst2] at hEq
        have hq1 := stepTreeState_odd_queue_shift hodd hst1 hq
        have hq2 := stepTreeState_even_queue_get (by omega) hst2 hq1
        have hcs_len : cs.length = 2 * idx := by simp at hlen; omega
        exact stateAtAux_odd_drain idx (d + 2) st2 cs (by omega) hcs_len hq2 hEq

theorem stateAt_queue_at_popDepth [HydraRule] {φ0 : ArithNNF} {YVar : Nat} {baseEnv0 : PA.Env}
    {p0 p1 : List Nat} {st0 st1 : TreeState} {idx : Nat}
    {item : ArithNNF × List (Nat × Nat)}
    (hst0 : stateAt φ0 YVar baseEnv0 p0 = some st0)
    (hq0 : st0.queue[idx]? = some item)
    (hpfx : p1.take p0.length = p0)
    (hlen1 : p1.length = popDepth p0.length idx)
    (hst1 : stateAt φ0 YVar baseEnv0 p1 = some st1) :
    ∃ rest, st1.queue = item :: rest := by
  have hsplit : p1 = p0 ++ p1.drop p0.length := by
    conv => lhs; rw [← List.take_append_drop p0.length p1, hpfx]
  let sfx := p1.drop p0.length
  have hsfx_len : sfx.length = popDepth p0.length idx - p0.length := by
    simp [sfx, hlen1]
  unfold stateAt at hst0 hst1
  rw [hsplit, stateAtAux_append, hst0] at hst1
  simp only [Nat.zero_add] at hst1
  change stateAtAux YVar baseEnv0 p0.length st0 sfx = some st1 at hst1
  unfold popDepth at hsfx_len
  by_cases hodd : p0.length % 2 == 1
  · have hodd' : p0.length % 2 = 1 := beq_iff_eq.mp hodd
    simp only [hodd, ↓reduceIte] at hsfx_len
    exact stateAtAux_odd_drain idx p0.length st0 sfx hodd' (by omega) hq0 hst1
  · have heven : p0.length % 2 = 0 := by
      have : p0.length % 2 ≠ 1 := fun hh => hodd (beq_iff_eq.mpr hh)
      omega
    simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hsfx_len
    cases hsfx : sfx with
    | nil => rw [hsfx] at hsfx_len; simp at hsfx_len; omega
    | cons c0 cs =>
      rw [hsfx] at hst1 hsfx_len
      simp only [stateAtAux] at hst1
      cases hstep0 : stepTreeState YVar baseEnv0 p0.length st0 c0 with
      | none => rw [hstep0] at hst1; nomatch hst1
      | some st0' =>
        rw [hstep0] at hst1
        have hq0' := stepTreeState_even_queue_get heven hstep0 hq0
        exact stateAtAux_odd_drain idx (p0.length + 1) st0' cs (by omega)
          (by simp at hsfx_len; omega) hq0' hst1

/-- At depth `4 * k + 1 ≤ p.length`, `p.getD (4 * k) 0` is `0` or `1` and determines `st.bits[k]?`! -/
theorem stateAt_bit_at_4k [HydraRule] {φ0 : ArithNNF} {YVar : Nat} {baseEnv0 : PA.Env}
    {p : List Nat} {st : TreeState} {k : Nat}
    (hst : stateAt φ0 YVar baseEnv0 p = some st)
    (hlen : 4 * k + 1 ≤ p.length) :
    (p.getD (4 * k) 0 = 0 ∧ st.bits[k]? = some false) ∨
    (p.getD (4 * k) 0 = 1 ∧ st.bits[k]? = some true) := by
  have hp_split : p = p.take (4 * k + 1) ++ p.drop (4 * k + 1) :=
    (List.take_append_drop (4 * k + 1) p).symm
  rw [hp_split] at hst
  obtain ⟨st_k1, hst_k1, hbits_mono, _⟩ := stateAt_append_monotone hst
  have htake_snoc : p.take (4 * k + 1) = p.take (4 * k) ++ [p.getD (4 * k) 0] :=
    take_succ_eq_snoc_getD p (4 * k) (by omega)
  rw [htake_snoc, stateAt_snoc] at hst_k1
  cases hst_k : stateAt φ0 YVar baseEnv0 (p.take (4 * k)) with
  | none => rw [hst_k] at hst_k1; nomatch hst_k1
  | some st_k =>
    rw [hst_k] at hst_k1
    have hlen_k : (p.take (4 * k)).length = 4 * k := List.length_take_of_le (by omega)
    have hInv_k := stateAt_inv hst_k
    have hbits_len : st_k.bits.length = k := by
      rw [hInv_k.bits_len, hlen_k]; omega
    rw [hlen_k] at hst_k1
    dsimp only at hst_k1
    have hd0 : (4 * k % 4 == 0) = true := beq_iff_eq.mpr (by omega)
    unfold stepTreeState at hst_k1
    simp only [hd0, ↓reduceIte] at hst_k1
    cases hc : p.getD (4 * k) 0 with
    | zero =>
      rw [hc] at hst_k1; injection hst_k1 with hEq; subst hEq
      have hk_bit : (st_k.bits ++ [false])[k]? = some false := by
        rw [List.getElem?_append_right (by omega)]
        simp [hbits_len]
      exact .inl ⟨rfl, hbits_mono k false hk_bit⟩
    | succ c1 =>
      cases c1 with
      | zero =>
        rw [hc] at hst_k1; injection hst_k1 with hEq; subst hEq
        have hk_bit : (st_k.bits ++ [true])[k]? = some true := by
          rw [List.getElem?_append_right (by omega)]
          simp [hbits_len]
        exact .inr ⟨rfl, hbits_mono k true hk_bit⟩
      | succ _ => rw [hc] at hst_k1; nomatch hst_k1

/-- `.mem pos t YVar` stays in `queue` across every step at depth `d < 4 * mv + 1`! -/
theorem stepTreeState_memY_persists {φ0 : ArithNNF} {YVar : Nat} {baseEnv0 : PA.Env}
    {d : Nat} {st st' : TreeState} {c : Nat}
    {pos : Bool} {t : PA.Term} {loc : List (Nat × Nat)}
    (hInv : StateInv φ0 d st)
    (hlt : d < 4 * t.eval (applyLoc baseEnv0 loc) + 1)
    (hStep : stepTreeState YVar baseEnv0 d st c = some st')
    (hmem : (.mem pos t YVar, loc) ∈ st.queue) :
    (.mem pos t YVar, loc) ∈ st'.queue := by
  let mv := t.eval (applyLoc baseEnv0 loc)
  unfold stepTreeState at hStep
  by_cases hd0 : d % 4 == 0
  · simp only [hd0, ↓reduceIte] at hStep
    cases c with
    | zero => injection hStep with h; subst h; exact hmem
    | succ c1 =>
      cases c1 with
      | zero => injection hStep with h; subst h; exact hmem
      | succ _ => nomatch hStep
  · have hne0 : d % 4 ≠ 0 := fun h => hd0 (beq_iff_eq.mpr h)
    have hd_lt_4mv : d < 4 * mv := by change d < 4 * mv + 1 at hlt; omega
    have hbits_le : st.bits.length ≤ mv := by
      rw [hInv.bits_len]; omega
    simp only [hd0, Bool.false_eq_true, ↓reduceIte] at hStep
    by_cases hd2 : d % 4 == 2
    · simp only [hd2, ↓reduceIte] at hStep
      by_cases hc0 : c == 0
      · simp only [hc0, ↓reduceIte] at hStep
        cases hex : st.exPool[(nUnpair (nUnpair (d / 4)).1).1]? with
        | none => rw [hex] at hStep; injection hStep with h; subst h; exact hmem
        | some tr =>
          rcases tr with ⟨z, A, l'⟩
          rw [hex] at hStep; injection hStep with h; subst h
          exact List.mem_append_left _ hmem
      · simp [hc0] at hStep
    · simp only [hd2, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hq : st.queue with
      | nil => rw [hq] at hmem; nomatch hmem
      | cons hd rest =>
        rw [hq] at hmem hStep
        rcases List.mem_cons.mp hmem with rfl | hrest
        · -- `hd = (.mem pos t YVar, loc)`! Since `st.bits.length ≤ mv`, `st.bits[mv]? = none`!
          by_cases hc0 : c == 0
          · have hnone : st.bits[t.eval (applyLoc baseEnv0 loc)]? = none :=
              List.getElem?_eq_none hbits_le
            simp only [hc0, beq_self_eq_true, ↓reduceIte, hnone, Option.some.injEq] at hStep
            subst hStep
            exact List.mem_append_right _ List.mem_cons_self
          · simp [hc0] at hStep
        · rcases hd with ⟨φ, l'⟩
          cases φ with
          | eq _ _ _ | lt _ _ _ | ex0 _ _ =>
            by_cases hc0 : c == 0
            · simp only [hc0, ↓reduceIte, Option.some.injEq] at hStep; subst hStep; exact hrest
            · simp [hc0] at hStep
          | mem pos' t' Z' =>
            by_cases hc0 : c == 0
            · simp only [hc0, ↓reduceIte] at hStep
              by_cases hZY : Z' == YVar
              · simp only [hZY, ↓reduceIte] at hStep
                cases hbit : st.bits[t'.eval (applyLoc baseEnv0 l')]? with
                | some _ => rw [hbit] at hStep; injection hStep with h; subst h; exact hrest
                | none =>
                  rw [hbit] at hStep; injection hStep with h; subst h
                  exact List.mem_append_left _ hrest
              · simp only [hZY, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
                subst hStep; exact hrest
            · simp [hc0] at hStep
          | or _ _ =>
            by_cases hc0 : c == 0
            · simp only [hc0, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
              exact List.mem_append_left _ hrest
            · simp [hc0] at hStep
          | and _ _ =>
            cases c with
            | zero => injection hStep with h; subst h; exact List.mem_append_left _ hrest
            | succ c1 =>
              cases c1 with
              | zero => injection hStep with h; subst h; exact List.mem_append_left _ hrest
              | succ _ => nomatch hStep
          | all0 _ _ =>
            injection hStep with h; subst h; exact List.mem_append_left _ hrest

private theorem stateAtAux_memY_persists [HydraRule] {φ0 : ArithNNF} {YVar : Nat} {baseEnv0 : PA.Env}
    {pos : Bool} {t : PA.Term} {loc : List (Nat × Nat)} :
    ∀ (d : Nat) (st : TreeState) (sfx : List Nat) {st_end : TreeState},
      StateInv φ0 d st →
      (.mem pos t YVar, loc) ∈ st.queue →
      d + sfx.length ≤ 4 * t.eval (applyLoc baseEnv0 loc) + 1 →
      stateAtAux YVar baseEnv0 d st sfx = some st_end →
      (.mem pos t YVar, loc) ∈ st_end.queue
  | _, st, [], _, _, hm, _, hEq => by injection hEq with h; subst h; exact hm
  | d, st, c :: cs, _, hInv, hm, hbnd, hEq => by
    simp only [stateAtAux] at hEq
    cases hst : stepTreeState YVar baseEnv0 d st c with
    | none => rw [hst] at hEq; nomatch hEq
    | some st' =>
      rw [hst] at hEq
      have hd_lt : d < 4 * t.eval (applyLoc baseEnv0 loc) + 1 := by simp at hbnd; omega
      exact stateAtAux_memY_persists (d + 1) st' cs (stepTreeState_inv hInv hst)
        (stepTreeState_memY_persists hInv hd_lt hst hm)
        (by simp at hbnd ⊢; omega) hEq

theorem stateAt_memY_persists [HydraRule] {φ0 : ArithNNF} {YVar : Nat} {baseEnv0 : PA.Env}
    {p0 p1 : List Nat} {st0 st1 : TreeState}
    {pos : Bool} {t : PA.Term} {loc : List (Nat × Nat)}
    (hst0 : stateAt φ0 YVar baseEnv0 p0 = some st0)
    (hmem0 : (.mem pos t YVar, loc) ∈ st0.queue)
    (hpfx : p1.take p0.length = p0)
    (hle1 : p1.length ≤ 4 * t.eval (applyLoc baseEnv0 loc) + 1)
    (hst1 : stateAt φ0 YVar baseEnv0 p1 = some st1) :
    (.mem pos t YVar, loc) ∈ st1.queue := by
  have hsplit : p1 = p0 ++ p1.drop p0.length := by
    conv => lhs; rw [← List.take_append_drop p0.length p1, hpfx]
  let sfx := p1.drop p0.length
  have hsfx_bound : p0.length + sfx.length ≤ 4 * t.eval (applyLoc baseEnv0 loc) + 1 := by
    have : p0.length + sfx.length = p1.length := by
      rw [← List.length_append, ← hsplit]
    omega
  have hInv0 := stateAt_inv hst0
  unfold stateAt at hst0 hst1
  rw [hsplit, stateAtAux_append, hst0] at hst1
  simp only [Nat.zero_add] at hst1
  exact stateAtAux_memY_persists p0.length st0 sfx hInv0 hmem0 hsfx_bound hst1

/-! ## 2. `InfProof` Combinators on `onFailBranchForm` and `SetCode.failBranch` -/

/-- Extract `W (path.take m)` into the sequent from `(onFailBranchForm S_tree n path).neg ∈ Γ`! -/
theorem fb_put_W [HydraRule] (rules : OrdRules) {r d K : Nat}
    {S_tree : SetCode} {n m : Nat} {path : List Nat} {Γ : List InfForm}
    (hK : 2 ≤ K) (hd : 1 ≤ d)
    (hm_le : m ≤ path.length)
    (hFB : (onFailBranchForm S_tree n path).neg ∈ Γ)
    (hCont : InfProof r (towerOmega d) K (.atomP true S_tree (.node n (path.take m)) :: Γ)) :
    InfProof r (towerOmega (d + 3)) K Γ := by
  have hShape : (onFailBranchForm S_tree n path).neg =
      .or (.ex0 (fun m' => .and (.lit (decide (m' ≤ path.length)))
            (.atomP true S_tree (.node n (path.take m')))))
          (.ex0 (fun idx => .and (.lit (decide (idx < path.length)))
            (.ex0 (fun c' => .and (.lit (decide (c' < path.getD idx 0)))
              (.atomP false S_tree (.node n (path.take idx ++ [c']))))))) := by
    simp [onFailBranchForm, InfForm.neg]
  rw [hShape] at hFB
  refine inf_or_tower rules (by omega) hFB ?_
  refine inf_ex0_tower rules (d := d + 1) m (by omega) List.mem_cons_self ?_
  refine inf_and_tower rules (d := d) (by omega) hd List.mem_cons_self ?_ ?_
  · have hdec : decide (m ≤ path.length) = true := decide_eq_true hm_le
    rw [hdec]; exact .axLit (hasOmega_towerOmega hd) List.mem_cons_self
  · exact weaken_ctx rules hCont (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hmg
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmg))))

private theorem take_append_of_le : (xs ys : List Nat) → {m : Nat} → m ≤ xs.length →
    (xs ++ ys).take m = xs.take m
  | _, _, 0, _ => by simp
  | [], _, _ + 1, h => by simp at h
  | x :: xs, ys, m + 1, h => by
    simp only [List.length_cons] at h
    simp [List.take, take_append_of_le xs ys (m := m) (by omega)]

private theorem getD_append_left : (xs ys : List Nat) → {idx : Nat} → idx < xs.length →
    (xs ++ ys).getD idx 0 = xs.getD idx 0
  | [], _, _, h => nomatch h
  | x :: _, _, 0, _ => by simp [List.getD]
  | _ :: xs, ys, idx + 1, h => by
    simp only [List.length_cons] at h
    simpa [List.getD] using getD_append_left xs ys (idx := idx) (by omega)

private theorem getD_snoc_self : (xs : List Nat) → (c : Nat) →
    (xs ++ [c]).getD xs.length 0 = c
  | [], c => by simp [List.getD]
  | _ :: xs, c => getD_snoc_self xs c

private theorem getD_take_of_lt : (xs : List Nat) → {k idx : Nat} → idx < k →
    (xs.take k).getD idx 0 = xs.getD idx 0
  | [], _, _, _ => by simp [List.getD]
  | _, 0, _, h => nomatch h
  | x :: _, _ + 1, 0, _ => by simp [List.take, List.getD]
  | _ :: xs, k + 1, idx + 1, h => by
    simpa [List.take, List.getD] using getD_take_of_lt xs (k := k) (idx := idx) (by omega)

/-- Extract `(W (path.take idx ++ [c'])).neg` into the sequent from `(onFailBranchForm S_tree n path).neg ∈ Γ`! -/
theorem fb_put_min_negW [HydraRule] (rules : OrdRules) {r d K : Nat}
    {S_tree : SetCode} {n idx c' : Nat} {path : List Nat} {Γ : List InfForm}
    (hK : 2 ≤ K) (hd : 1 ≤ d)
    (hidx : idx < path.length)
    (hc' : c' < path.getD idx 0)
    (hFB : (onFailBranchForm S_tree n path).neg ∈ Γ)
    (hCont : InfProof r (towerOmega d) K
      (.atomP false S_tree (.node n (path.take idx ++ [c'])) :: Γ)) :
    InfProof r (towerOmega (d + 5)) K Γ := by
  have hShape : (onFailBranchForm S_tree n path).neg =
      .or (.ex0 (fun m' => .and (.lit (decide (m' ≤ path.length)))
            (.atomP true S_tree (.node n (path.take m')))))
          (.ex0 (fun i' => .and (.lit (decide (i' < path.length)))
            (.ex0 (fun c0 => .and (.lit (decide (c0 < path.getD i' 0)))
              (.atomP false S_tree (.node n (path.take i' ++ [c0]))))))) := by
    simp [onFailBranchForm, InfForm.neg]
  rw [hShape] at hFB
  refine inf_or_tower rules (by omega) hFB ?_
  refine inf_ex0_tower rules (d := d + 3) idx (by omega)
    (List.mem_cons_of_mem _ List.mem_cons_self) ?_
  refine inf_and_tower rules (d := d + 2) (by omega) (by omega) List.mem_cons_self ?_ ?_
  · rw [decide_eq_true hidx]
    exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
  · refine inf_ex0_tower rules (d := d + 1) c' (by omega) List.mem_cons_self ?_
    refine inf_and_tower rules (d := d) (by omega) hd List.mem_cons_self ?_ ?_
    · rw [decide_eq_true hc']
      exact .axLit (hasOmega_towerOmega hd) List.mem_cons_self
    · exact weaken_ctx rules hCont (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hmg
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmg))))))

/-- If `stateAt ... path = none`, `(onFailBranchForm S_tree n path).neg ∈ Γ` closes immediately! -/
theorem fb_stateAt_none_elim [HydraRule] (rules : OrdRules) {r K : Nat}
    {α : L2.Form} {xVar YVar : Nat} {ρ : List (Nat × Nat)} {σ : List (Nat × SetCode)}
    {n : Nat} {path : List Nat} {Γ : List InfForm}
    (hK : 2 ≤ K)
    (hNone : stateAt (toArithNNF true α) YVar ((lookupNum ρ).update xVar n) path = none)
    (hFB : (onFailBranchForm (.pi11 α xVar YVar ρ σ) n path).neg ∈ Γ) :
    InfProof r (towerOmega 6) K Γ := by
  refine fb_put_W rules hK (d := 3) (by omega) (Nat.le_refl _) hFB ?_
  rw [List.take_length]
  refine inf_stepP_tower rules hK (by omega) List.mem_cons_self ?_
  have hu : unfoldSetCode (.pi11 α xVar YVar ρ σ) (.node n path) = .lit true := by
    simp [unfoldSetCode, unfoldTreeNode, hNone]
  rw [hu]
  exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self

/-- Any two incompatible paths on `onFailBranchForm` yield an immediate contradiction at `towerOmega 10`! -/
theorem fb_incompat [HydraRule] (rules : OrdRules) {r K : Nat}
    {S_tree : SetCode} {n : Nat} {p1 p2 : List Nat} {Γ : List InfForm}
    (hK : 2 ≤ K)
    (hne : p1.take (min p1.length p2.length) ≠ p2.take (min p1.length p2.length))
    (hFB1 : (onFailBranchForm S_tree n p1).neg ∈ Γ)
    (hFB2 : (onFailBranchForm S_tree n p2).neg ∈ Γ) :
    InfProof r (towerOmega 10) K Γ := by
  rcases list_prefix_or_diff p1 p2 with heq | ⟨idx, h1, h2, htake, hdiff⟩
  · exact absurd heq hne
  · by_cases hlt : p1.getD idx 0 < p2.getD idx 0
    · refine inf_mono_tower rules (d1 := 9) (by omega) ?_
      refine fb_put_W rules hK (d := 6) (by omega) (m := idx + 1) (by omega) hFB1 ?_
      rw [take_succ_eq_snoc_getD p1 idx h1, htake]
      refine fb_put_min_negW rules hK (d := 1) (by omega) h2 hlt
        (List.mem_cons_of_mem _ hFB2) ?_
      exact .axAtom (hasOmega_towerOmega (Nat.le_refl 1))
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    · have hlt2 : p2.getD idx 0 < p1.getD idx 0 := by omega
      refine inf_mono_tower rules (d1 := 9) (by omega) ?_
      refine fb_put_W rules hK (d := 6) (by omega) (m := idx + 1) (by omega) hFB2 ?_
      rw [take_succ_eq_snoc_getD p2 idx h2, ← htake]
      refine fb_put_min_negW rules hK (d := 1) (by omega) h1 hlt2
        (List.mem_cons_of_mem _ hFB1) ?_
      exact .axAtom (hasOmega_towerOmega (Nat.le_refl 1))
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self

/-- Any prefix `path.take k` (`k ≤ path.length`) of a failing-branch path satisfies `onFailBranchForm`! -/
theorem fb_prefix [HydraRule] (rules : OrdRules) {r K : Nat}
    {S_tree : SetCode} {n k : Nat} {path : List Nat} {Γ : List InfForm}
    (hK : 2 ≤ K) (hk : k ≤ path.length)
    (hFB : (onFailBranchForm S_tree n path).neg ∈ Γ) :
    InfProof r (towerOmega 11) K (onFailBranchForm S_tree n (path.take k) :: Γ) := by
  have hlen_tk : (path.take k).length = k := List.length_take_of_le hk
  unfold onFailBranchForm
  refine inf_and_tower rules (d := 10) (by omega) (by omega) List.mem_cons_self ?_ ?_
  · refine inf_mono_tower rules (d1 := 6) (by omega) ?_
    refine inf_all0_tower rules (d := 5) (by omega) List.mem_cons_self (fun m => ?_)
    refine inf_or_tower rules (d := 4) (by omega) List.mem_cons_self ?_
    by_cases hm : m ≤ k
    · have htk : (path.take k).take m = path.take m := by
        rw [List.take_take, Nat.min_eq_left hm]
      rw [htk]
      refine fb_put_W rules hK (d := 1) (by omega) (Nat.le_trans hm hk)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ hFB))))) ?_
      exact .axAtom (hasOmega_towerOmega (Nat.le_refl 1))
        List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · have hdec : (!decide (m ≤ (path.take k).length)) = true := by simp [hlen_tk, hm]
      rw [hdec]; exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
  · refine inf_all0_tower rules (d := 9) (by omega) List.mem_cons_self (fun idx => ?_)
    refine inf_or_tower rules (d := 8) (by omega) List.mem_cons_self ?_
    by_cases hidx : idx < k
    · refine inf_all0_tower rules (d := 7) (by omega)
        (List.mem_cons_of_mem _ List.mem_cons_self) (fun c' => ?_)
      refine inf_or_tower rules (d := 6) (by omega) List.mem_cons_self ?_
      have hget : (path.take k).getD idx 0 = path.getD idx 0 := getD_take_of_lt path hidx
      have htk : (path.take k).take idx = path.take idx := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      by_cases hc' : c' < path.getD idx 0
      · rw [htk]
        refine fb_put_min_negW rules hK (d := 1) (by omega) (by omega) hc'
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hFB)))))))) ?_
        exact .axAtom (hasOmega_towerOmega (Nat.le_refl 1))
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          List.mem_cons_self
      · have hdec : (!decide (c' < (path.take k).getD idx 0)) = true := by
          rw [hget]; simp only [hc', decide_false, Bool.not_false]
        rw [hdec]; exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
    · have hdec : (!decide (idx < (path.take k).length)) = true := by simp [hlen_tk, hidx]
      rw [hdec]; exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self

/-- Extend `onFailBranchForm S_tree n path` by one failing step `c` given `∀ c' < c, W (path ++ [c'])`! -/
theorem fb_extend [HydraRule] (rules : OrdRules) {r d0 K : Nat}
    {S_tree : SetCode} {n c : Nat} {path : List Nat} {Γ : List InfForm}
    (hK : 2 ≤ K) (hd0 : 1 ≤ d0)
    (hFB : (onFailBranchForm S_tree n path).neg ∈ Γ)
    (hW_c : InfForm.atomP true S_tree (.node n (path ++ [c])) ∈ Γ)
    (hPrev : ∀ c' : Nat, c' < c →
      InfProof r (towerOmega d0) K (.atomP true S_tree (.node n (path ++ [c'])) :: Γ)) :
    InfProof r (towerOmega (d0 + 10)) K (onFailBranchForm S_tree n (path ++ [c]) :: Γ) := by
  have hlen_snoc : (path ++ [c]).length = path.length + 1 := by simp
  unfold onFailBranchForm
  refine inf_and_tower rules (d := d0 + 9) (by omega) (by omega) List.mem_cons_self ?_ ?_
  · refine inf_mono_tower rules (d1 := 6) (by omega) ?_
    refine inf_all0_tower rules (d := 5) (by omega) List.mem_cons_self (fun m => ?_)
    refine inf_or_tower rules (d := 4) (by omega) List.mem_cons_self ?_
    by_cases hm_le : m ≤ path.length
    · rw [take_append_of_le path [c] hm_le]
      refine fb_put_W rules hK (d := 1) (by omega) hm_le
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ hFB))))) ?_
      exact .axAtom (hasOmega_towerOmega (Nat.le_refl 1))
        List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · by_cases hm_eq : m = path.length + 1
      · subst hm_eq
        have htk_all : (path ++ [c]).take (path.length + 1) = path ++ [c] := by
          rw [← hlen_snoc, List.take_length]
        rw [htk_all]
        exact .axAtom (hasOmega_towerOmega (by omega))
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hW_c)))))
          (List.mem_cons_of_mem _ List.mem_cons_self)
      · have hdec : (!decide (m ≤ (path ++ [c]).length)) = true := by
          rw [hlen_snoc]; simp [show ¬(m ≤ path.length + 1) by omega]
        rw [hdec]; exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
  · refine inf_all0_tower rules (d := d0 + 8) (by omega) List.mem_cons_self (fun idx => ?_)
    refine inf_or_tower rules (d := d0 + 7) (by omega) List.mem_cons_self ?_
    by_cases hidx_lt : idx < path.length
    · refine inf_all0_tower rules (d := d0 + 6) (by omega)
        (List.mem_cons_of_mem _ List.mem_cons_self) (fun c' => ?_)
      refine inf_or_tower rules (d := d0 + 5) (by omega) List.mem_cons_self ?_
      have htk : (path ++ [c]).take idx = path.take idx :=
        take_append_of_le path [c] (Nat.le_of_lt hidx_lt)
      have hgd : (path ++ [c]).getD idx 0 = path.getD idx 0 :=
        getD_append_left path [c] hidx_lt
      by_cases hc' : c' < path.getD idx 0
      · rw [htk]
        refine inf_mono_tower rules (d1 := 6) (by omega) ?_
        refine fb_put_min_negW rules hK (d := 1) (by omega) hidx_lt hc'
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hFB)))))))) ?_
        exact .axAtom (hasOmega_towerOmega (Nat.le_refl 1))
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          List.mem_cons_self
      · have hdec : (!decide (c' < (path ++ [c]).getD idx 0)) = true := by
          rw [hgd]; simp only [hc', decide_false, Bool.not_false]
        rw [hdec]; exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
    · by_cases hidx_eq : idx = path.length
      · subst hidx_eq
        refine inf_all0_tower rules (d := d0 + 6) (by omega)
          (List.mem_cons_of_mem _ List.mem_cons_self) (fun c' => ?_)
        refine inf_or_tower rules (d := d0 + 5) (by omega) List.mem_cons_self ?_
        have htk : (path ++ [c]).take path.length = path := by
          rw [take_append_of_le path [c] (Nat.le_refl _), List.take_length]
        have hgd : (path ++ [c]).getD path.length 0 = c := getD_snoc_self path c
        by_cases hc' : c' < c
        · rw [htk]
          refine inf_mono_tower rules (d1 := d0) (by omega) ?_
          exact weaken_ctx rules (hPrev c' hc') (fun X hX => by
            rcases List.mem_cons.mp hX with rfl | hmg
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmg))))))))
        · have hdec : (!decide (c' < (path ++ [c]).getD path.length 0)) = true := by
            rw [hgd]; simp only [hc', decide_false, Bool.not_false]
          rw [hdec]; exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
      · have hdec : (!decide (idx < (path ++ [c]).length)) = true := by
          rw [hlen_snoc]; simp [show ¬(idx < path.length + 1) by omega]
        rw [hdec]; exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self

/-- On an odd `.all0` node `p`, `(onFailBranchForm S_tree n (p ++ [c])).neg ∈ Γ` proves `N(c)`! -/
theorem fb_all0_witness_N [HydraRule] (rules : OrdRules) {r K : Nat}
    {α : L2.Form} {xVar YVar : Nat} {ρ : List (Nat × Nat)} {σ : List (Nat × SetCode)}
    {n c z : Nat} {A : ArithNNF} {loc : List (Nat × Nat)}
    {rest : List (ArithNNF × List (Nat × Nat))} {p : List Nat} {st_pop : TreeState}
    {Γ : List InfForm}
    (hK : 2 ≤ K)
    (hst : stateAt (toArithNNF true α) YVar ((lookupNum ρ).update xVar n) p = some st_pop)
    (hodd : p.length % 2 = 1)
    (hq : st_pop.queue = (.all0 z A, loc) :: rest)
    (hFB : (onFailBranchForm (.pi11 α xVar YVar ρ σ) n (p ++ [c])).neg ∈ Γ) :
    InfProof r (towerOmega 14) K (.guardN true c :: Γ) := by
  let S_tree := SetCode.pi11 α xVar YVar ρ σ
  have hd0 : (p.length % 4 == 0) = false := Bool.eq_false_iff.mpr fun h => by
    have := beq_iff_eq.mp h; omega
  have hd2 : (p.length % 4 == 2) = false := Bool.eq_false_iff.mpr fun h => by
    have := beq_iff_eq.mp h; omega
  refine fb_put_W rules hK (d := 11) (by omega) (m := p.length) (by simp)
    (List.mem_cons_of_mem _ hFB) ?_
  have htk : (p ++ [c]).take p.length = p := by
    rw [take_append_of_le p [c] (Nat.le_refl _), List.take_length]
  rw [htk]
  refine inf_stepP_tower rules hK (by omega) List.mem_cons_self ?_
  have hu : unfoldSetCode S_tree (.node n p) =
      .all0 (fun c0 => .or (.guardN false c0) (.atomP true S_tree (.node n (p ++ [c0])))) := by
    simp [S_tree, unfoldSetCode, unfoldTreeNode, hst, hd0, hd2, hq]
  rw [hu]
  refine inf_all0_tower rules (d := 9) (by omega) List.mem_cons_self (fun c0 => ?_)
  refine inf_or_tower rules (d := 8) (by omega) List.mem_cons_self ?_
  by_cases hle : c ≤ c0
  · refine inf_mono_tower rules (d1 := 3) (by omega) ?_
    have hn_le := prove_N_le rules (r := r) (K := K) hK hle
      (Γ := InfForm.guardN false c0 :: Γ) List.mem_cons_self
    exact weaken_ctx rules hn_le (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hx1
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      · rcases List.mem_cons.mp hx1 with rfl | hmg
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmg))))))
  · have hc0_lt : c0 < c := by omega
    refine inf_mono_tower rules (d1 := 6) (by omega) ?_
    have hidx : p.length < (p ++ [c]).length := by simp
    have hgd : c0 < (p ++ [c]).getD p.length 0 := by rw [getD_snoc_self]; exact hc0_lt
    refine fb_put_min_negW rules hK (d := 1) (by omega) hidx hgd
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hFB)))))) ?_
    rw [htk]
    exact .axAtom (hasOmega_towerOmega (Nat.le_refl 1))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      List.mem_cons_self

/-- Helper for deterministic `c = 0` extension of `onFailBranchForm`! -/
private theorem fb_step_zero [HydraRule] (rules : OrdRules) {r K : Nat}
    {S_tree : SetCode} {n : Nat} {path : List Nat} {Γ : List InfForm}
    (hK : 2 ≤ K)
    (hFB : (onFailBranchForm S_tree n path).neg ∈ Γ)
    (hW0 : InfForm.atomP true S_tree (.node n (path ++ [0])) ∈ Γ) :
    InfProof r (towerOmega 13) K
      (.ex0 (fun c => .and (.guardN true c) (onFailBranchForm S_tree n (path ++ [c]))) :: Γ) := by
  refine inf_ex0_tower rules (d := 12) 0 (by omega) List.mem_cons_self ?_
  refine inf_and_tower rules (d := 11) (by omega) (by omega) List.mem_cons_self ?_ ?_
  · exact inf_mono_tower rules (d1 := 1) (by omega) prove_N_zero
  · have h_ext := fb_extend rules (r := r) (d0 := 1) hK (Nat.le_refl 1) hFB hW0 (fun _ hc => nomatch hc)
    exact weaken_ctx rules h_ext (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hmg
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmg)))

/-- One-step extension along the canonical leftmost failing branch (`onFailBranch_step`)! -/
theorem onFailBranch_step [HydraRule] (rules : OrdRules) {r K : Nat}
    {α : L2.Form} {xVar YVar : Nat} {ρ : List (Nat × Nat)} {σ : List (Nat × SetCode)}
    {n : Nat} {path : List Nat} {Γ : List InfForm}
    (hr : 3 ≤ r) (hK : 4 ≤ K)
    (hFB : (onFailBranchForm (.pi11 α xVar YVar ρ σ) n path).neg ∈ Γ)
    (hGd : InfForm.guardN false path.length ∈ Γ) :
    let S_tree := SetCode.pi11 α xVar YVar ρ σ
    InfProof r (towerOmega 36) K
      (.ex0 (fun c => .and (.guardN true c) (onFailBranchForm S_tree n (path ++ [c]))) :: Γ) := by
  intro S_tree
  let baseEnv0 := (lookupNum ρ).update xVar n
  let φ0 := toArithNNF true α
  let Goal := InfForm.ex0 (fun c => .and (.guardN true c) (onFailBranchForm S_tree n (path ++ [c])))
  cases hst : stateAt φ0 YVar baseEnv0 path with
  | none =>
    refine inf_mono_tower rules (d1 := 6) (by omega) ?_
    exact fb_stateAt_none_elim rules (by omega) hst (List.mem_cons_of_mem _ hFB)
  | some st =>
    -- Helper for binary `.and (W (path ++ [0])) (W (path ++ [1]))` unfolding!
    have hBinary :
        unfoldSetCode S_tree (.node n path) =
          .and (.atomP true S_tree (.node n (path ++ [0])))
               (.atomP true S_tree (.node n (path ++ [1]))) →
        InfProof r (towerOmega 36) K (Goal :: Γ) := fun hu => by
      refine inf_mono_tower rules (d1 := 22) (by omega) ?_
      refine inf_cut_tower rules (r' := 0) (by omega) (by omega) (by omega)
        (.atomP 0 true S_tree (.node n (path ++ [0]))) ?_ ?_
      · -- `W (path ++ [0])` in context -> `c := 0`!
        refine inf_mono_tower rules (d1 := 13) (by omega) ?_
        have h0 := fb_step_zero rules (r := r) (K := K) (by omega)
          (Γ := InfForm.atomP true S_tree (.node n (path ++ [0])) :: Γ)
          (List.mem_cons_of_mem _ hFB) List.mem_cons_self
        exact weaken_ctx rules h0 (subCtx_comm_head _ _ _)
      · -- `¬W (path ++ [0])` in context -> unfold `W path`, get `W (path ++ [1])`, `c := 1`!
        refine fb_put_W rules (by omega) (d := 18) (by omega) (m := path.length) (Nat.le_refl _)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hFB)) ?_
        rw [List.take_length]
        refine inf_stepP_tower rules (by omega) (by omega) List.mem_cons_self ?_
        rw [hu]
        refine inf_and_tower rules (d := 16) (by omega) (by omega) List.mem_cons_self ?_ ?_
        · exact .axAtom (hasOmega_towerOmega (by omega)) List.mem_cons_self
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)))
        · refine inf_ex0_tower rules (d := 15) 1 (by omega)
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)))) ?_
          refine inf_and_tower rules (d := 14) (by omega) (by omega) List.mem_cons_self ?_ ?_
          · exact inf_mono_tower rules (d1 := 2) (by omega) (prove_N_const rules (by omega) 1)
          · refine inf_mono_tower rules (d1 := 11) (by omega) ?_
            refine fb_extend rules (d0 := 1) (by omega) (Nat.le_refl 1)
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hFB))))))
              (List.mem_cons_of_mem _ List.mem_cons_self)
              (fun c' hc' => ?_)
            have hc'0 : c' = 0 := by omega
            subst hc'0
            exact .axAtom (hasOmega_towerOmega (Nat.le_refl 1)) List.mem_cons_self
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    -- Helper for `unfoldSetCode = W (path ++ [0])`!
    have hUnit0 :
        unfoldSetCode S_tree (.node n path) = .atomP true S_tree (.node n (path ++ [0])) →
        InfProof r (towerOmega 36) K (Goal :: Γ) := fun hu => by
      refine inf_mono_tower rules (d1 := 17) (by omega) ?_
      refine fb_put_W rules (by omega) (d := 14) (by omega) (m := path.length) (Nat.le_refl _)
        (List.mem_cons_of_mem _ hFB) ?_
      rw [List.take_length]
      refine inf_stepP_tower rules (by omega) (by omega) List.mem_cons_self ?_
      rw [hu]
      have h0 := fb_step_zero rules (r := r) (K := K) (by omega)
        (Γ := InfForm.atomP true S_tree (.node n (path ++ [0])) ::
          InfForm.atomP true S_tree (.node n path) :: Γ)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hFB)) List.mem_cons_self
      exact weaken_ctx rules h0 (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hx1
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hx2 with rfl | hmg
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmg)))
    -- Helper for `unfoldSetCode = .or L (W (path ++ [0]))`!
    have hOr0 : ∀ (L : InfForm),
        unfoldSetCode S_tree (.node n path) =
          .or L (.atomP true S_tree (.node n (path ++ [0]))) →
        InfProof r (towerOmega 36) K (Goal :: Γ) := fun L hu => by
      refine inf_mono_tower rules (d1 := 18) (by omega) ?_
      refine fb_put_W rules (by omega) (d := 15) (by omega) (m := path.length) (Nat.le_refl _)
        (List.mem_cons_of_mem _ hFB) ?_
      rw [List.take_length]
      refine inf_stepP_tower rules (by omega) (by omega) List.mem_cons_self ?_
      rw [hu]
      refine inf_or_tower rules (d := 13) (by omega) List.mem_cons_self ?_
      have h0 := fb_step_zero rules (r := r) (K := K) (by omega)
        (Γ := InfForm.atomP true S_tree (.node n (path ++ [0])) :: Γ)
        (List.mem_cons_of_mem _ hFB) List.mem_cons_self
      exact weaken_ctx rules h0 (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hx1
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        · rcases List.mem_cons.mp hx1 with rfl | hmg
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmg)))))
    -- Dispatch across the phases of `unfoldTreeNode`!
    by_cases hd4_0 : path.length % 4 == 0
    · exact hBinary (by simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0])
    · by_cases hd4_2 : path.length % 4 == 2
      · let kw := nUnpair (nUnpair (path.length / 4)).1
        cases hex_kw : st.exPool[kw.1]? with
        | none =>
          exact hUnit0 (by simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, kw, hex_kw])
        | some _ =>
          have hkw_le : kw.2 ≤ path.length := by
            have h1 := (nUnpair_le (nUnpair (path.length / 4)).1).2
            have h2 := (nUnpair_le (path.length / 4)).1
            have h3 : path.length / 4 ≤ path.length := Nat.div_le_self _ 4
            exact Nat.le_trans h1 (Nat.le_trans h2 h3)
          refine inf_mono_tower rules (d1 := 18) (by omega) ?_
          refine fb_put_W rules (by omega) (d := 15) (by omega) (m := path.length) (Nat.le_refl _)
            (List.mem_cons_of_mem _ hFB) ?_
          rw [List.take_length]
          refine inf_stepP_tower rules (by omega) (by omega) List.mem_cons_self ?_
          have hu : unfoldSetCode S_tree (.node n path) =
              .and (.guardN true kw.2) (.atomP true S_tree (.node n (path ++ [0]))) := by
            simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, kw, hex_kw]
          rw [hu]
          refine inf_and_tower rules (d := 13) (by omega) (by omega) List.mem_cons_self ?_ ?_
          · refine inf_mono_tower rules (d1 := 3) (by omega) ?_
            have hn := prove_N_le rules (r := r) (K := K) (by omega) hkw_le
              (Γ := Γ) hGd
            exact weaken_ctx rules hn (fun X hX => by
              rcases List.mem_cons.mp hX with rfl | hmg
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmg))))
          · have h0 := fb_step_zero rules (r := r) (K := K) (by omega)
              (Γ := InfForm.atomP true S_tree (.node n (path ++ [0])) :: Γ)
              (List.mem_cons_of_mem _ hFB) List.mem_cons_self
            exact weaken_ctx rules h0 (fun X hX => by
              rcases List.mem_cons.mp hX with rfl | hx1
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self))
              · rcases List.mem_cons.mp hx1 with rfl | hmg
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmg))))
      · cases hq_st : st.queue with
        | nil =>
          exact hUnit0 (by simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, hq_st])
        | cons hd rest =>
          rcases hd with ⟨φ, loc⟩
          cases φ with
          | eq _ _ _ =>
            exact hOr0 _ (by simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, hq_st]; rfl)
          | lt _ _ _ =>
            exact hOr0 _ (by simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, hq_st]; rfl)
          | mem pos t Z =>
            by_cases hZY : Z == YVar
            · cases hbit : st.bits[t.eval (applyLoc baseEnv0 loc)]? with
              | some _ =>
                exact hOr0 _ (by simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, hq_st, hZY, hbit]; rfl)
              | none =>
                exact hUnit0 (by simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, hq_st, hZY, hbit])
            · exact hOr0 _ (by simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, hq_st, hZY]; rfl)
          | or _ _ =>
            exact hUnit0 (by simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, hq_st])
          | and _ _ =>
            exact hBinary (by simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, hq_st])
          | ex0 _ _ =>
            exact hUnit0 (by simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, hq_st])
          | all0 z A =>
            -- Least-counterexample search up to `c` via `nat_iter_tower`!
            refine fb_put_W rules (by omega) (d := 33) (by omega) (m := path.length) (Nat.le_refl _)
              (List.mem_cons_of_mem _ hFB) ?_
            rw [List.take_length]
            refine inf_stepP_tower rules (by omega) (by omega) List.mem_cons_self ?_
            have hu : unfoldSetCode S_tree (.node n path) =
                .all0 (fun c => .or (.guardN false c) (.atomP true S_tree (.node n (path ++ [c])))) := by
              simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, hq_st]
            rw [hu]
            refine inf_all0_tower rules (d := 31) (by omega) List.mem_cons_self (fun c => ?_)
            refine inf_or_tower rules (d := 30) (by omega) List.mem_cons_self ?_
            let Δ_c := InfForm.guardN false c ::
              InfForm.atomP true S_tree (.node n (path ++ [c])) ::
              InfForm.or (.guardN false c) (.atomP true S_tree (.node n (path ++ [c]))) ::
              InfForm.all0 (fun c0 => .or (.guardN false c0) (.atomP true S_tree (.node n (path ++ [c0])))) ::
              InfForm.atomP true S_tree (.node n path) :: Goal :: Γ
            change InfProof r (towerOmega 30) K Δ_c
            let AllUpTo (j : Nat) : InfForm :=
              .all0 (fun c' => .or (.lit (!decide (c' < min j c)))
                (.atomP true S_tree (.node n (path ++ [c']))))
            have hRank_All : ∀ j, RankLe 2 (AllUpTo j) := fun j =>
              .all0 (fun c' => .or (.lit 0 _) (.atomP 0 _ _ _))
            -- Prove `AllUpTo c :: Δ_c` via `nat_iter_tower` (`d_step = 20`)!
            have hIter : InfProof r (towerOmega 22) K (AllUpTo c :: Δ_c) := by
              refine nat_iter_tower rules (d_step := 20) (P := AllUpTo) (by omega) (by omega)
                ?_ ?_ List.mem_cons_self
              · -- `AllUpTo 0`: `min 0 c = 0`, `!decide (c' < 0) = true`!
                refine inf_all0_tower rules (d := 19) (by omega) List.mem_cons_self (fun c' => ?_)
                refine inf_or_tower rules (d := 18) (by omega) List.mem_cons_self ?_
                have hdec : (!decide (c' < min 0 c)) = true := by simp
                rw [hdec]; exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
              · intro j H hH hd
                by_cases hjc : j < c
                · have hm1 : min j c = j := Nat.min_eq_left (Nat.le_of_lt hjc)
                  have hm2 : min (j + 1) c = j + 1 := Nat.min_eq_left hjc
                  have hd_wk : InfProof r H K (AllUpTo j :: AllUpTo (j + 1) :: Δ_c) :=
                    weaken_ctx rules hd (fun X hX => by
                      rcases List.mem_cons.mp hX with rfl | hmg
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmg))
                  refine prefix_cut_tower rules hH (by omega) (d := 19) (by omega)
                    (r' := 2) (by omega) (hRank_All j) hd_wk ?_
                  -- Cut on `W (path ++ [j])`!
                  refine inf_cut_tower rules (r' := 0) (d := 18) (by omega) (by omega) (by omega)
                    (.atomP 0 true S_tree (.node n (path ++ [j]))) ?_ ?_
                  · -- `W (path ++ [j])` in context -> `Goal` holds at witness `j` (`j ≤ c`)!
                    have hGoal_mem : Goal ∈
                        InfForm.atomP true S_tree (.node n (path ++ [j])) ::
                        (AllUpTo j).neg :: AllUpTo (j + 1) :: Δ_c :=
                      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
                    refine inf_ex0_tower rules (d := 17) j (by omega) hGoal_mem ?_
                    refine inf_and_tower rules (d := 16) (by omega) (by omega) List.mem_cons_self ?_ ?_
                    · refine inf_mono_tower rules (d1 := 3) (by omega) ?_
                      have hn := prove_N_le rules (r := r) (K := K) (by omega)
                        (Nat.le_of_lt hjc) (Γ := InfForm.guardN false c :: []) List.mem_cons_self
                      exact weaken_ctx rules hn (fun X hX => by
                        rcases List.mem_cons.mp hX with rfl | hx1
                        · exact List.mem_cons_self
                        · rcases List.mem_cons.mp hx1 with rfl | hx2
                          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                                (List.mem_cons_of_mem _ List.mem_cons_self))))
                          · nomatch hx2)
                    · refine inf_mono_tower rules (d1 := 13) (by omega) ?_
                      refine fb_extend rules (d0 := 3) (by omega) (by omega)
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                              (List.mem_cons_of_mem _ hFB))))))))))
                        (List.mem_cons_of_mem _ List.mem_cons_self)
                        (fun c' hc' => ?_)
                      -- Extract `W (path ++ [c'])` from `(AllUpTo j).neg` at `c' < j`!
                      have hNeg_eq : (AllUpTo j).neg =
                          .ex0 (fun k => .and (.lit (decide (k < j)))
                            (.atomP false S_tree (.node n (path ++ [k])))) := by
                        simp [AllUpTo, hm1, InfForm.neg]
                      have hNeg_mem :
                          InfForm.ex0 (fun k => .and (.lit (decide (k < j)))
                            (.atomP false S_tree (.node n (path ++ [k])))) ∈
                          InfForm.atomP true S_tree (.node n (path ++ [c'])) ::
                          InfForm.and (.guardN true j) (onFailBranchForm S_tree n (path ++ [j])) ::
                          InfForm.atomP true S_tree (.node n (path ++ [j])) ::
                          (AllUpTo j).neg :: AllUpTo (j + 1) :: Δ_c := by
                        rw [← hNeg_eq]
                        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ List.mem_cons_self))
                      refine inf_ex0_tower rules (d := 2) c' (by omega) hNeg_mem ?_
                      refine inf_and_tower rules (d := 1) (by omega) (by omega) List.mem_cons_self ?_ ?_
                      · rw [decide_eq_true hc']
                        exact .axLit (hasOmega_towerOmega (Nat.le_refl 1)) List.mem_cons_self
                      · exact .axAtom (hasOmega_towerOmega (Nat.le_refl 1))
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                          List.mem_cons_self
                  · -- `¬W (path ++ [j])` in context -> prove `AllUpTo (j + 1)`!
                    refine inf_mono_tower rules (d1 := 6) (by omega) ?_
                    refine inf_all0_tower rules (d := 5) (by omega)
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (fun c' => ?_)
                    refine inf_or_tower rules (d := 4) (by omega) List.mem_cons_self ?_
                    by_cases hc'_lt_j : c' < j
                    · have hNeg_eq : (AllUpTo j).neg =
                          .ex0 (fun k => .and (.lit (decide (k < j)))
                            (.atomP false S_tree (.node n (path ++ [k])))) := by
                        simp [AllUpTo, hm1, InfForm.neg]
                      have hNeg_mem :
                          InfForm.ex0 (fun k => .and (.lit (decide (k < j)))
                            (.atomP false S_tree (.node n (path ++ [k])))) ∈
                          InfForm.lit (!decide (c' < min (j + 1) c)) ::
                          InfForm.atomP true S_tree (.node n (path ++ [c'])) ::
                          InfForm.or (.lit (!decide (c' < min (j + 1) c)))
                            (.atomP true S_tree (.node n (path ++ [c']))) ::
                          (InfForm.atomP true S_tree (.node n (path ++ [j]))).neg ::
                          (AllUpTo j).neg :: AllUpTo (j + 1) :: Δ_c := by
                        rw [← hNeg_eq]
                        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ List.mem_cons_self)))
                      refine inf_mono_tower rules (d1 := 3) (by omega) ?_
                      refine inf_ex0_tower rules (d := 2) c' (by omega) hNeg_mem ?_
                      refine inf_and_tower rules (d := 1) (by omega) (by omega) List.mem_cons_self ?_ ?_
                      · rw [decide_eq_true hc'_lt_j]
                        exact .axLit (hasOmega_towerOmega (Nat.le_refl 1)) List.mem_cons_self
                      · exact .axAtom (hasOmega_towerOmega (Nat.le_refl 1))
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_cons_of_mem _ List.mem_cons_self)))
                          List.mem_cons_self
                    · by_cases hc'_eq_j : c' = j
                      · subst hc'_eq_j
                        exact .axAtom (hasOmega_towerOmega (by omega))
                          (List.mem_cons_of_mem _ List.mem_cons_self)
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_cons_of_mem _ List.mem_cons_self)))
                      · have hdec : (!decide (c' < min (j + 1) c)) = true := by
                          rw [hm2]; simp [show ¬(c' < j + 1) by omega]
                        rw [hdec]
                        exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
                · have hm_eq : AllUpTo (j + 1) = AllUpTo j := by
                    simp only [AllUpTo, Nat.min_eq_right (show c ≤ j + 1 by omega),
                      Nat.min_eq_right (show c ≤ j by omega)]
                  rw [hm_eq]
                  exact .sub (.lt (rules.ltK_append_nonempty H (by simp [towerOmega]))) hd
            -- Now cut `AllUpTo c` (`hIter`) against `(AllUpTo c).neg :: Δ_c`, instantiating `Goal` at `c`!
            refine inf_mono_tower rules (d1 := 23) (by omega) ?_
            refine inf_cut_tower rules (r' := 2) (d := 22) (by omega) (by omega) (by omega)
              (hRank_All c) hIter ?_
            refine inf_mono_tower rules (d1 := 16) (by omega) ?_
            have hGoal_mem : Goal ∈ (AllUpTo c).neg :: Δ_c :=
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)))))
            refine inf_ex0_tower rules (d := 15) c (by omega) hGoal_mem ?_
            refine inf_and_tower rules (d := 14) (by omega) (by omega) List.mem_cons_self ?_ ?_
            · exact .axN (hasOmega_towerOmega (by omega)) List.mem_cons_self
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)))
            · refine fb_extend rules (d0 := 4) (by omega) (by omega)
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hFB))))))))
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)))
                (fun c' hc' => ?_)
              have hNeg_eq : (AllUpTo c).neg =
                  .ex0 (fun k => .and (.lit (decide (k < c)))
                    (.atomP false S_tree (.node n (path ++ [k])))) := by
                simp [AllUpTo, InfForm.neg]
              have hNeg_mem :
                  InfForm.ex0 (fun k => .and (.lit (decide (k < c)))
                    (.atomP false S_tree (.node n (path ++ [k])))) ∈
                  InfForm.atomP true S_tree (.node n (path ++ [c'])) ::
                  InfForm.and (.guardN true c) (onFailBranchForm S_tree n (path ++ [c])) ::
                  (AllUpTo c).neg :: Δ_c := by
                rw [← hNeg_eq]
                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              refine inf_mono_tower rules (d1 := 3) (by omega) ?_
              refine inf_ex0_tower rules (d := 2) c' (by omega) hNeg_mem ?_
              refine inf_and_tower rules (d := 1) (by omega) (by omega) List.mem_cons_self ?_ ?_
              · rw [decide_eq_true hc']
                exact .axLit (hasOmega_towerOmega (Nat.le_refl 1)) List.mem_cons_self
              · exact .axAtom (hasOmega_towerOmega (Nat.le_refl 1))
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  List.mem_cons_self

/-- Formula asserting existence of a canonical failing-branch path of exact length `d`. -/
def exFailBranchAt (S_tree : SetCode) (n d : Nat) : InfForm :=
  .ex0 (fun code =>
    .and (.lit (decide ((decodeList code).length = d)))
      (onFailBranchForm S_tree n (decodeList code)))

theorem RankLe_exFailBranchAt (S_tree : SetCode) (n d : Nat) :
    RankLe 7 (exFailBranchAt S_tree n d) :=
  .ex0 (fun code => .and (.lit 5 _) (RankLe_onFailBranchForm S_tree n (decodeList code)))

/-- Iterated existence (`onFailBranch_exists`): from `W([]) ∈ Γ` and `.guardN false d ∈ Γ`,
    derives `exFailBranchAt S_tree n d` at constant height `towerOmega 46`! -/
theorem onFailBranch_exists [HydraRule] (rules : OrdRules) {r K : Nat}
    {α : L2.Form} {xVar YVar : Nat} {ρ : List (Nat × Nat)} {σ : List (Nat × SetCode)}
    {n d : Nat} {Γ : List InfForm}
    (hr : 8 ≤ r) (hK : 4 ≤ K)
    (hW_nil : InfForm.atomP true (.pi11 α xVar YVar ρ σ) (.node n []) ∈ Γ)
    (hGd : InfForm.guardN false d ∈ Γ) :
    InfProof r (towerOmega 46) K (exFailBranchAt (.pi11 α xVar YVar ρ σ) n d :: Γ) := by
  let S_tree := SetCode.pi11 α xVar YVar ρ σ
  let P (j : Nat) : InfForm := exFailBranchAt S_tree n (min j d)
  have hEq : P d = exFailBranchAt S_tree n d := by simp [P]
  rw [← hEq]
  refine nat_iter_tower rules (d_step := 44) (P := P) (by omega) (by omega) ?_ ?_ hGd
  · -- Base `j = 0`: `code := encodeList []`!
    refine inf_mono_tower rules (d1 := 8) (by omega) ?_
    refine inf_ex0_tower rules (d := 7) (encodeList []) (by omega) List.mem_cons_self ?_
    rw [decodeList_encodeList]
    refine inf_and_tower rules (d := 6) (by omega) (by omega) List.mem_cons_self ?_ ?_
    · have hdec : decide (([] : List Nat).length = min 0 d) = true := by simp
      rw [hdec]; exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
    · unfold onFailBranchForm
      refine inf_and_tower rules (d := 5) (by omega) (by omega) List.mem_cons_self ?_ ?_
      · refine inf_all0_tower rules (d := 4) (by omega) List.mem_cons_self (fun m => ?_)
        refine inf_or_tower rules (d := 3) (by omega) List.mem_cons_self ?_
        cases m with
        | zero =>
          simp only [List.take]
          exact .axAtom (hasOmega_towerOmega (by omega))
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ hW_nil)))))))
            (List.mem_cons_of_mem _ List.mem_cons_self)
        | succ m' =>
          have hdec : (!decide (m' + 1 ≤ ([] : List Nat).length)) = true := by simp
          rw [hdec]; exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
      · refine inf_all0_tower rules (d := 4) (by omega) List.mem_cons_self (fun idx => ?_)
        refine inf_or_tower rules (d := 3) (by omega) List.mem_cons_self ?_
        have hdec : (!decide (idx < ([] : List Nat).length)) = true := by simp
        rw [hdec]; exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
  · -- Step `j ↦ j + 1`:
    intro j H hH hd
    by_cases hjd : j < d
    · have hm1 : min j d = j := Nat.min_eq_left (Nat.le_of_lt hjd)
      have hm2 : min (j + 1) d = j + 1 := Nat.min_eq_left hjd
      have hd_wk : InfProof r H K (P j :: P (j + 1) :: Γ) :=
        weaken_ctx rules hd (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hmg
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmg))
      refine prefix_cut_tower rules hH (by omega) (d := 43) (by omega)
        (r' := 7) (by omega) (RankLe_exFailBranchAt S_tree n (min j d)) hd_wk ?_
      -- Cut in `.guardN true j` (`j ≤ d` and `.guardN false d ∈ Γ`)!
      have hd_Nj : InfProof r (towerOmega 42) K
          (.guardN true j :: (P j).neg :: P (j + 1) :: Γ) := by
        refine inf_mono_tower rules (d1 := 3) (by omega) ?_
        have hn := prove_N_le rules (r := r) (K := K) (by omega) (Nat.le_of_lt hjd) (Γ := Γ) hGd
        exact weaken_ctx rules hn (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hmg
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmg)))
      refine inf_cutN_tower rules (by omega) (d := 42) (by omega) hd_Nj ?_
      -- Unpack `(P j).neg = .all0 (fun code => .or (.lit (!decide (len = j))) (FB path).neg)`!
      have hPj_neg : (P j).neg =
          .all0 (fun code => .or (.lit (!decide ((decodeList code).length = j)))
            (onFailBranchForm S_tree n (decodeList code)).neg) := by
        simp [P, exFailBranchAt, hm1, InfForm.neg]
      have hPj_mem :
          InfForm.all0 (fun code => .or (.lit (!decide ((decodeList code).length = j)))
            (onFailBranchForm S_tree n (decodeList code)).neg) ∈
          InfForm.guardN false j :: (P j).neg :: P (j + 1) :: Γ := by
        rw [← hPj_neg]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      refine inf_all0_tower rules (d := 41) (by omega) hPj_mem (fun code => ?_)
      refine inf_or_tower rules (d := 40) (by omega) List.mem_cons_self ?_
      let path := decodeList code
      by_cases hlen : path.length = j
      · -- Apply `onFailBranch_step` to `path` (`path.length = j`)!
        have hGd_path : InfForm.guardN false path.length ∈
            InfForm.lit (!decide (path.length = j)) ::
            (onFailBranchForm S_tree n path).neg ::
            InfForm.or (.lit (!decide (path.length = j))) (onFailBranchForm S_tree n path).neg ::
            InfForm.guardN false j :: (P j).neg :: P (j + 1) :: Γ := by
          rw [hlen]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))
        have hStep_path := onFailBranch_step rules (r := r) (K := K) (α := α) (xVar := xVar)
          (YVar := YVar) (ρ := ρ) (σ := σ) (n := n) (path := path)
          (by omega) hK (List.mem_cons_of_mem _ List.mem_cons_self) hGd_path
        -- Cut on the `.ex0` produced by `onFailBranch_step` (`RankLe 7 < r`)!
        have hStep_rk : RankLe 7
            (.ex0 (fun c => .and (.guardN true c) (onFailBranchForm S_tree n (path ++ [c])))) :=
          .ex0 (fun c => .and (.guardN 5 true c) (RankLe_onFailBranchForm S_tree n (path ++ [c])))
        have hStep_wk := inf_mono_tower rules (d1 := 36) (d2 := 39) (by omega) hStep_path
        refine inf_cut_tower rules (r' := 7) (d := 39) (by omega) (by omega) (by omega)
          hStep_rk hStep_wk ?_
        -- Unpack `.all0 (fun c => .or (.guardN false c) (FB (path ++ [c])).neg)`!
        refine inf_all0_tower rules (d := 38) (by omega) List.mem_cons_self (fun c => ?_)
        refine inf_or_tower rules (d := 37) (by omega) List.mem_cons_self ?_
        -- Instantiate `P (j + 1)` at `encodeList (path ++ [c])`!
        have hPnext_eq : P (j + 1) = exFailBranchAt S_tree n (j + 1) := by simp [P, hm2]
        have hPnext_mem :
            exFailBranchAt S_tree n (j + 1) ∈
            (InfForm.guardN true c).neg ::
            (onFailBranchForm S_tree n (path ++ [c])).neg ::
            InfForm.or (InfForm.guardN true c).neg (onFailBranchForm S_tree n (path ++ [c])).neg ::
            (InfForm.ex0 (fun c0 => .and (.guardN true c0) (onFailBranchForm S_tree n (path ++ [c0])))).neg ::
            InfForm.lit (!decide (path.length = j)) ::
            (onFailBranchForm S_tree n path).neg ::
            InfForm.or (.lit (!decide (path.length = j))) (onFailBranchForm S_tree n path).neg ::
            InfForm.guardN false j :: (P j).neg :: P (j + 1) :: Γ := by
          rw [← hPnext_eq]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self))))))))
        refine inf_ex0_tower rules (d := 36) (encodeList (path ++ [c])) (by omega) hPnext_mem ?_
        rw [decodeList_encodeList]
        refine inf_and_tower rules (d := 35) (by omega) (by omega) List.mem_cons_self ?_ ?_
        · have hdec : decide ((path ++ [c]).length = j + 1) = true :=
            decide_eq_true (by simp [hlen])
          rw [hdec]; exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
        · exact inf_mono_tower rules (d1 := 2 * 5 + 1) (by omega)
            (tautology rules (RankLe_onFailBranchForm S_tree n (path ++ [c])) (by omega)
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self)))
              List.mem_cons_self)
      · have hdec : (!decide (path.length = j)) = true := by simp [hlen]
        rw [hdec]; exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
    · have hm_eq : P (j + 1) = P j := by
        simp only [P, Nat.min_eq_right (show d ≤ j + 1 by omega),
          Nat.min_eq_right (show d ≤ j by omega)]
      rw [hm_eq]
      exact .sub (.lt (rules.ltK_append_nonempty H (by simp [towerOmega]))) hd

/-- Membership `k ∈ S_fb` holds when `4 * k + 1 ≤ path.length` and `path.getD (4 * k) 0 = 1`! -/
theorem failBranch_mem_pos [HydraRule] (rules : OrdRules) {r K : Nat}
    {α : L2.Form} {xVar YVar : Nat} {ρ : List (Nat × Nat)} {σ : List (Nat × SetCode)}
    {n k : Nat} {path : List Nat} {Γ : List InfForm}
    (hK : 2 ≤ K)
    (hlen : 4 * k + 1 ≤ path.length)
    (hc1 : path.getD (4 * k) 0 = 1)
    (hFB : (onFailBranchForm (.pi11 α xVar YVar ρ σ) n path).neg ∈ Γ) :
    InfProof r (towerOmega 15) K
      (.atomP true (.failBranch α xVar YVar ρ σ n) (.num k) :: Γ) := by
  let S_tree := SetCode.pi11 α xVar YVar ρ σ
  let S_fb := SetCode.failBranch α xVar YVar ρ σ n
  refine inf_stepP_tower rules hK (by omega) List.mem_cons_self ?_
  let p_k := path.take (4 * k + 1)
  have hp_len : (p_k.length == 4 * k + 1) = true :=
    beq_iff_eq.mpr (List.length_take_of_le hlen)
  have hp_get : (p_k[4 * k]? == some 1) = true := by
    have hsnoc : p_k = path.take (4 * k) ++ [1] := by
      change path.take (4 * k + 1) = _
      rw [take_succ_eq_snoc_getD path (4 * k) (by omega), hc1]
    have hlt_len : (path.take (4 * k)).length = 4 * k :=
      List.length_take_of_le (by omega)
    rw [hsnoc, List.getElem?_append_right (by omega), hlt_len]
    simp
  have hu : unfoldSetCode S_fb (.num k) =
      .ex0 (fun code =>
        let p := decodeList code
        if (p.length == 4 * k + 1) && (p[4 * k]? == some 1) then
          onFailBranchForm S_tree n p
        else .lit false) := rfl
  rw [hu]
  refine inf_ex0_tower rules (d := 13) (encodeList p_k) (by omega) List.mem_cons_self ?_
  simp only [decodeList_encodeList, hp_len, hp_get, Bool.and_self, ↓reduceIte]
  refine inf_mono_tower rules (d1 := 11) (by omega) ?_
  exact fb_prefix rules hK hlen
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hFB))

/-- Non-membership `k ∉ S_fb` holds when `4 * k + 1 ≤ path.length` and `path.getD (4 * k) 0 = 0`! -/
theorem failBranch_mem_neg [HydraRule] (rules : OrdRules) {r K : Nat}
    {α : L2.Form} {xVar YVar : Nat} {ρ : List (Nat × Nat)} {σ : List (Nat × SetCode)}
    {n k : Nat} {path : List Nat} {Γ : List InfForm}
    (hr : 13 ≤ r) (hK : 4 ≤ K)
    (hlen : 4 * k + 1 ≤ path.length)
    (hc0 : path.getD (4 * k) 0 = 0)
    (hStgFb : InfForm.guardN false (stg (.failBranch α xVar YVar ρ σ n)) ∈ Γ)
    (hFB : (onFailBranchForm (.pi11 α xVar YVar ρ σ) n path).neg ∈ Γ) :
    InfProof r (towerOmega 20) K
      (.atomP false (.failBranch α xVar YVar ρ σ n) (.num k) :: Γ) := by
  let S_tree := SetCode.pi11 α xVar YVar ρ σ
  let S_fb := SetCode.failBranch α xVar YVar ρ σ n
  let G : Elem → InfForm := unfoldSetCode S_fb
  have hG_rank : ∀ e', RankLe 6 (G e') := RankLe_unfoldSetCode S_fb
  have hr_cut : uRank S_fb + 6 < r := by change 6 + 6 < r; omega
  have h_om := omega_elim_single rules (S := S_fb) (e := .num k) (G := G)
    (r := r) (rG := 6) (d_step := 13) (K := K) (Γ := Γ)
    (by omega) hr_cut hG_rank ?_ hStgFb
  · -- Cut on `G (.num k) = unfoldSetCode S_fb (.num k)` (`RankLe 6 < r`)!
    have h_om_wk : InfProof r (towerOmega 19) K
        (G (.num k) :: .atomP false S_fb (.num k) :: Γ) :=
      inf_mono_tower rules (d1 := 15) (by omega)
        (weaken_ctx rules h_om (subCtx_comm_head _ _ _))
    refine inf_cut_tower rules (r' := 6) (d := 19) (by omega) (by omega) (by omega)
      (hG_rank (.num k)) h_om_wk ?_
    have hNeg : (G (.num k)).neg =
        .all0 (fun code =>
          let p' := decodeList code
          if (p'.length == 4 * k + 1) && (p'[4 * k]? == some 1) then
            (onFailBranchForm S_tree n p').neg
          else .lit true) := by
      change (unfoldSetCode (.failBranch α xVar YVar ρ σ n) (.num k)).neg = _
      unfold unfoldSetCode InfForm.neg
      congr 1; funext code; dsimp only; split <;> rfl
    rw [hNeg]
    refine inf_all0_tower rules (d := 18) (by omega) List.mem_cons_self (fun code => ?_)
    dsimp only
    by_cases hcond : (((decodeList code).length == 4 * k + 1) && ((decodeList code)[4 * k]? == some 1)) = true
    · simp only [hcond, ↓reduceIte]
      let p' := decodeList code
      obtain ⟨hp'_len_b, hp'_get_b⟩ := Bool.and_eq_true_iff.mp hcond
      have hp'_len : p'.length = 4 * k + 1 := beq_iff_eq.mp hp'_len_b
      have hp'_get : p'[4 * k]? = some 1 := beq_iff_eq.mp hp'_get_b
      have hp'_gd : p'.getD (4 * k) 0 = 1 := by
        unfold List.getD; rw [hp'_get]; rfl
      have hincompat : p'.take (min p'.length path.length) ≠
          path.take (min p'.length path.length) := by
        intro heq
        have hmin : min p'.length path.length = 4 * k + 1 := by omega
        rw [hmin] at heq
        have h1 : (p'.take (4 * k + 1)).getD (4 * k) 0 = 1 := by
          rw [getD_take_of_lt p' (by omega), hp'_gd]
        have h2 : (path.take (4 * k + 1)).getD (4 * k) 0 = 0 := by
          rw [getD_take_of_lt path (by omega), hc0]
        rw [heq, h2] at h1
        nomatch h1
      refine inf_mono_tower rules (d1 := 10) (by omega) ?_
      exact fb_incompat rules (by omega) hincompat List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hFB)))
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
  · -- Prove `hStep` of `omega_elim_single`: `S_fb` is non-recursive (`¬MentionsSet S_fb (unfoldSetCode S_fb e')`)!
    intro e' K' hK'
    have htree_ne : S_tree ≠ S_fb := by
      intro heq
      have h1 : stg S_tree = stg S_fb := congrArg stg heq
      simp [S_tree, S_fb, stg] at h1
    have hnot : ¬ MentionsSet S_fb (unfoldSetCode S_fb e') := by
      cases e' with
      | node _ _ =>
        change ¬ MentionsSet S_fb (unfoldSetCode (.failBranch α xVar YVar ρ σ n) (.node _ _))
        unfold unfoldSetCode MentionsSet; intro h; nomatch h
      | num m =>
        change ¬ MentionsSet S_fb (unfoldSetCode (.failBranch α xVar YVar ρ σ n) (.num m))
        unfold unfoldSetCode
        rintro ⟨code, hcode⟩
        dsimp only at hcode
        split at hcode
        · rcases hcode with ⟨_, h | h⟩ | ⟨_, h | ⟨_, h | h⟩⟩
          · nomatch h
          · exact htree_ne h
          · nomatch h
          · nomatch h
          · exact htree_ne h
        · nomatch hcode
    rw [substPosP_id_of_not_mentions hnot]
    exact tautology rules (hG_rank e') (by omega)
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)

end BuchholzOrdinals.ProofTheory

