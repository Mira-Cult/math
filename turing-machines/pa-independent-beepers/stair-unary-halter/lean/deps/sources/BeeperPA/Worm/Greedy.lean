import BeeperPA.Worm.NormalForm

/-!
# Lexicographic Order on Normal-Form Worms, Closure Properties, and the Greedy Property

Formalizes §§6.3–6.5 of Kapila (`hexagon:2611.00281v1`):
- Block-level characterization `isNF_iff_BlockChainNF` and surgery lemma `BlockChainNF_replace_tail`
- Lexicographic order `wormLtLex`, `wormLeLex`
- Lemma 6.6 (`o_lt_snoc_succ_of_isNF`) and Lemma 6.7 (`wormLtLex_iff_o_lt`, `wormLeLex_iff_o_le`)
- Lemma 6.8 (`isNF_prefix`, `isNF_snoc_pred`, `isNF_snoc_le`, `isNF_wormPred`)
- Lemma 6.9 (`isNF_expWorm`, `isNF_cand`, `isNF_wormRun`)
- Lemma 6.10 (`exists_expWorm_gt`, cofinality of `Y[k]`)
- Lemma 6.11 (`le_lex_periodic_of_isNF`)
- **Proposition 6.12 (`cand_size_greedy`)**: `o (cand Y n) = max { β < o Y : wormNorm β ≤ wormSize Y + n }`
- Padded worm helper lemmas (`splitTrailingZeros_append_replicate`, `drop_two_cand_one_zero`,
  `ord_stripped_cand_lt`, `o_stripped_cand_lt`) for `SimulatesPaddedWorm` (`M_51 .. M_30`).
-/

set_option autoImplicit false

namespace BeeperPA.Worm

open BeeperPA.Ordinal
open BeeperPA.Ordinal.E0
open BeeperPA.Worm.OrdinalExtra

/-! ## 1. Block-Chain Characterization of `isNF` and Block-List Surgery -/

theorem lt_or_ge (a b : E0) : a < b ∨ b ≤ a := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact .inl h
  · exact .inr (le_refl a)
  · exact .inr (le_of_lt h)

theorem lt_or_eq_of_le {a b : E0} (h : a ≤ b) : a < b ∨ a = b :=
  le_iff_lt_or_eq.mp h

theorem not_le_of_gt {a b : E0} (h : b < a) : ¬ (a ≤ b) :=
  not_le_iff_lt.mpr h

theorem maxLetter_le_append_left (A B : Worm) : maxLetter A ≤ maxLetter (A ++ B) := by
  induction A with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    simp only [List.cons_append, maxLetter]
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩

theorem maxLetter_le_append_right (A B : Worm) : maxLetter B ≤ maxLetter (A ++ B) := by
  induction A with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    simp only [List.cons_append, maxLetter]
    exact Nat.le_trans ih (Nat.le_max_right _ _)

/-- Symmetric decomposition of `U` at its first `0`: either `U` is zero-free or `U = E ++ [0] ++ U'` with `E` zero-free. -/
theorem first_zero_decomp : (U : Worm) →
    isZeroFree U = true ∨ ∃ E U' : Worm, isZeroFree E = true ∧ U = E ++ [0] ++ U'
  | [] => .inl rfl
  | 0 :: xs => .inr ⟨[], xs, rfl, rfl⟩
  | (k + 1) :: xs => by
    rcases first_zero_decomp xs with hzf | ⟨E, U', hE, rfl⟩
    · exact .inl (by simp [isZeroFree, hzf])
    · exact .inr ⟨(k + 1) :: E, U', by simp [isZeroFree, hE], rfl⟩

/-- Uniform structural condition on a block list `Bs`:
    1. Every nonempty block `B ∈ Bs` satisfies `rec (decrWorm B) = true`.
    2. After any empty block `[]`, all subsequent blocks are `[]`.
    3. After any nonempty block `D`, all subsequent blocks have `theta B ≤ theta D`. -/
def BlockChainNF (rec : Worm → Bool) (Bs : List Worm) : Prop :=
  (∀ B ∈ Bs, B ≠ [] → rec (decrWorm B) = true) ∧
  (∀ L1 L2 : List Worm, Bs = L1 ++ ([] :: L2) → ∀ B ∈ L2, B = []) ∧
  (∀ L1 : List Worm, ∀ D : Worm, ∀ L2 : List Worm,
    Bs = L1 ++ (D :: L2) → D ≠ [] → ∀ B ∈ L2, theta B ≤ theta D)

theorem all_isEmpty_iff_forall_eq_nil : (Bs : List Worm) →
    (Bs.all (·.isEmpty) = true ↔ ∀ B ∈ Bs, B = [])
  | [] => ⟨(fun _ _ h => nomatch h), (fun _ => rfl)⟩
  | B :: rest => by
    simp only [List.all_cons, Bool.and_eq_true, List.isEmpty_iff]
    constructor
    · rintro ⟨rfl, hrest⟩ C hC
      rcases List.mem_cons.mp hC with rfl | hmem
      · rfl
      · exact (all_isEmpty_iff_forall_eq_nil rest).mp hrest C hmem
    · intro h
      exact ⟨h B (.head rest),
        (all_isEmpty_iff_forall_eq_nil rest).mpr (fun C hC => h C (.tail B hC))⟩

theorem mem_suffix_of_append {α : Type} {xs L1 L2 : List α} {x y : α}
    (heq : xs = L1 ++ (x :: L2)) (hy : y ∈ L2) : y ∈ xs := by
  rw [heq]
  exact List.mem_append_right L1 (.tail x hy)

theorem nonIncBlocks_iff_BlockChainNF (rec : Worm → Bool) :
    (Bs : List Worm) → {prev : Worm} → prev ≠ [] →
    (nonIncBlocks rec prev Bs = true ↔ BlockChainNF rec (prev :: Bs))
  | [], prev, hprev => by
    dsimp only [nonIncBlocks]
    constructor
    · intro hdec
      refine ⟨?_, ?_, ?_⟩
      · intro B hB _
        rcases List.mem_singleton.mp hB with rfl
        exact hdec
      · intro L1 L2 heq
        cases L1 with
        | nil => injection heq with hp _; exact absurd hp hprev
        | cons _ l1 => injection heq with _ htl; cases l1 <;> nomatch htl
      · intro L1 D L2 heq _ B hB
        cases L1 with
        | nil => injection heq with _ htl; subst htl; nomatch hB
        | cons _ l1 => injection heq with _ htl; cases l1 <;> nomatch htl
    · intro ⟨h1, _, _⟩
      exact h1 prev (.head []) hprev
  | [] :: rest, prev, hprev => by
    dsimp only [nonIncBlocks]
    simp only [Bool.and_eq_true, all_isEmpty_iff_forall_eq_nil]
    constructor
    · rintro ⟨hdec, hall⟩
      refine ⟨?_, ?_, ?_⟩
      · intro B hB hne
        rcases List.mem_cons.mp hB with rfl | hB2
        · exact hdec
        · rcases List.mem_cons.mp hB2 with rfl | hB3
          · exact absurd rfl hne
          · exact absurd (hall B hB3) hne
      · intro L1 L2 heq B hB
        cases L1 with
        | nil => injection heq with hp _; exact absurd hp hprev
        | cons x l1 =>
          injection heq with _ htl
          cases l1 with
          | nil => injection htl with _ hrest; subst hrest; exact hall B hB
          | cons y l1' =>
            injection htl with _ hrest
            exact hall B (mem_suffix_of_append hrest hB)
      · intro L1 D L2 heq hDne B hB
        cases L1 with
        | nil =>
          injection heq with hD hL2
          subst hD hL2
          rcases List.mem_cons.mp hB with rfl | hB2
          · rw [theta_nil]; exact zero_le _
          · rw [hall B hB2, theta_nil]; exact zero_le _
        | cons x l1 =>
          injection heq with _ htl
          cases l1 with
          | nil => injection htl with hnil _; exact absurd hnil.symm hDne
          | cons y l1' =>
            injection htl with _ hrest
            have hDin : D ∈ rest := by
              rw [hrest]; exact List.mem_append_right l1' (.head L2)
            exact absurd (hall D hDin) hDne
    · intro ⟨h1, h2, _⟩
      exact ⟨h1 prev (.head _) hprev, h2 [prev] rest rfl⟩
  | (b :: bs) :: rest, prev, hprev => by
    dsimp only [nonIncBlocks]
    simp only [Bool.and_eq_true, decide_eq_true_eq,
               nonIncBlocks_iff_BlockChainNF rec rest (cons_ne_nil_worm b bs)]
    constructor
    · rintro ⟨⟨hdec, hθ⟩, ⟨ih1, ih2, ih3⟩⟩
      refine ⟨?_, ?_, ?_⟩
      · intro B hB hne
        rcases List.mem_cons.mp hB with rfl | hB2
        · exact hdec
        · exact ih1 B hB2 hne
      · intro L1 L2 heq B hB
        cases L1 with
        | nil => injection heq with hp _; exact absurd hp hprev
        | cons _ l1 =>
          injection heq with _ htl
          exact ih2 l1 L2 htl B hB
      · intro L1 D L2 heq hDne B hB
        cases L1 with
        | nil =>
          injection heq with hD hL2
          subst hD hL2
          rcases List.mem_cons.mp hB with rfl | hB2
          · exact hθ
          · exact le_trans (ih3 [] (b :: bs) rest rfl (cons_ne_nil_worm b bs) B hB2) hθ
        | cons _ l1 =>
          injection heq with _ htl
          exact ih3 l1 D L2 htl hDne B hB
    · intro ⟨h1, h2, h3⟩
      refine ⟨⟨h1 prev (.head _) hprev,
              h3 [] prev ((b :: bs) :: rest) rfl hprev (b :: bs) (.head rest)⟩, ?_, ?_, ?_⟩
      · intro B hB hne
        exact h1 B (.tail prev hB) hne
      · intro l1 L2 htl B hB
        exact h2 (prev :: l1) L2 (congrArg (prev :: ·) htl) B hB
      · intro l1 D L2 htl hDne B hB
        exact h3 (prev :: l1) D L2 (congrArg (prev :: ·) htl) hDne B hB

theorem isNF_iff_BlockChainNF (W : Worm) :
    isNF W = true ↔ BlockChainNF isNF (blocks W) := by
  by_cases hall : isAllZero W = true
  · have hrep : W = List.replicate W.length 0 := (isAllZero_iff_replicate W).mp hall
    have hhd : headBlock W = [] := by rw [hrep]; cases W.length <;> rfl
    have htl : tailBlocks W = List.replicate W.length [] := by
      conv => lhs; rw [hrep]
      exact tailBlocks_replicate_zero W.length
    have hB0 : ∀ B ∈ blocks W, B = [] := by
      intro B hB
      unfold blocks at hB
      rw [hhd, htl] at hB
      rcases List.mem_cons.mp hB with rfl | hmem
      · rfl
      · exact (all_isEmpty_iff_forall_eq_nil _).mp (all_isEmpty_replicate_nil W.length) B hmem
    constructor
    · intro _
      refine ⟨(fun B hB hne => absurd (hB0 B hB) hne), ?_, ?_⟩
      · intro L1 L2 heq B hB
        exact hB0 B (mem_suffix_of_append heq hB)
      · intro L1 D L2 heq hDne
        have hDin : D ∈ blocks W := by rw [heq]; exact List.mem_append_right L1 (.head L2)
        exact absurd (hB0 D hDin) hDne
    · intro _; exact isNF_of_isAllZero hall
  · rw [isNF_eq, if_neg hall]
    cases hhd : headBlock W with
    | nil =>
      simp only [Bool.false_eq_true, false_iff]
      intro ⟨_, h2, _⟩
      have htl_nil : ∀ B ∈ tailBlocks W, B = [] := by
        apply h2 [] (tailBlocks W)
        unfold blocks; rw [hhd]; rfl
      have hall_emp : (tailBlocks W).all (·.isEmpty) = true :=
        (all_isEmpty_iff_forall_eq_nil (tailBlocks W)).mpr htl_nil
      have htl_rep := all_isEmpty_eq_replicate_nil (tailBlocks W) hall_emp
      have hW_eq := reconstruct_from_blocks W
      rw [hhd, htl_rep, foldl_replicate_nil [] (tailBlocks W).length, List.nil_append] at hW_eq
      have hall' : isAllZero W = true := by
        rw [hW_eq, isAllZero_iff_replicate, List.length_replicate]
      exact hall hall'
    | cons a as =>
      unfold blocks
      rw [hhd]
      exact nonIncBlocks_iff_BlockChainNF isNF (tailBlocks W) (cons_ne_nil_worm a as)

theorem append_split {α : Type} :
    (L1 Bs Extra : List α) → {x : α} → {L2 : List α} →
    Bs ++ Extra = L1 ++ (x :: L2) →
    (∃ M : List α, Bs = L1 ++ (x :: M) ∧ L2 = M ++ Extra) ∨
    (∃ K : List α, L1 = Bs ++ K ∧ Extra = K ++ (x :: L2))
  | [], [], _, _, _, heq => .inr ⟨[], rfl, heq⟩
  | [], _ :: bs, _, _, _, heq => by
    injection heq with hbx htl
    exact .inl ⟨bs, by rw [hbx]; rfl, htl.symm⟩
  | l :: ls, [], _, _, _, heq => .inr ⟨l :: ls, rfl, heq⟩
  | l :: ls, b :: bs, Extra, _, _, heq => by
    injection heq with hbl htl
    subst hbl
    rcases append_split ls bs Extra htl with ⟨M, rfl, rfl⟩ | ⟨K, rfl, hEx⟩
    · exact .inl ⟨M, rfl, rfl⟩
    · exact .inr ⟨K, rfl, hEx⟩

/-- Master block-list surgery lemma: replacing `D_orig :: Rest_orig` behind `Bs` by `Extra`
    preserves `BlockChainNF` whenever `Extra` is itself a valid chain and either all empty
    or bounded in `theta` by `D_orig ≠ []`. -/
theorem BlockChainNF_replace_tail {Bs Rest_orig Extra : List Worm} {D_orig : Worm}
    (horig : BlockChainNF isNF (Bs ++ (D_orig :: Rest_orig)))
    (hExtra : BlockChainNF isNF Extra)
    (hfit : (∀ C ∈ Extra, C = []) ∨ (D_orig ≠ [] ∧ ∀ C ∈ Extra, theta C ≤ theta D_orig)) :
    BlockChainNF isNF (Bs ++ Extra) := by
  obtain ⟨o1, o2, o3⟩ := horig
  obtain ⟨e1, e2, e3⟩ := hExtra
  refine ⟨?_, ?_, ?_⟩
  · intro B hB hBne
    rcases List.mem_append.mp hB with hBs | hEx
    · exact o1 B (List.mem_append_left _ hBs) hBne
    · exact e1 B hEx hBne
  · intro L1 L2 heq B hB
    rcases append_split L1 Bs Extra heq with ⟨M, hBs_eq, rfl⟩ | ⟨K, _, hEx_eq⟩
    · have horig_eq : Bs ++ (D_orig :: Rest_orig) = L1 ++ ([] :: (M ++ (D_orig :: Rest_orig))) := by
        rw [hBs_eq, List.append_assoc]; rfl
      have hall_orig := o2 L1 (M ++ (D_orig :: Rest_orig)) horig_eq
      rcases List.mem_append.mp hB with hBM | hBEx
      · exact hall_orig B (List.mem_append_left _ hBM)
      · have hD0 : D_orig = [] := hall_orig D_orig (List.mem_append_right _ (.head _))
        rcases hfit with hallEx | ⟨hDne, _⟩
        · exact hallEx B hBEx
        · exact absurd hD0 hDne
    · exact e2 K L2 hEx_eq B hB
  · intro L1 Q L2 heq hQne B hB
    rcases append_split L1 Bs Extra heq with ⟨M, hBs_eq, rfl⟩ | ⟨K, _, hEx_eq⟩
    · have horig_eq : Bs ++ (D_orig :: Rest_orig) = L1 ++ (Q :: (M ++ (D_orig :: Rest_orig))) := by
        rw [hBs_eq, List.append_assoc]; rfl
      have hθ_orig := o3 L1 Q (M ++ (D_orig :: Rest_orig)) horig_eq hQne
      rcases List.mem_append.mp hB with hBM | hBEx
      · exact hθ_orig B (List.mem_append_left _ hBM)
      · rcases hfit with hallEx | ⟨_, hEx_le⟩
        · rw [hallEx B hBEx, theta_nil]; exact zero_le _
        · exact le_trans (hEx_le B hBEx) (hθ_orig D_orig (List.mem_append_right _ (.head _)))
    · exact e3 K Q L2 hEx_eq hQne B hB

theorem BlockChainNF_singleton_of_isNF {B : Worm}
    (h : B ≠ [] → isNF (decrWorm B) = true) : BlockChainNF isNF [B] := by
  by_cases hne : B = []
  · subst hne
    refine ⟨(fun _ hC hcne => by rcases List.mem_singleton.mp hC with rfl; exact absurd rfl hcne), ?_, ?_⟩
    · intro L1 L2 heq C hC
      cases L1 with
      | nil => injection heq with _ htl; subst htl; nomatch hC
      | cons _ l1 => injection heq with _ htl; cases l1 <;> nomatch htl
    · intro L1 D L2 heq hDne
      cases L1 with
      | nil => injection heq with hD _; exact absurd hD.symm hDne
      | cons _ l1 => injection heq with _ htl; cases l1 <;> nomatch htl
  · cases B with
    | nil => exact absurd rfl hne
    | cons b bs =>
      rw [← nonIncBlocks_iff_BlockChainNF isNF [] (cons_ne_nil_worm b bs)]
      exact h (cons_ne_nil_worm b bs)

theorem isNF_snoc_zero {W : Worm} (h : isNF W = true) : isNF (W ++ [0]) = true := by
  rw [eq_canonWorm_of_isNF h, ← canonWorm_add_one]
  exact isNF_canonWorm (o W + 1)

theorem isNF_append_replicate_zero {W : Worm} (h : isNF W = true) : (p : Nat) →
    isNF (W ++ List.replicate p 0) = true
  | 0 => by simpa using h
  | p + 1 => by
    rw [replicate_zero_succ_snoc p, ← List.append_assoc]
    exact isNF_snoc_zero (isNF_append_replicate_zero h p)

/-! ## 2. Lexicographic Order `wormLtLex`, `wormLeLex` (§6.3) -/

/-- Strict lexicographic order `U <_{lex} V` on worms (§6.3):
    `U` is a proper prefix of `V`, or `u_k < v_k` at the first index where they differ. -/
def wormLtLex : Worm → Worm → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x < y then true
    else if y < x then false
    else wormLtLex xs ys

def wormLeLex (U V : Worm) : Bool :=
  decide (U = V) || wormLtLex U V

theorem wormLtLex_irrefl : (U : Worm) → wormLtLex U U = false
  | [] => rfl
  | x :: xs => by simp [wormLtLex, wormLtLex_irrefl xs]

theorem wormLtLex_trichotomy : (U V : Worm) →
    wormLtLex U V = true ∨ U = V ∨ wormLtLex V U = true
  | [], [] => .inr (.inl rfl)
  | [], _ :: _ => .inl rfl
  | _ :: _, [] => .inr (.inr rfl)
  | x :: xs, y :: ys => by
    dsimp only [wormLtLex]
    by_cases hxy : x < y
    · rw [if_pos hxy]; exact .inl rfl
    · rw [if_neg hxy]
      by_cases hyx : y < x
      · rw [if_pos hyx]
        refine .inr (.inr ?_)
        change (if y < x then true else if x < y then false else wormLtLex ys xs) = true
        rw [if_pos hyx]
      · have heq : x = y := by omega
        subst heq
        rw [if_neg hyx]
        rcases wormLtLex_trichotomy xs ys with hlt | rfl | hgt
        · exact .inl hlt
        · exact .inr (.inl rfl)
        · refine .inr (.inr ?_)
          change (if x < x then true else if x < x then false else wormLtLex ys xs) = true
          rw [if_neg hyx, if_neg hyx]
          exact hgt

theorem wormLtLex_asymm : {U V : Worm} → wormLtLex U V = true → wormLtLex V U = false
  | [], _ :: _, _ => rfl
  | x :: xs, y :: ys, h => by
    dsimp only [wormLtLex] at h ⊢
    by_cases hxy : x < y
    · have hnot : ¬ (y < x) := by omega
      rw [if_neg hnot, if_pos hxy]
    · rw [if_neg hxy] at h
      by_cases hyx : y < x
      · rw [if_pos hyx] at h; cases h
      · have heq : x = y := by omega
        subst heq
        rw [if_neg hxy] at h
        rw [if_neg hxy, if_neg hxy]
        exact wormLtLex_asymm h

theorem wormLtLex_decomp : {U V : Worm} →
    (wormLtLex U V = true ↔
      (∃ R : Worm, R ≠ [] ∧ V = U ++ R) ∨
      (∃ W U' V' : Worm, ∃ a b : Nat, a < b ∧ U = W ++ [a] ++ U' ∧ V = W ++ [b] ++ V'))
  | [], [] => by
    simp only [wormLtLex, Bool.false_eq_true, List.nil_append, false_iff]
    rintro (⟨R, hne, rfl⟩ | ⟨W, _, _, a, _, _, h1, _⟩)
    · exact hne rfl
    · cases W <;> nomatch h1
  | [], v :: vs => by
    simp only [wormLtLex, List.nil_append, true_iff]
    exact .inl ⟨v :: vs, cons_ne_nil_worm v vs, rfl⟩
  | u :: us, [] => by
    simp only [wormLtLex, Bool.false_eq_true, false_iff]
    rintro (⟨R, _, h⟩ | ⟨W, _, _, _, _, _, _, h2⟩)
    · nomatch h
    · cases W <;> nomatch h2
  | x :: xs, y :: ys => by
    dsimp only [wormLtLex]
    by_cases hxy : x < y
    · rw [if_pos hxy]
      simp only [true_iff]
      exact .inr ⟨[], xs, ys, x, y, hxy, rfl, rfl⟩
    · rw [if_neg hxy]
      by_cases hyx : y < x
      · rw [if_pos hyx]
        simp only [Bool.false_eq_true, false_iff]
        rintro (⟨R, _, h⟩ | ⟨W, U', V', a, b, hab, h1, h2⟩)
        · injection h with heq _; omega
        · cases W with
          | nil =>
            injection h1 with ha _; injection h2 with hb _
            omega
          | cons w ws =>
            injection h1 with hx _; injection h2 with hy _
            omega
      · have heq : x = y := by omega
        subst heq
        rw [if_neg hyx, wormLtLex_decomp]
        constructor
        · rintro (⟨R, hne, rfl⟩ | ⟨W, U', V', a, b, hab, rfl, rfl⟩)
          · exact .inl ⟨R, hne, rfl⟩
          · exact .inr ⟨x :: W, U', V', a, b, hab, rfl, rfl⟩
        · rintro (⟨R, hne, h⟩ | ⟨W, U', V', a, b, hab, h1, h2⟩)
          · injection h with _ htl
            exact .inl ⟨R, hne, htl⟩
          · cases W with
            | nil =>
              injection h1 with ha _; injection h2 with hb _
              omega
            | cons w ws =>
              injection h1 with hw h1'; injection h2 with _ h2'
              exact .inr ⟨ws, U', V', a, b, hab, h1', h2'⟩

theorem wormLtLex_append_left : (P : Worm) → (U V : Worm) →
    wormLtLex (P ++ U) (P ++ V) = wormLtLex U V
  | [], _, _ => rfl
  | p :: ps, U, V => by
    simp [wormLtLex, wormLtLex_append_left ps U V]

theorem wormLeLex_append_left : (P U V : Worm) →
    wormLeLex (P ++ U) (P ++ V) = wormLeLex U V
  | [], _, _ => rfl
  | p :: ps, U, V => by
    unfold wormLeLex
    rw [wormLtLex_append_left]
    by_cases h : U = V
    · subst h; simp
    · have hn : ¬ ((p :: ps) ++ U = (p :: ps) ++ V) := by
        intro hc
        have h1 : p :: ps ++ U = (p :: ps) ++ U := rfl
        -- Cancel prefix by induction:
        clear h1
        revert hc
        induction ps generalizing p with
        | nil => intro hc; simp only [List.singleton_append] at hc; injection hc with _ htl; exact h htl
        | cons p2 ps2 ihp =>
          intro hc; simp only [List.cons_append] at hc; injection hc with _ htl; exact ihp p2 htl
      have h1 : decide ((p :: ps) ++ U = (p :: ps) ++ V) = false := decide_eq_false hn
      rw [h1, decide_eq_false h]

theorem wormLtLex_extend_right {X W : Worm} (h : wormLtLex X W = true) (T : Worm) :
    wormLtLex X (W ++ T) = true := by
  rcases wormLtLex_decomp.mp h with ⟨R, hne, rfl⟩ | ⟨P, U', V', a, b, hab, rfl, rfl⟩
  · apply wormLtLex_decomp.mpr
    refine .inl ⟨R ++ T, ?_, by simp [List.append_assoc]⟩
    cases R with | nil => exact absurd rfl hne | cons _ _ => exact cons_ne_nil_worm _ _
  · apply wormLtLex_decomp.mpr
    exact .inr ⟨P, U', V' ++ T, a, b, hab, rfl, by simp [List.append_assoc]⟩

/-! ## 3. Lemma 6.6 and Lemma 6.7 (Lexicographic = Ordinal Order on NF Worms) -/

theorem ord_eq_ofNat_of_blocks_nil {U : Worm} (hU : ∀ B ∈ blocks U, B = []) :
    ord U = ofNat (blocks U).length := by
  rw [ord_eq]
  exact foldl_ones_eq_ofNat (blocks U) hU (fun B => omegaPow (theta B)) rfl

/-- Base `a = 0` case of Lemma 6.6 (independent of `maxLetter`). -/
theorem o_lt_snoc_one_of_isNF {W U : Worm} (hnf : isNF (W ++ [0] ++ U) = true) :
    o (W ++ [0] ++ U) < o (W ++ [1]) := by
  obtain ⟨_, h2, h3⟩ := (isNF_iff_BlockChainNF (W ++ [0] ++ U)).mp hnf
  rw [blocks_append_zero] at h2 h3
  rcases zero_decomp W with hW_zf | ⟨P, D, hD_zf, rfl⟩
  · cases W with
    | nil =>
      have hU0 : ∀ B ∈ blocks U, B = [] := h2 [] (blocks U) rfl
      rw [o_append_zero, o_nil, zero_add, ord_eq_ofNat_of_blocks_nil hU0]
      simp only [List.nil_append, o_singleton 1]
      exact ofNat_lt_omega _
    | cons w ws =>
      have hblW : blocks (w :: ws) = [w :: ws] := blocks_of_isZeroFree hW_zf
      rw [hblW] at h3
      have hU_le : ∀ B ∈ blocks U, theta B ≤ theta (w :: ws) :=
        h3 [] (w :: ws) (blocks U) rfl (cons_ne_nil_worm w ws)
      have hzf1 : isZeroFree ((w :: ws) ++ [1]) = true := isZeroFree_snoc_succ hW_zf 0
      have hθ1 : theta ((w :: ws) ++ [1]) = theta (w :: ws) + 1 := by
        unfold theta; rw [decrWorm_append]; exact o_snoc_zero (decrWorm (w :: ws))
      rw [o_append_zero,
          (o_and_ord_of_isZeroFree (cons_ne_nil_worm w ws) hW_zf).1,
          (o_and_ord_of_isZeroFree (append_singleton_ne_nil (w :: ws) 1) hzf1).1,
          ord_eq U, ← foldl_add_shift]
      apply foldl_lt_omegaPow (blocks U)
      · rw [hθ1]; exact omegaPow_strictMono (lt_add_of_pos_right _ (omegaPow_pos 0))
      · intro B hB
        rw [hθ1]
        exact lt_of_le_of_lt (hU_le B hB) (lt_add_of_pos_right _ (omegaPow_pos 0))
  · have hblW : blocks (P ++ [0] ++ D) = blocks P ++ [D] := by
      rw [blocks_append_zero, blocks_of_isZeroFree hD_zf]
    rw [hblW, List.append_assoc] at h2 h3
    cases D with
    | nil =>
      have hU0 : ∀ B ∈ blocks U, B = [] := h2 (blocks P) (blocks U) rfl
      have hsep1 : P ++ [0] ++ [] ++ [0] ++ U = (P ++ [0]) ++ [0] ++ U := by simp [List.append_assoc]
      have hsep2 : P ++ [0] ++ [] ++ [1] = P ++ [0] ++ [1] := by simp [List.append_assoc]
      rw [hsep1, hsep2, o_append_zero, o_snoc_zero, ord_eq_ofNat_of_blocks_nil hU0,
          o_append_zero, ord_singleton_pos (Nat.le_refl 1), add_assoc]
      apply add_lt_add_left _ (o P)
      change ofNat 1 + ofNat (blocks U).length < omega
      rw [← ofNat_add]
      exact ofNat_lt_omega _
    | cons d ds =>
      have hU_le : ∀ B ∈ blocks U, theta B ≤ theta (d :: ds) :=
        h3 (blocks P) (d :: ds) (blocks U) rfl (cons_ne_nil_worm d ds)
      have hzf1 : isZeroFree ((d :: ds) ++ [1]) = true := isZeroFree_snoc_succ hD_zf 0
      have hθ1 : theta ((d :: ds) ++ [1]) = theta (d :: ds) + 1 := by
        unfold theta; rw [decrWorm_append]; exact o_snoc_zero (decrWorm (d :: ds))
      have hsep1 : P ++ [0] ++ (d :: ds) ++ [0] ++ U = P ++ [0] ++ ((d :: ds) ++ [0] ++ U) := by
        simp [List.append_assoc]
      have hsep2 : P ++ [0] ++ (d :: ds) ++ [1] = P ++ [0] ++ ((d :: ds) ++ [1]) := by
        simp [List.append_assoc]
      rw [hsep1, hsep2, o_append_zero, o_append_zero]
      apply add_lt_add_left _ (o P)
      rw [ord_append_zero,
          (o_and_ord_of_isZeroFree (cons_ne_nil_worm d ds) hD_zf).2.1,
          (o_and_ord_of_isZeroFree (append_singleton_ne_nil (d :: ds) 1) hzf1).2.1,
          ord_eq U, ← foldl_add_shift]
      apply foldl_lt_omegaPow (blocks U)
      · rw [hθ1]; exact omegaPow_strictMono (lt_add_of_pos_right _ (omegaPow_pos 0))
      · intro B hB
        rw [hθ1]
        exact lt_of_le_of_lt (hU_le B hB) (lt_add_of_pos_right _ (omegaPow_pos 0))

/-- **Lemma 6.6**: For any NF worm `V = W ++ [a] ++ U`, `o V < o (W ++ [a + 1])`. -/
theorem o_lt_snoc_succ_of_isNF_aux : (h : Nat) → ∀ (W U : Worm) (a : Nat),
    maxLetter (W ++ [a] ++ U) ≤ h →
    isNF (W ++ [a] ++ U) = true →
    o (W ++ [a] ++ U) < o (W ++ [a + 1]) := by
  intro h
  induction h with
  | zero =>
    intro W U a hm hnf
    cases a with
    | zero => exact o_lt_snoc_one_of_isNF hnf
    | succ b =>
      have hmem : b + 1 ∈ W ++ [b + 1] ++ U := by simp
      have := mem_le_maxLetter hmem
      omega
  | succ h ih =>
    intro W U a hm hnf
    cases a with
    | zero => exact o_lt_snoc_one_of_isNF hnf
    | succ b =>
      obtain ⟨h1, _, h3⟩ := (isNF_iff_BlockChainNF (W ++ [b + 1] ++ U)).mp hnf
      rcases zero_decomp W with hD_zf | ⟨P, D, hD_zf, rfl⟩ <;>
      rcases first_zero_decomp U with hE_zf | ⟨E, U', hE_zf, rfl⟩
      · let M := W ++ [b + 1] ++ U
        have hM_zf : isZeroFree M = true := by
          unfold M; rw [isZeroFree_append, isZeroFree_snoc_succ hD_zf b, hE_zf]; rfl
        have hM_ne : M ≠ [] := by
          unfold M; intro hc
          exact append_singleton_ne_nil W (b + 1) (List.append_eq_nil_iff.mp hc).1
        have hM_mem : M ∈ blocks M := by rw [blocks_of_isZeroFree hM_zf]; exact .head []
        have hdec_nf : isNF (decrWorm M) = true := h1 M hM_mem hM_ne
        have hdec_m : maxLetter (decrWorm M) ≤ h := by
          have := maxLetter_decrWorm_lt hM_ne hM_zf
          dsimp only [M] at this ⊢
          omega
        have hdec_eq : decrWorm M = decrWorm W ++ [b] ++ decrWorm U := by
          unfold M; rw [decrWorm_append, decrWorm_append]; rfl
        rw [hdec_eq] at hdec_nf hdec_m
        have hzf2 : isZeroFree (W ++ [b + 2]) = true := isZeroFree_snoc_succ hD_zf (b + 1)
        rw [(o_and_ord_of_isZeroFree hM_ne hM_zf).1,
            (o_and_ord_of_isZeroFree (append_singleton_ne_nil W (b + 2)) hzf2).1]
        apply omegaPow_strictMono
        unfold theta
        rw [hdec_eq, decrWorm_append]
        exact ih (decrWorm W) (decrWorm U) b hdec_m hdec_nf
      · let M := W ++ [b + 1] ++ E
        have hV_eq : W ++ [b + 1] ++ (E ++ [0] ++ U') = M ++ [0] ++ U' := by
          unfold M; simp [List.append_assoc]
        have hM_zf : isZeroFree M = true := by
          unfold M; rw [isZeroFree_append, isZeroFree_snoc_succ hD_zf b, hE_zf]; rfl
        have hM_ne : M ≠ [] := by
          unfold M; intro hc
          exact append_singleton_ne_nil W (b + 1) (List.append_eq_nil_iff.mp hc).1
        have hbl : blocks (W ++ [b + 1] ++ (E ++ [0] ++ U')) = [] ++ (M :: blocks U') := by
          rw [hV_eq, blocks_append_zero, blocks_of_isZeroFree hM_zf]; rfl
        have hM_mem : M ∈ blocks (W ++ [b + 1] ++ (E ++ [0] ++ U')) := by
          rw [hbl]; exact .head _
        have hdec_nf : isNF (decrWorm M) = true := h1 M hM_mem hM_ne
        have hdec_m : maxLetter (decrWorm M) ≤ h := by
          have hlt1 := maxLetter_decrWorm_lt hM_ne hM_zf
          have hle2 := blocks_maxLetter_le _ hM_mem
          omega
        have hdec_eq : decrWorm M = decrWorm W ++ [b] ++ decrWorm E := by
          unfold M; rw [decrWorm_append, decrWorm_append]; rfl
        rw [hdec_eq] at hdec_nf hdec_m
        have hθ_lt : theta M < theta (W ++ [b + 2]) := by
          unfold theta
          rw [hdec_eq, decrWorm_append]
          exact ih (decrWorm W) (decrWorm E) b hdec_m hdec_nf
        have hU'_le : ∀ B ∈ blocks U', theta B ≤ theta M := h3 [] M (blocks U') hbl hM_ne
        have hzf2 : isZeroFree (W ++ [b + 2]) = true := isZeroFree_snoc_succ hD_zf (b + 1)
        rw [hV_eq, o_append_zero,
            (o_and_ord_of_isZeroFree hM_ne hM_zf).1,
            (o_and_ord_of_isZeroFree (append_singleton_ne_nil W (b + 2)) hzf2).1,
            ord_eq U', ← foldl_add_shift]
        exact foldl_lt_omegaPow (blocks U') (omegaPow_strictMono hθ_lt)
          (fun B hB => lt_of_le_of_lt (hU'_le B hB) hθ_lt)
      · let M := D ++ [b + 1] ++ U
        have hV_eq : P ++ [0] ++ D ++ [b + 1] ++ U = P ++ [0] ++ M := by
          unfold M; simp [List.append_assoc]
        have hW2_eq : P ++ [0] ++ D ++ [b + 2] = P ++ [0] ++ (D ++ [b + 2]) := by
          simp [List.append_assoc]
        have hM_zf : isZeroFree M = true := by
          unfold M; rw [isZeroFree_append, isZeroFree_snoc_succ hD_zf b, hE_zf]; rfl
        have hM_ne : M ≠ [] := by
          unfold M; intro hc
          exact append_singleton_ne_nil D (b + 1) (List.append_eq_nil_iff.mp hc).1
        have hM_mem : M ∈ blocks (P ++ [0] ++ D ++ [b + 1] ++ U) := by
          rw [hV_eq, blocks_append_zero, blocks_of_isZeroFree hM_zf]
          exact List.mem_append_right _ (.head [])
        have hdec_nf : isNF (decrWorm M) = true := h1 M hM_mem hM_ne
        have hdec_m : maxLetter (decrWorm M) ≤ h := by
          have hlt1 := maxLetter_decrWorm_lt hM_ne hM_zf
          have hle2 := blocks_maxLetter_le _ hM_mem
          omega
        have hdec_eq : decrWorm M = decrWorm D ++ [b] ++ decrWorm U := by
          unfold M; rw [decrWorm_append, decrWorm_append]; rfl
        rw [hdec_eq] at hdec_nf hdec_m
        have hzf2 : isZeroFree (D ++ [b + 2]) = true := isZeroFree_snoc_succ hD_zf (b + 1)
        rw [hV_eq, hW2_eq, o_append_zero, o_append_zero]
        apply add_lt_add_left _ (o P)
        rw [(o_and_ord_of_isZeroFree hM_ne hM_zf).2.1,
            (o_and_ord_of_isZeroFree (append_singleton_ne_nil D (b + 2)) hzf2).2.1]
        apply omegaPow_strictMono
        unfold theta
        rw [hdec_eq, decrWorm_append]
        exact ih (decrWorm D) (decrWorm U) b hdec_m hdec_nf
      · let M := D ++ [b + 1] ++ E
        have hV_eq : P ++ [0] ++ D ++ [b + 1] ++ (E ++ [0] ++ U') = (P ++ [0] ++ M) ++ [0] ++ U' := by
          unfold M; simp [List.append_assoc]
        have hV_eq2 : P ++ [0] ++ D ++ [b + 1] ++ (E ++ [0] ++ U') = P ++ [0] ++ (M ++ [0] ++ U') := by
          unfold M; simp [List.append_assoc]
        have hW2_eq : P ++ [0] ++ D ++ [b + 2] = P ++ [0] ++ (D ++ [b + 2]) := by
          simp [List.append_assoc]
        have hM_zf : isZeroFree M = true := by
          unfold M; rw [isZeroFree_append, isZeroFree_snoc_succ hD_zf b, hE_zf]; rfl
        have hM_ne : M ≠ [] := by
          unfold M; intro hc
          exact append_singleton_ne_nil D (b + 1) (List.append_eq_nil_iff.mp hc).1
        have hbl : blocks (P ++ [0] ++ D ++ [b + 1] ++ (E ++ [0] ++ U')) =
                   blocks P ++ (M :: blocks U') := by
          rw [hV_eq, blocks_append_zero, blocks_append_zero, blocks_of_isZeroFree hM_zf,
              List.append_assoc]
          rfl
        have hM_mem : M ∈ blocks (P ++ [0] ++ D ++ [b + 1] ++ (E ++ [0] ++ U')) := by
          rw [hbl]; exact List.mem_append_right _ (.head _)
        have hdec_nf : isNF (decrWorm M) = true := h1 M hM_mem hM_ne
        have hdec_m : maxLetter (decrWorm M) ≤ h := by
          have hlt1 := maxLetter_decrWorm_lt hM_ne hM_zf
          have hle2 := blocks_maxLetter_le _ hM_mem
          omega
        have hdec_eq : decrWorm M = decrWorm D ++ [b] ++ decrWorm E := by
          unfold M; rw [decrWorm_append, decrWorm_append]; rfl
        rw [hdec_eq] at hdec_nf hdec_m
        have hθ_lt : theta M < theta (D ++ [b + 2]) := by
          unfold theta
          rw [hdec_eq, decrWorm_append]
          exact ih (decrWorm D) (decrWorm E) b hdec_m hdec_nf
        have hU'_le : ∀ B ∈ blocks U', theta B ≤ theta M := h3 (blocks P) M (blocks U') hbl hM_ne
        have hzf2 : isZeroFree (D ++ [b + 2]) = true := isZeroFree_snoc_succ hD_zf (b + 1)
        rw [hV_eq2, hW2_eq, o_append_zero, o_append_zero]
        apply add_lt_add_left _ (o P)
        rw [ord_append_zero,
            (o_and_ord_of_isZeroFree hM_ne hM_zf).2.1,
            (o_and_ord_of_isZeroFree (append_singleton_ne_nil D (b + 2)) hzf2).2.1,
            ord_eq U', ← foldl_add_shift]
        exact foldl_lt_omegaPow (blocks U') (omegaPow_strictMono hθ_lt)
          (fun B hB => lt_of_le_of_lt (hU'_le B hB) hθ_lt)

theorem o_lt_snoc_succ_of_isNF {W U : Worm} {a : Nat}
    (hnf : isNF (W ++ [a] ++ U) = true) :
    o (W ++ [a] ++ U) < o (W ++ [a + 1]) :=
  o_lt_snoc_succ_of_isNF_aux (maxLetter (W ++ [a] ++ U)) W U a (Nat.le_refl _) hnf

/-- **Lemma 6.7**: On normal-form worms, `wormLtLex U V = true ↔ o U < o V`, and `wormLeLex U V = true ↔ o U ≤ o V`. -/
theorem o_lt_of_wormLtLex_of_isNF {U V : Worm} (hU : isNF U = true)
    (hlt : wormLtLex U V = true) : o U < o V := by
  rcases wormLtLex_decomp.mp hlt with ⟨R, hne, rfl⟩ | ⟨W, U', V', a, b, hab, rfl, rfl⟩
  · exact o_lt_of_proper_prefix U hne
  · have h1 : o (W ++ [a] ++ U') < o (W ++ [a + 1]) := o_lt_snoc_succ_of_isNF hU
    have h2 : o (W ++ [a + 1]) ≤ o (W ++ [b]) := by
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt_ab
      · exact le_refl _
      · exact le_of_lt (o_lt_snoc_of_lt W hlt_ab)
    have h3 : o (W ++ [b]) ≤ o (W ++ [b] ++ V') := o_le_of_prefix (W ++ [b]) V'
    exact lt_of_lt_of_le h1 (le_trans h2 h3)

theorem wormLtLex_iff_o_lt {U V : Worm} (hU : isNF U = true) (hV : isNF V = true) :
    wormLtLex U V = true ↔ o U < o V := by
  constructor
  · exact o_lt_of_wormLtLex_of_isNF hU
  · intro holt
    rcases wormLtLex_trichotomy U V with hlex | rfl | hgt
    · exact hlex
    · exact absurd holt (lt_irrefl _)
    · exact absurd (o_lt_of_wormLtLex_of_isNF hV hgt) (not_lt_iff_le.mpr (le_of_lt holt))

theorem wormLeLex_iff_o_le {U V : Worm} (hU : isNF U = true) (hV : isNF V = true) :
    wormLeLex U V = true ↔ o U ≤ o V := by
  unfold wormLeLex
  rw [Bool.or_eq_true, decide_eq_true_eq, wormLtLex_iff_o_lt hU hV]
  constructor
  · rintro (rfl | hlt)
    · exact le_refl _
    · exact le_of_lt hlt
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact .inr hlt
    · left
      rw [eq_canonWorm_of_isNF hU, eq_canonWorm_of_isNF hV, heq]

/-! ## 4. Lemma 6.8 (Truncations of Normal-Form Worms) -/

/-- Helper extracting `(Bs, D, E, Rest_orig)` so `blocks P = Bs ++ [D]` and `blocks (P ++ R) = Bs ++ ((D ++ E) :: Rest_orig)`. -/
theorem blocks_prefix_decomp (P R : Worm) :
    ∃ Bs Rest_orig : List Worm, ∃ D E : Worm,
      isZeroFree D = true ∧ isZeroFree E = true ∧
      blocks P = Bs ++ [D] ∧
      blocks (P ++ R) = Bs ++ ((D ++ E) :: Rest_orig) := by
  rcases zero_decomp P with hP_zf | ⟨P0, D, hD_zf, rfl⟩ <;>
  rcases first_zero_decomp R with hR_zf | ⟨E, R', hE_zf, rfl⟩
  · refine ⟨[], [], P, R, hP_zf, hR_zf, blocks_of_isZeroFree hP_zf, ?_⟩
    have hPR : isZeroFree (P ++ R) = true := by rw [isZeroFree_append, hP_zf, hR_zf]; rfl
    exact blocks_of_isZeroFree hPR
  · refine ⟨[], blocks R', P, E, hP_zf, hE_zf, blocks_of_isZeroFree hP_zf, ?_⟩
    have heq : P ++ (E ++ [0] ++ R') = (P ++ E) ++ [0] ++ R' := by simp [List.append_assoc]
    have hPE : isZeroFree (P ++ E) = true := by rw [isZeroFree_append, hP_zf, hE_zf]; rfl
    rw [heq, blocks_append_zero, blocks_of_isZeroFree hPE]; rfl
  · refine ⟨blocks P0, [], D, R, hD_zf, hR_zf, ?_, ?_⟩
    · rw [blocks_append_zero, blocks_of_isZeroFree hD_zf]
    · have heq : (P0 ++ [0] ++ D) ++ R = P0 ++ [0] ++ (D ++ R) := by simp [List.append_assoc]
      have hDR : isZeroFree (D ++ R) = true := by rw [isZeroFree_append, hD_zf, hR_zf]; rfl
      rw [heq, blocks_append_zero, blocks_of_isZeroFree hDR]
  · refine ⟨blocks P0, blocks R', D, E, hD_zf, hE_zf, ?_, ?_⟩
    · rw [blocks_append_zero, blocks_of_isZeroFree hD_zf]
    · have heq : (P0 ++ [0] ++ D) ++ (E ++ [0] ++ R') = (P0 ++ [0] ++ (D ++ E)) ++ [0] ++ R' := by
        simp [List.append_assoc]
      have hDE : isZeroFree (D ++ E) = true := by rw [isZeroFree_append, hD_zf, hE_zf]; rfl
      rw [heq, blocks_append_zero, blocks_append_zero, blocks_of_isZeroFree hDE, List.append_assoc]; rfl

/-- **Lemma 6.8(i)**: Every prefix of an NF worm is NF. -/
theorem isNF_prefix_aux : (h : Nat) → ∀ (P R : Worm),
    maxLetter (P ++ R) ≤ h → isNF (P ++ R) = true → isNF P = true := by
  intro h
  induction h with
  | zero =>
    intro P R hm _
    have hmP : maxLetter P = 0 := by
      have := maxLetter_le_append_left P R; omega
    exact isNF_of_isAllZero (isAllZero_of_maxLetter_zero P hmP)
  | succ h ih =>
    intro P R hm hnf
    obtain ⟨Bs, Rest_orig, D, E, hD_zf, hE_zf, hblP, hblPR⟩ := blocks_prefix_decomp P R
    have horig : BlockChainNF isNF (Bs ++ ((D ++ E) :: Rest_orig)) := by
      rw [← hblPR]; exact (isNF_iff_BlockChainNF (P ++ R)).mp hnf
    rw [isNF_iff_BlockChainNF, hblP]
    apply BlockChainNF_replace_tail horig
    · apply BlockChainNF_singleton_of_isNF
      intro hDne
      have hDE_zf : isZeroFree (D ++ E) = true := by rw [isZeroFree_append, hD_zf, hE_zf]; rfl
      have hDE_ne : D ++ E ≠ [] := fun hc => hDne (List.append_eq_nil_iff.mp hc).1
      have hDE_mem : D ++ E ∈ blocks (P ++ R) := by
        rw [hblPR]; exact List.mem_append_right _ (.head _)
      have hdec_nf := horig.1 (D ++ E) (List.mem_append_right _ (.head _)) hDE_ne
      have hdec_m : maxLetter (decrWorm (D ++ E)) ≤ h := by
        have hlt1 := maxLetter_decrWorm_lt hDE_ne hDE_zf
        have hle2 := blocks_maxLetter_le _ hDE_mem
        omega
      rw [decrWorm_append] at hdec_nf hdec_m
      exact ih (decrWorm D) (decrWorm E) hdec_m hdec_nf
    · by_cases hDne : D = []
      · subst hDne
        left; intro C hC; exact List.mem_singleton.mp hC
      · right
        refine ⟨(fun hc => hDne (List.append_eq_nil_iff.mp hc).1), ?_⟩
        intro C hC
        rw [List.mem_singleton.mp hC]
        unfold theta
        rw [decrWorm_append]
        exact o_le_of_prefix (decrWorm D) (decrWorm E)

theorem isNF_prefix {P : Worm} (R : Worm) (hnf : isNF (P ++ R) = true) : isNF P = true :=
  isNF_prefix_aux (maxLetter (P ++ R)) P R (Nat.le_refl _) hnf

theorem isNF_take (k : Nat) {W : Worm} (hnf : isNF W = true) : isNF (W.take k) = true := by
  have hsplit : W.take k ++ W.drop k = W := List.take_append_drop k W
  rw [← hsplit] at hnf
  exact isNF_prefix (W.drop k) hnf

theorem isNF_stripped {W : Worm} (hnf : isNF W = true) : isNF (splitTrailingZeros W).1 = true := by
  have hspec := (splitTrailingZeros_spec W).1
  rw [hspec] at hnf
  exact isNF_prefix _ hnf

/-- **Lemma 6.8(ii)**: Lowering the last letter of an NF worm preserves NF. -/
theorem isNF_snoc_pred_aux : (h : Nat) → ∀ (W : Worm) (c : Nat),
    maxLetter (W ++ [c + 1]) ≤ h → isNF (W ++ [c + 1]) = true → isNF (W ++ [c]) = true := by
  intro h
  induction h with
  | zero =>
    intro W c hm _
    have hmem : c + 1 ∈ W ++ [c + 1] := List.mem_append_right W (.head [])
    have := mem_le_maxLetter hmem
    omega
  | succ h ih =>
    intro W c hm hnf
    have hex_bl : ∃ Bs : List Worm, ∃ D : Worm,
        isZeroFree D = true ∧
        blocks (W ++ [c + 1]) = Bs ++ [D ++ [c + 1]] ∧
        blocks (W ++ [c]) = Bs ++ blocks (D ++ [c]) := by
      rcases zero_decomp W with hW_zf | ⟨P0, D, hD_zf, rfl⟩
      · refine ⟨[], W, hW_zf, blocks_of_isZeroFree (isZeroFree_snoc_succ hW_zf c), rfl⟩
      · refine ⟨blocks P0, D, hD_zf, ?_, ?_⟩
        · have heq : P0 ++ [0] ++ D ++ [c + 1] = P0 ++ [0] ++ (D ++ [c + 1]) := by simp [List.append_assoc]
          rw [heq, blocks_append_zero, blocks_of_isZeroFree (isZeroFree_snoc_succ hD_zf c)]
        · have heq : P0 ++ [0] ++ D ++ [c] = P0 ++ [0] ++ (D ++ [c]) := by simp [List.append_assoc]
          rw [heq, blocks_append_zero]
    obtain ⟨Bs, D, hD_zf, hbl1, hbl0⟩ := hex_bl
    have horig : BlockChainNF isNF (Bs ++ [D ++ [c + 1]]) := by
      rw [← hbl1]; exact (isNF_iff_BlockChainNF (W ++ [c + 1])).mp hnf
    have hDc1_zf : isZeroFree (D ++ [c + 1]) = true := isZeroFree_snoc_succ hD_zf c
    have hDc1_ne : D ++ [c + 1] ≠ [] := append_singleton_ne_nil D (c + 1)
    have hDc1_mem : D ++ [c + 1] ∈ blocks (W ++ [c + 1]) := by
      rw [hbl1]; exact List.mem_append_right _ (.head [])
    have hdec_nf : isNF (decrWorm (D ++ [c + 1])) = true :=
      horig.1 (D ++ [c + 1]) (List.mem_append_right _ (.head [])) hDc1_ne
    have hdec_m : maxLetter (decrWorm (D ++ [c + 1])) ≤ h := by
      have hlt1 := maxLetter_decrWorm_lt hDc1_ne hDc1_zf
      have hle2 := blocks_maxLetter_le _ hDc1_mem
      omega
    rw [isNF_iff_BlockChainNF, hbl0]
    cases c with
    | zero =>
      have hbl_D0 : blocks (D ++ [0]) = [D, []] := by
        simpa [blocks_of_isZeroFree hD_zf] using blocks_append_zero D []
      rw [hbl_D0]
      have hD_dec_nf : isNF (decrWorm D) = true := by
        rw [decrWorm_append] at hdec_nf
        exact isNF_prefix [0] hdec_nf
      apply BlockChainNF_replace_tail horig
      · cases D with
        | nil =>
          refine ⟨(fun _ hC hcne => by
              rcases List.mem_cons.mp hC with rfl | hC2
              · exact absurd rfl hcne
              · rcases List.mem_singleton.mp hC2 with rfl; exact absurd rfl hcne), ?_, ?_⟩
          · intro L1 L2 heq C hC
            cases L1 with
            | nil =>
              injection heq with _ htl; subst htl
              exact List.mem_singleton.mp hC
            | cons _ l1 =>
              injection heq with _ htl
              cases l1 with
              | nil => injection htl with _ hnil; subst hnil; nomatch hC
              | cons _ l2 => injection htl with _ hnil; cases l2 <;> nomatch hnil
          · intro L1 Q L2 heq hQne
            cases L1 with
            | nil => injection heq with hQ _; exact absurd hQ.symm hQne
            | cons _ l1 =>
              injection heq with _ htl
              cases l1 with
              | nil => injection htl with hQ _; exact absurd hQ.symm hQne
              | cons _ l2 => injection htl with _ hnil; cases l2 <;> nomatch hnil
        | cons d ds =>
          rw [← nonIncBlocks_iff_BlockChainNF isNF [[]] (cons_ne_nil_worm d ds)]
          dsimp only [nonIncBlocks]
          rw [hD_dec_nf]
          rfl
      · right
        refine ⟨hDc1_ne, ?_⟩
        intro C hC
        have hθ1 : theta (D ++ [1]) = theta D + 1 := by
          unfold theta; rw [decrWorm_append]; exact o_snoc_zero (decrWorm D)
        rcases List.mem_cons.mp hC with rfl | hC2
        · rw [hθ1]; exact le_add_right _ _
        · rcases List.mem_singleton.mp hC2 with rfl
          rw [theta_nil]; exact zero_le _
    | succ b =>
      have hDc_zf : isZeroFree (D ++ [b + 1]) = true := isZeroFree_snoc_succ hD_zf b
      rw [blocks_of_isZeroFree hDc_zf]
      apply BlockChainNF_replace_tail horig
      · apply BlockChainNF_singleton_of_isNF
        intro _
        rw [decrWorm_append] at hdec_nf hdec_m ⊢
        exact ih (decrWorm D) b hdec_m hdec_nf
      · right
        refine ⟨hDc1_ne, ?_⟩
        intro C hC
        rcases List.mem_singleton.mp hC with rfl
        unfold theta
        rw [decrWorm_append, decrWorm_append]
        exact le_of_lt (o_lt_snoc_succ b (decrWorm D))

theorem isNF_snoc_pred {W : Worm} {c : Nat} (hnf : isNF (W ++ [c + 1]) = true) :
    isNF (W ++ [c]) = true :=
  isNF_snoc_pred_aux (maxLetter (W ++ [c + 1])) W c (Nat.le_refl _) hnf

theorem isNF_snoc_le (W : Worm) {v c : Nat} (hle : v ≤ c)
    (hnf : isNF (W ++ [c]) = true) : isNF (W ++ [v]) = true := by
  induction hle with
  | refl => exact hnf
  | @step m _ ih => exact ih (isNF_snoc_pred hnf)

theorem isNF_wormPred {Y : Worm} (hY_nf : isNF Y = true) (hY_strip : isStripped Y = true) :
    isNF (wormPred Y) = true := by
  obtain ⟨hne, hlast⟩ := isStripped_iff.mp hY_strip
  obtain ⟨init, hYeq, hWPeq⟩ := snoc_decomp Y hne
  let c := lastVal Y
  have hc : lastVal Y = c := rfl
  rw [hc] at hYeq hWPeq hlast
  rw [hYeq] at hY_nf
  rw [hWPeq]
  exact isNF_snoc_le init (by omega : c - 1 ≤ c) hY_nf

/-! ## 5. Lemma 6.9 (Expansions, Candidates, and Runs Preserve Normal Form) -/

theorem blocks_repeatWorm_snoc_zero {D : Worm} (hD_zf : isZeroFree D = true) :
    (k : Nat) → blocks (repeatWorm (D ++ [0]) (k + 1)) = List.replicate (k + 1) D ++ [[]]
  | 0 => by
    change blocks ((D ++ [0]) ++ []) = [D, []]
    rw [List.append_nil]
    simpa [blocks_of_isZeroFree hD_zf] using blocks_append_zero D []
  | k + 1 => by
    change blocks ((D ++ [0]) ++ repeatWorm (D ++ [0]) (k + 1)) =
           D :: (List.replicate (k + 1) D ++ [[]])
    have heq : (D ++ [0]) ++ repeatWorm (D ++ [0]) (k + 1) =
               D ++ [0] ++ repeatWorm (D ++ [0]) (k + 1) := rfl
    rw [heq, blocks_append_zero, blocks_of_isZeroFree hD_zf,
        blocks_repeatWorm_snoc_zero hD_zf k]
    rfl

theorem BlockChainNF_replicate_snoc_nil {D : Worm} (hD_ne : D ≠ [])
    (hdec : isNF (decrWorm D) = true) :
    (k : Nat) → BlockChainNF isNF (List.replicate (k + 1) D ++ [[]])
  | 0 => by
    cases D with
    | nil => exact absurd rfl hD_ne
    | cons d ds =>
      change BlockChainNF isNF ((d :: ds) :: [[]])
      rw [← nonIncBlocks_iff_BlockChainNF isNF [[]] (cons_ne_nil_worm d ds)]
      dsimp only [nonIncBlocks]
      rw [hdec]
      rfl
  | k + 1 => by
    cases D with
    | nil => exact absurd rfl hD_ne
    | cons d ds =>
      simp only [List.replicate_succ, List.cons_append]
      rw [← nonIncBlocks_iff_BlockChainNF isNF _ (cons_ne_nil_worm d ds)]
      dsimp only [nonIncBlocks]
      simp only [Bool.and_eq_true, decide_eq_true_eq, le_refl, and_true]
      refine ⟨hdec, ?_⟩
      rw [nonIncBlocks_iff_BlockChainNF isNF _ (cons_ne_nil_worm d ds)]
      exact BlockChainNF_replicate_snoc_nil (cons_ne_nil_worm d ds) hdec k

theorem BlockChainNF_all_nil : (m : Nat) → BlockChainNF isNF (List.replicate m [])
  | m => by
    have hall : ∀ B ∈ List.replicate m ([] : Worm), B = [] :=
      (all_isEmpty_iff_forall_eq_nil _).mp (all_isEmpty_replicate_nil m)
    refine ⟨(fun B hB hne => absurd (hall B hB) hne), ?_, ?_⟩
    · intro L1 L2 heq B hB
      exact hall B (mem_suffix_of_append heq hB)
    · intro L1 Q L2 heq hQne
      have hQin : Q ∈ List.replicate m ([] : Worm) := by
        rw [heq]; exact List.mem_append_right L1 (.head L2)
      exact absurd (hall Q hQin) hQne

theorem o_expWorm_lt {Y : Worm} (hY : isStripped Y = true) (k : Nat) :
    o (expWorm Y k) < o Y := by
  cases k with
  | zero =>
    unfold expWorm repeatWorm
    rw [List.append_nil]
    exact (o_wormPred_lt hY).1
  | succ m =>
    rw [expWorm_eq_cand (isStripped_iff.mp hY).1 (Nat.succ_pos m)]
    exact o_cand_lt hY _

/-- **Lemma 6.9(a)**: For every NF stripped worm `Y` and `k : Nat`, `isNF (expWorm Y k) = true`. -/
theorem isNF_expWorm_aux : (h : Nat) → ∀ (Y : Worm),
    maxLetter Y ≤ h → isNF Y = true → isStripped Y = true →
    ∀ (k : Nat), isNF (expWorm Y k) = true := by
  intro h
  induction h with
  | zero =>
    intro Y hm _ hY _
    obtain ⟨hne, hlast⟩ := isStripped_iff.mp hY
    obtain ⟨init, hYeq, _⟩ := snoc_decomp Y hne
    let c := lastVal Y
    have hc : lastVal Y = c := rfl
    rw [hc] at hYeq hlast
    have hmem : c ∈ Y := by rw [hYeq]; exact List.mem_append_right init (.head [])
    have := mem_le_maxLetter hmem
    omega
  | succ h ih =>
    intro Y hm hnf hY k
    -- Extract last zero-free stripped block `A` of `Y`:
    have hex_A : ∃ Bs : List Worm, ∃ A : Worm,
        isZeroFree A = true ∧ isStripped A = true ∧
        blocks Y = Bs ++ [A] ∧
        blocks (expWorm Y k) = Bs ++ blocks (expWorm A k) := by
      rcases zero_decomp Y with hY_zf | ⟨P0, A, hA_zf, rfl⟩
      · exact ⟨[], Y, hY_zf, hY, blocks_of_isZeroFree hY_zf, rfl⟩
      · obtain ⟨_, hlastY⟩ := isStripped_iff.mp hY
        have hAne : A ≠ [] := by
          intro hnil; subst hnil
          have h0 : lastVal (P0 ++ [0]) = 0 := lastVal_append_nonempty P0 [0] (cons_ne_nil_worm 0 [])
          simp only [List.append_nil] at hlastY
          omega
        have hA_strip : isStripped A = true := by
          rw [isStripped_iff]
          exact ⟨hAne, by rwa [lastVal_append_nonempty (P0 ++ [0]) A hAne] at hlastY⟩
        refine ⟨blocks P0, A, hA_zf, hA_strip, ?_, ?_⟩
        · rw [blocks_append_zero, blocks_of_isZeroFree hA_zf]
        · rw [expWorm_prefix_intact P0 hA_strip k, blocks_append_zero]
    obtain ⟨Bs, A, hA_zf, hA_strip, hblY, hblExp⟩ := hex_A
    obtain ⟨hAne, hAlast⟩ := isStripped_iff.mp hA_strip
    have horig : BlockChainNF isNF (Bs ++ [A]) := by
      rw [← hblY]; exact (isNF_iff_BlockChainNF Y).mp hnf
    have hAmem : A ∈ blocks Y := by rw [hblY]; exact List.mem_append_right _ (.head [])
    have hdecA_nf : isNF (decrWorm A) = true := horig.1 A (List.mem_append_right _ (.head [])) hAne
    have hmA : maxLetter A ≤ h + 1 := Nat.le_trans (blocks_maxLetter_le Y hAmem) hm
    rw [isNF_iff_BlockChainNF, hblExp]
    rcases Nat.lt_or_ge (lastVal A) 2 with hc1 | hc2
    · -- Case `lastVal A = 1`:
      have hc_eq : lastVal A = 1 := by omega
      obtain ⟨D, hAeq, _⟩ := snoc_decomp A hAne
      rw [hc_eq] at hAeq
      have hD_zf : isZeroFree D = true := by
        rw [hAeq, isZeroFree_append] at hA_zf
        exact (Bool.and_eq_true _ _).mp hA_zf |>.1
      have hexp_eq : expWorm A k = repeatWorm (D ++ [0]) (k + 1) := by
        rw [hAeq]
        unfold expWorm
        rw [B_append_one hD_zf, wormPred_append_nonempty D [1] (cons_ne_nil_worm 1 []),
            wormPred_singleton]
        rfl
      rw [hexp_eq, blocks_repeatWorm_snoc_zero hD_zf k]
      by_cases hDne : D = []
      · subst hDne
        have hrep_eq : ∀ m : Nat, List.replicate (m + 1) ([] : Worm) ++ [[]] = List.replicate (m + 2) [] := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            calc List.replicate (m + 2) ([] : Worm) ++ [[]]
              _ = [] :: (List.replicate (m + 1) [] ++ [[]]) := rfl
              _ = [] :: List.replicate (m + 2) [] := by rw [ihm]
              _ = List.replicate (m + 3) [] := rfl
        rw [hrep_eq k]
        exact BlockChainNF_replace_tail horig (BlockChainNF_all_nil (k + 2))
          (.inl ((all_isEmpty_iff_forall_eq_nil _).mp (all_isEmpty_replicate_nil (k + 2))))
      · have hD_dec_nf : isNF (decrWorm D) = true := by
          rw [hAeq, decrWorm_append] at hdecA_nf
          exact isNF_prefix [0] hdecA_nf
        apply BlockChainNF_replace_tail horig (BlockChainNF_replicate_snoc_nil hDne hD_dec_nf k)
        right
        refine ⟨hAne, ?_⟩
        intro C hC
        have hθA : theta A = theta D + 1 := by
          rw [hAeq]; unfold theta; rw [decrWorm_append]; exact o_snoc_zero (decrWorm D)
        rcases List.mem_append.mp hC with hC1 | hC2
        · have hCD : C = D := by
            clear hAeq hexp_eq horig hblY hblExp hmA hdecA_nf hAmem hθA hD_dec_nf hC
            induction k with
            | zero => exact List.mem_singleton.mp hC1
            | succ m ihm =>
              rcases List.mem_cons.mp hC1 with rfl | hmem
              · rfl
              · exact ihm hmem
          rw [hCD, hθA]; exact le_add_right _ _
        · rcases List.mem_singleton.mp hC2 with rfl
          rw [theta_nil]; exact zero_le _
    · -- Case `lastVal A ≥ 2`:
      obtain ⟨hexp_dec, hexp_zf⟩ := expWorm_decrWorm hA_zf hc2 k
      have hexp_ne : expWorm A k ≠ [] := by
        unfold expWorm
        intro hc
        have hwp_nil := (List.append_eq_nil_iff.mp hc).1
        have hlen := congrArg List.length hwp_nil
        rw [wormPred_length] at hlen
        exact hAne (List.eq_nil_of_length_eq_zero hlen)
      have hdecA_strip : isStripped (decrWorm A) = true := isStripped_decrWorm hAne hc2
      have hdecA_m : maxLetter (decrWorm A) ≤ h := by
        have := maxLetter_decrWorm_lt hAne hA_zf; omega
      rw [blocks_of_isZeroFree hexp_zf]
      apply BlockChainNF_replace_tail horig
      · apply BlockChainNF_singleton_of_isNF
        intro _
        rw [hexp_dec]
        exact ih (decrWorm A) hdecA_m hdecA_nf hdecA_strip k
      · right
        refine ⟨hAne, ?_⟩
        intro C hC
        rcases List.mem_singleton.mp hC with rfl
        unfold theta
        rw [hexp_dec]
        exact le_of_lt (o_expWorm_lt hdecA_strip k)

theorem isNF_expWorm {Y : Worm} (hY_nf : isNF Y = true) (hY_strip : isStripped Y = true)
    (k : Nat) : isNF (expWorm Y k) = true :=
  isNF_expWorm_aux (maxLetter Y) Y (Nat.le_refl _) hY_nf hY_strip k

/-- Initial segment `[f idx, ..., f (idx + m - 1)]` of stream `f`. -/
def streamPrefix (f : Nat → Nat) (idx : Nat) : Nat → Worm
  | 0 => []
  | m + 1 => f idx :: streamPrefix f (idx + 1) m

theorem streamPrefix_snoc (f : Nat → Nat) : (idx m : Nat) →
    streamPrefix f idx (m + 1) = streamPrefix f idx m ++ [f (idx + m)]
  | idx, 0 => by simp [streamPrefix]
  | idx, m + 1 => by
    have hidx : idx + 1 + m = idx + (m + 1) := by omega
    calc streamPrefix f idx (m + 2)
      _ = f idx :: streamPrefix f (idx + 1) (m + 1) := rfl
      _ = f idx :: (streamPrefix f (idx + 1) m ++ [f (idx + 1 + m)]) := by
          rw [streamPrefix_snoc f (idx + 1) m]
      _ = streamPrefix f idx (m + 1) ++ [f (idx + (m + 1))] := by rw [hidx]; rfl

theorem truncStream_eq_streamPrefix_snoc (f : Nat → Nat) : (idx n : Nat) →
    ∃ m v : Nat, v ≤ f (idx + m) ∧ truncStream f idx n = streamPrefix f idx m ++ [v] := by
  intro idx n
  rw [truncStream]
  by_cases h : n ≤ f idx
  · rw [if_pos h]
    exact ⟨0, n, by simpa using h, rfl⟩
  · rw [if_neg h]
    have hdec : n - (f idx + 1) < n := by omega
    obtain ⟨m, v, hv, heq⟩ := truncStream_eq_streamPrefix_snoc f (idx + 1) (n - (f idx + 1))
    refine ⟨m + 1, v, ?_, ?_⟩
    · have : idx + (m + 1) = idx + 1 + m := by omega
      rwa [this]
    · simp [streamPrefix, heq]
termination_by _ n => n

theorem drop_eq_getD_cons : (xs : Worm) → (idx : Nat) → idx < xs.length →
    xs.drop idx = xs.getD idx 0 :: xs.drop (idx + 1)
  | [], _, ht => nomatch ht
  | _ :: _, 0, _ => rfl
  | _ :: ys, i + 1, ht => drop_eq_getD_cons ys i (Nat.lt_of_succ_lt_succ ht)

theorem streamPrefix_eq_take_repeatWorm {L : Worm} (hL : L ≠ []) :
    (m : Nat) → (idx : Nat) → {j : Nat} → idx + m ≤ (repeatWorm L j).length →
    streamPrefix (periodic L) idx m = ((repeatWorm L j).drop idx).take m
  | 0, _, _, _ => rfl
  | m + 1, idx, j, hlen => by
    have hlt : idx < (repeatWorm L j).length := by omega
    rw [streamPrefix, drop_eq_getD_cons (repeatWorm L j) idx hlt, List.take_succ_cons,
        periodic_matches_repeatWorm L hL j idx hlt,
        streamPrefix_eq_take_repeatWorm hL m (idx + 1) (j := j) (by omega)]

/-- **Lemma 6.9(b)**: For every NF stripped worm `Y` and `n : Nat`, `isNF (cand Y n) = true`. -/
theorem isNF_cand {Y : Worm} (hY_nf : isNF Y = true) (hY_strip : isStripped Y = true)
    (n : Nat) : isNF (cand Y n) = true := by
  have hYne : Y ≠ [] := (isStripped_iff.mp hY_strip).1
  have hBne : B Y ≠ [] := B_ne_nil hYne
  have hBlen : 1 ≤ (B Y).length := by cases h : B Y with | nil => exact absurd h hBne | cons _ _ => simp
  obtain ⟨m, v, hv, htrunc⟩ := truncStream_eq_streamPrefix_snoc (periodic (B Y)) 0 n
  simp only [Nat.zero_add] at hv
  have hlen_bound : 0 + (m + 1) ≤ (repeatWorm (B Y) (m + 1)).length := by
    rw [repeatWorm_length]
    have := Nat.mul_le_mul_left (m + 1) hBlen
    omega
  have hpref_eq := streamPrefix_eq_take_repeatWorm hBne (m + 1) 0 hlen_bound
  simp only [List.drop_zero] at hpref_eq
  -- `wormPred Y ++ streamPrefix (periodic (B Y)) 0 (m + 1)` is a prefix of `expWorm Y (m + 1)`:
  have hexp_nf : isNF (expWorm Y (m + 1)) = true := isNF_expWorm hY_nf hY_strip (m + 1)
  have hexp_split : expWorm Y (m + 1) =
      (wormPred Y ++ streamPrefix (periodic (B Y)) 0 (m + 1)) ++
      (repeatWorm (B Y) (m + 1)).drop (m + 1) := by
    unfold expWorm
    rw [hpref_eq, List.append_assoc, List.take_append_drop]
  rw [hexp_split] at hexp_nf
  have hpref_nf : isNF (wormPred Y ++ streamPrefix (periodic (B Y)) 0 (m + 1)) = true :=
    isNF_prefix _ hexp_nf
  rw [streamPrefix_snoc, Nat.zero_add, ← List.append_assoc] at hpref_nf
  unfold cand
  rw [htrunc, ← List.append_assoc]
  exact isNF_snoc_le (wormPred Y ++ streamPrefix (periodic (B Y)) 0 m) hv hpref_nf

/-- **Lemma 6.9(c, d)**: Normal form is preserved at every step of `wormRun`. -/
theorem isNF_wormStep (base stride restartAdd : Nat) {X : Worm} (hX : isNF X = true) :
    isNF (wormStep base stride restartAdd X).2 = true := by
  have hspec := splitTrailingZeros_spec X
  rcases hsp : splitTrailingZeros X with ⟨Y, z⟩
  rw [hsp] at hspec
  unfold wormStep
  rw [hsp]
  by_cases hY : Y = []
  · subst hY; simp [isNF_singleton]
  · have hemp : Y.isEmpty = false := by cases Y with | nil => exact absurd rfl hY | cons _ _ => rfl
    simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have hstrip : isStripped Y = true := by
      rcases hspec.2 with ⟨heq, _⟩ | ⟨hs, _⟩
      · exact absurd heq hY
      · exact hs
    have hY_nf : isNF Y = true := by
      rw [hspec.1] at hX
      exact isNF_prefix _ hX
    exact isNF_cand hY_nf hstrip (stride * z + base)

theorem isNF_wormRun (base stride restartAdd : Nat) {X0 : Worm} (hX0 : isNF X0 = true) :
    (s : Nat) → isNF (wormRun base stride restartAdd X0 s) = true
  | 0 => hX0
  | s + 1 => isNF_wormStep base stride restartAdd (isNF_wormRun base stride restartAdd hX0 s)

/-! ## 6. Lemma 6.10 (Cofinality of `expWorm Y k`) -/

theorem lt_omega_eq_ofNat {γ : E0} (h : γ < omega) : ∃ m : Nat, γ = ofNat m := by
  cases hv : γ.val with
  | zero => exact ⟨0, Subtype.ext hv⟩
  | cons e r =>
    cases e with
    | zero =>
      obtain ⟨m, rfl⟩ := cnf_cons_zero_eq_repeatOmega r (by rw [← hv]; exact γ.property)
      exact ⟨m + 1, Subtype.ext (hv.trans (ofNat_eq_repeatOmega (m + 1)).symm)⟩
    | cons ee er =>
      -- `.cons (.cons ee er) r ≥ omega = .cons (.cons .zero .zero) .zero`!
      have hge : omega ≤ γ := by
        rw [show γ = ⟨.cons (.cons ee er) r, by rw [← hv]; exact γ.property⟩ from Subtype.ext hv]
        have h1 : (1 : E0) ≤ ⟨.cons ee er, (isCNF_tail (by rw [← hv]; exact γ.property)).1⟩ := by
          have hpos : (0 : E0) < ⟨.cons ee er, (isCNF_tail (by rw [← hv]; exact γ.property)).1⟩ :=
            pos_of_ne_zero (fun hc => nomatch congrArg Subtype.val hc)
          have := succ_le_of_lt hpos
          rwa [zero_add] at this
        exact le_trans (omegaPow_le_iff.mpr h1)
          (by
            change RawE0.ltb (.cons (.cons ee er) r) (.cons (.cons ee er) .zero) = false
            simp only [RawE0.ltb, beq_self_eq_true, ↓reduceIte])
      exact absurd h (not_lt_iff_le.mpr hge)

theorem isLimit_o_of_isStripped {W : Worm} (hW : isStripped W = true) :
    (o W).isLimit = true := by
  rcases zero_decomp W with hzf | ⟨P0, D, hD_zf, rfl⟩
  · obtain ⟨hne, _⟩ := isStripped_iff.mp hW
    obtain ⟨ho, hord, _, _, hlim⟩ := o_and_ord_of_isZeroFree hne hzf
    rwa [ho, ← hord]
  · obtain ⟨_, hlast⟩ := isStripped_iff.mp hW
    have hDne : D ≠ [] := by
      intro hnil; subst hnil
      have h0 : lastVal (P0 ++ [0]) = 0 := lastVal_append_nonempty P0 [0] (cons_ne_nil_worm 0 [])
      simp only [List.append_nil] at hlast
      omega
    obtain ⟨_, hordD, h1_le, _, _⟩ := o_and_ord_of_isZeroFree hDne hD_zf
    rw [o_append_zero, hordD]
    have hθ_ne : theta D ≠ 0 := ne_of_gt (lt_of_lt_of_le (omegaPow_pos 0) h1_le)
    -- `α + omegaPow γ` with `γ ≠ 0` always has last exponent `γ ≠ 0`, hence is a limit!
    generalize o P0 = α, theta D = γ at hθ_ne ⊢
    rcases α with ⟨av, ha⟩
    rcases γ with ⟨γv, hγc⟩
    cases γv with
    | zero => exact absurd rfl hθ_ne
    | cons eg rg =>
      revert ha
      induction av with
      | zero =>
        intro ha
        rw [show (⟨.zero, ha⟩ : E0) = 0 from rfl, zero_add]
        exact isLimit_omegaPow_of_ne_zero hθ_ne
      | cons ea ra _ ihra =>
        intro ha
        cases hlt : RawE0.ltb ea (.cons eg rg) with
        | true =>
          have habs : (⟨.cons ea ra, ha⟩ : E0) + omegaPow ⟨.cons eg rg, hγc⟩ = omegaPow ⟨.cons eg rg, hγc⟩ := by
            apply Subtype.ext
            change rawAdd (.cons ea ra) (.cons (.cons eg rg) .zero) = .cons (.cons eg rg) .zero
            dsimp only [rawAdd]; rw [if_pos hlt]
          rw [habs]
          exact isLimit_omegaPow_of_ne_zero hθ_ne
        | false =>
          have ⟨_, hra⟩ := isCNF_tail ha
          cases ra with
          | zero =>
            have hval : ((⟨.cons ea .zero, ha⟩ : E0) + omegaPow ⟨.cons eg rg, hγc⟩).val =
                        .cons ea (.cons (.cons eg rg) .zero) := by
              change rawAdd (.cons ea .zero) (.cons (.cons eg rg) .zero) = _
              dsimp only [rawAdd]; rw [if_neg (by rw [hlt]; decide)]
            apply isLimit_iff.mpr
            refine ⟨(fun hc => by have := congrArg Subtype.val hc; rw [hval] at this; nomatch this), ?_⟩
            change isSuccRaw ((⟨.cons ea .zero, ha⟩ : E0) + omegaPow ⟨.cons eg rg, hγc⟩).val = false
            rw [hval, isSuccRaw_cons_cons]
            rfl
          | cons e2 r2 =>
            have ih := isLimit_iff.mp (ihra hra)
            have hval : ((⟨.cons ea (.cons e2 r2), ha⟩ : E0) + omegaPow ⟨.cons eg rg, hγc⟩).val =
                        .cons ea ((⟨.cons e2 r2, hra⟩ : E0) + omegaPow ⟨.cons eg rg, hγc⟩).val := by
              change rawAdd (.cons ea (.cons e2 r2)) (.cons (.cons eg rg) .zero) =
                     .cons ea (rawAdd (.cons e2 r2) (.cons (.cons eg rg) .zero))
              dsimp only [rawAdd]; rw [if_neg (by rw [hlt]; decide)]
            apply isLimit_iff.mpr
            refine ⟨(fun hc => by have := congrArg Subtype.val hc; rw [hval] at this; nomatch this), ?_⟩
            change isSuccRaw ((⟨.cons ea (.cons e2 r2), ha⟩ : E0) + omegaPow ⟨.cons eg rg, hγc⟩).val = false
            rw [hval]
            cases htail : ((⟨.cons e2 r2, hra⟩ : E0) + omegaPow ⟨.cons eg rg, hγc⟩).val with
            | zero => exact absurd (Subtype.ext htail) ih.1
            | cons et rt =>
              rw [isSuccRaw_cons_cons]
              have hns : isSuccRaw ((⟨.cons e2 r2, hra⟩ : E0) + omegaPow ⟨.cons eg rg, hγc⟩).val = false := ih.2
              rwa [htail] at hns

theorem repeatOmegaE0_le_o_repeatWorm {d : Nat} {ds : Worm}
    (hD_zf : isZeroFree (d :: ds) = true) :
    (k : Nat) → repeatOmegaE0 (theta (d :: ds)) (k + 1) ≤ o (repeatWorm ((d :: ds) ++ [0]) (k + 1))
  | 0 => by
    change omegaPow (theta (d :: ds)) ≤ o (((d :: ds) ++ [0]) ++ [])
    rw [List.append_nil, o_snoc_zero, (o_and_ord_of_isZeroFree (cons_ne_nil_worm d ds) hD_zf).1]
    exact le_add_right _ _
  | k + 1 => by
    have ih := repeatOmegaE0_le_o_repeatWorm hD_zf k
    have hstarts : ∃ tr : Worm, repeatWorm ((d :: ds) ++ [0]) (k + 1) = d :: tr := by
      exact ⟨ds ++ [0] ++ repeatWorm ((d :: ds) ++ [0]) k, rfl⟩
    obtain ⟨tr, htr⟩ := hstarts
    have hd_ne : d ≠ 0 := mem_ne_zero_of_isZeroFree hD_zf d (.head ds)
    obtain ⟨kd, hkd⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ d)
    have hdk : d = kd + 1 := by omega
    have hord_eq : ord (repeatWorm ((d :: ds) ++ [0]) (k + 1)) = o (repeatWorm ((d :: ds) ++ [0]) (k + 1)) := by
      rw [htr, hdk, o_eq_ord_of_cons_pos]
    change repeatOmegaE0 (theta (d :: ds)) (k + 2) ≤
           o ((d :: ds) ++ [0] ++ repeatWorm ((d :: ds) ++ [0]) (k + 1))
    rw [o_append_zero, hord_eq,
        (o_and_ord_of_isZeroFree (cons_ne_nil_worm d ds) hD_zf).1]
    have ⟨_, hsum⟩ := repeatOmega_normalAdd (theta (d :: ds)) (k + 1)
    rw [← hsum]
    exact add_le_add_left ih _

/-- **Lemma 6.10**: For every stripped worm `Y` and `γ < o Y`, there exists `k` with `γ < o (expWorm Y k)`. -/
theorem exists_expWorm_gt_aux : (h : Nat) → ∀ (Y : Worm),
    maxLetter Y ≤ h → isStripped Y = true →
    ∀ (γ : E0), γ < o Y → ∃ k : Nat, γ < o (expWorm Y k) := by
  intro h
  induction h with
  | zero =>
    intro Y hm hY _ _
    obtain ⟨hne, hlast⟩ := isStripped_iff.mp hY
    obtain ⟨init, hYeq, _⟩ := snoc_decomp Y hne
    let c := lastVal Y
    have hc : lastVal Y = c := rfl
    rw [hc] at hYeq hlast
    have hmem : c ∈ Y := by rw [hYeq]; exact List.mem_append_right init (.head [])
    have := mem_le_maxLetter hmem
    omega
  | succ h ih =>
    intro Y hm hY γ hγ
    -- Reduce to zero-free stripped `A`:
    suffices hzf_case : ∀ (A : Worm), maxLetter A ≤ h + 1 → isZeroFree A = true →
        isStripped A = true → ∀ (δ : E0), δ < o A → ∃ k : Nat, δ < o (expWorm A k) by
      rcases zero_decomp Y with hY_zf | ⟨P0, A, hA_zf, rfl⟩
      · exact hzf_case Y hm hY_zf hY γ hγ
      · obtain ⟨_, hlastY⟩ := isStripped_iff.mp hY
        have hAne : A ≠ [] := by
          intro hnil; subst hnil
          have h0 : lastVal (P0 ++ [0]) = 0 := lastVal_append_nonempty P0 [0] (cons_ne_nil_worm 0 [])
          simp only [List.append_nil] at hlastY
          omega
        have hA_strip : isStripped A = true := by
          rw [isStripped_iff]
          exact ⟨hAne, by rwa [lastVal_append_nonempty (P0 ++ [0]) A hAne] at hlastY⟩
        have hmA : maxLetter A ≤ h + 1 := by
          have hAmem : A ∈ blocks (P0 ++ [0] ++ A) := by
            rw [blocks_append_zero, blocks_of_isZeroFree hA_zf]
            exact List.mem_append_right _ (.head [])
          exact Nat.le_trans (blocks_maxLetter_le _ hAmem) hm
        obtain ⟨hoA, hordA, _⟩ := o_and_ord_of_isZeroFree hAne hA_zf
        rw [o_append_zero, hordA, ← hoA] at hγ
        rcases lt_or_ge γ (o P0) with hltP | hgeP
        · refine ⟨0, ?_⟩
          rw [expWorm_prefix_intact P0 hA_strip 0, o_append_zero]
          exact lt_of_lt_of_le hltP (le_add_right _ _)
        · obtain ⟨δ, rfl⟩ := exists_add_of_le hgeP
          have hδ_lt : δ < o A := by
            rcases lt_or_ge δ (o A) with hlt | hge
            · exact hlt
            · exact absurd (add_le_add_left hge (o P0)) (not_le_of_gt hγ)
          obtain ⟨k, hk⟩ := hzf_case A hmA hA_zf hA_strip δ hδ_lt
          refine ⟨k, ?_⟩
          rw [expWorm_prefix_intact P0 hA_strip k, o_append_zero]
          exact add_lt_add_left (lt_of_lt_of_le hk (o_le_ord _)) (o P0)
    -- Zero-free stripped `A`:
    intro A hmA hA_zf hA_strip δ hδ
    obtain ⟨hAne, hAlast⟩ := isStripped_iff.mp hA_strip
    rcases Nat.lt_or_ge (lastVal A) 2 with hc1 | hc2
    · -- `lastVal A = 1`: `A = D ++ [1]`
      have hc_eq : lastVal A = 1 := by omega
      obtain ⟨D, hAeq, _⟩ := snoc_decomp A hAne
      rw [hc_eq] at hAeq
      have hD_zf : isZeroFree D = true := by
        rw [hAeq, isZeroFree_append] at hA_zf
        exact (Bool.and_eq_true _ _).mp hA_zf |>.1
      have hexp_eq : ∀ k, expWorm A k = repeatWorm (D ++ [0]) (k + 1) := by
        intro k; rw [hAeq]; unfold expWorm
        rw [B_append_one hD_zf, wormPred_append_nonempty D [1] (cons_ne_nil_worm 1 []),
            wormPred_singleton]
        rfl
      cases D with
      | nil =>
        rw [hAeq, List.nil_append, o_singleton 1] at hδ
        obtain ⟨m, rfl⟩ := lt_omega_eq_ofNat hδ
        refine ⟨m, ?_⟩
        rw [hexp_eq m]
        have hrep0 : ∀ k, repeatWorm [0] k = List.replicate k 0 := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk => simp [repeatWorm, ihk, List.replicate_succ]
        rw [List.nil_append, hrep0 (m + 1), o_replicate_zero]
        exact ofNat_strictMono (Nat.lt_succ_self m)
      | cons d ds =>
        have hoA : o A = omegaPow (theta (d :: ds) + 1) := by
          rw [(o_and_ord_of_isZeroFree hAne hA_zf).1, hAeq]
          congr 1
          unfold theta; rw [decrWorm_append]; exact o_snoc_zero (decrWorm (d :: ds))
        rw [hoA] at hδ
        let θ1 := theta (d :: ds) + 1
        have hθ1_ne : θ1 ≠ 0 := add_one_ne_zero (theta (d :: ds))
        have hθ1_succ : θ1.isSucc = true := isSucc_add_one (theta (d :: ds))
        have hf0 : fund θ1 0 = theta (d :: ds) := fund_add_one (theta (d :: ds)) 0
        have hlim : (omegaPow θ1).isLimit = true := isLimit_omegaPow_of_ne_zero hθ1_ne
        let k := norm δ
        have hgap : δ < fund (omegaPow θ1) k := gap_lemma (omegaPow θ1) hlim hδ (Nat.le_refl k)
        rw [fund_omegaPow_of_isSucc hθ1_succ k, hf0] at hgap
        refine ⟨k, ?_⟩
        rw [hexp_eq k]
        exact lt_of_lt_of_le hgap (repeatOmegaE0_le_o_repeatWorm hD_zf k)
    · -- `lastVal A ≥ 2`:
      have hdec_strip : isStripped (decrWorm A) = true := isStripped_decrWorm hAne hc2
      have hdec_m : maxLetter (decrWorm A) ≤ h := by
        have := maxLetter_decrWorm_lt hAne hA_zf; omega
      have hoA : o A = omegaPow (theta A) := (o_and_ord_of_isZeroFree hAne hA_zf).1
      rw [hoA] at hδ
      by_cases hδ0 : δ = 0
      · subst hδ0
        refine ⟨0, o_pos_of_ne_nil ?_⟩
        unfold expWorm repeatWorm
        rw [List.append_nil]
        intro hc
        have := congrArg List.length hc
        rw [wormPred_length] at this
        exact hAne (List.eq_nil_of_length_eq_zero this)
      · cases hv : δ.val with
        | zero => exact absurd (Subtype.ext hv) hδ0
        | cons ed rd =>
          have hed_cnf : RawE0.isCNF ed = true := (isCNF_tail (by rw [← hv]; exact δ.property)).1
          let g : E0 := ⟨ed, hed_cnf⟩
          have hg_lt : g < theta A := by
            have hraw : RawE0.ltb (.cons ed rd) (.cons (theta A).val .zero) = true := by
              rw [← hv]; exact hδ
            dsimp only [RawE0.ltb] at hraw
            by_cases heq : ed = (theta A).val
            · subst heq
              simp only [beq_self_eq_true, ↓reduceIte] at hraw
              cases rd <;> cases hraw
            · rw [beq_false_of_ne heq] at hraw
              exact hraw
          have hθ_lim : (theta A).isLimit = true := isLimit_o_of_isStripped hdec_strip
          have hg1_lt : g + 1 < theta A := add_ofNat_lt_of_isLimit hθ_lim hg_lt 1
          obtain ⟨k, hk⟩ := ih (decrWorm A) hdec_m hdec_strip (g + 1) hg1_lt
          obtain ⟨hexp_dec, hexp_zf⟩ := expWorm_decrWorm hA_zf hc2 k
          have hexp_ne : expWorm A k ≠ [] := by
            unfold expWorm; intro hc
            have hlen := congrArg List.length (List.append_eq_nil_iff.mp hc).1
            rw [wormPred_length] at hlen
            exact hAne (List.eq_nil_of_length_eq_zero hlen)
          refine ⟨k, ?_⟩
          rw [(o_and_ord_of_isZeroFree hexp_ne hexp_zf).1]
          have hδ_lt_g1 : δ < omegaPow (g + 1) := by
            change RawE0.ltb δ.val (.cons (g + 1).val .zero) = true
            rw [hv]
            dsimp only [RawE0.ltb]
            have hlt_gg1 : g < g + 1 := lt_add_of_pos_right g (omegaPow_pos 0)
            have hne_gg1 : ed ≠ (g + 1).val := fun hc => ne_of_lt hlt_gg1 (Subtype.ext hc)
            rw [beq_false_of_ne hne_gg1]
            exact hlt_gg1
          have hω_lt : omegaPow (g + 1) < omegaPow (theta (expWorm A k)) := by
            apply omegaPow_strictMono
            unfold theta
            rwa [hexp_dec]
          exact lt_trans hδ_lt_g1 hω_lt

theorem exists_expWorm_gt {Y : Worm} (hY : isStripped Y = true) {γ : E0} (hγ : γ < o Y) :
    ∃ k : Nat, γ < o (expWorm Y k) :=
  exists_expWorm_gt_aux (maxLetter Y) Y (Nat.le_refl _) hY γ hγ

/-! ## 7. Lemma 6.11 and Proposition 6.12 (Candidates Are Size-Greedy) -/

theorem repeatWorm_snoc (L : Worm) : (k : Nat) →
    repeatWorm L (k + 1) = repeatWorm L k ++ L
  | 0 => by simp [repeatWorm]
  | k + 1 => by
    calc repeatWorm L (k + 2)
      _ = L ++ repeatWorm L (k + 1) := rfl
      _ = L ++ (repeatWorm L k ++ L) := by rw [repeatWorm_snoc L k]
      _ = (L ++ repeatWorm L k) ++ L := (List.append_assoc _ _ _).symm
      _ = repeatWorm L (k + 1) ++ L := rfl

theorem o_expWorm_mono {Y : Worm} (_hne : Y ≠ []) {k1 k2 : Nat} (hle : k1 ≤ k2) :
    o (expWorm Y k1) ≤ o (expWorm Y k2) := by
  induction hle with
  | refl => exact le_refl _
  | @step m _ ih =>
    have hstep : expWorm Y (m + 1) = expWorm Y m ++ B Y := by
      unfold expWorm
      rw [repeatWorm_snoc, List.append_assoc]
    rw [hstep]
    exact le_trans ih (o_le_of_prefix _ _)

theorem take_eq_of_getD_eq : (i : Nat) → (U V : Worm) →
    i ≤ U.length → i ≤ V.length →
    (∀ j < i, U.getD j 0 = V.getD j 0) →
    U.take i = V.take i
  | 0, _, _, _, _, _ => rfl
  | i + 1, [], _, hu, _, _ => nomatch hu
  | i + 1, _ :: _, [], _, hv, _ => nomatch hv
  | i + 1, u :: us, v :: vs, hu, hv, h => by
    have h0 : u = v := h 0 (Nat.succ_pos _)
    subst h0
    simp only [List.take_succ_cons]
    congr 1
    exact take_eq_of_getD_eq i us vs (Nat.le_of_succ_le_succ hu) (Nat.le_of_succ_le_succ hv)
      (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))

/-- **Lemma 6.11**: Every NF continuation `wormPred Y ++ Z` of an NF stripped worm `Y` satisfies `Z ≤_{lex} B(Y)^∞`. -/
theorem le_lex_periodic_of_isNF {Y Z : Worm}
    (hY_nf : isNF Y = true) (hY_strip : isStripped Y = true)
    (hYZ_nf : isNF (wormPred Y ++ Z) = true) :
    ∀ i < Z.length,
      (∀ j < i, Z.getD j 0 = periodic (B Y) j) →
      Z.getD i 0 ≤ periodic (B Y) i := by
  intro i hi hmatch
  suffices hnot_gt : ¬ (periodic (B Y) i < Z.getD i 0) by omega
  intro hgt
  obtain ⟨hne, hlast⟩ := isStripped_iff.mp hY_strip
  have hBne : B Y ≠ [] := B_ne_nil hne
  have hBlen : 1 ≤ (B Y).length := by cases h : B Y with | nil => exact absurd h hBne | cons _ _ => simp
  let V := wormPred Y ++ Z.take (i + 1)
  have hV_nf : isNF V = true := by
    have hsplit : wormPred Y ++ Z = V ++ Z.drop (i + 1) := by
      unfold V; rw [List.append_assoc, List.take_append_drop]
    rw [hsplit] at hYZ_nf
    exact isNF_prefix _ hYZ_nf
  -- Show `V <_{lex} Y`, hence `o V < o Y`:
  have hVY_lex : wormLtLex V Y = true := by
    obtain ⟨init, hYeq, hWPeq⟩ := snoc_decomp Y hne
    let c := lastVal Y
    have hc : lastVal Y = c := rfl
    rw [hc] at hYeq hWPeq hlast
    apply wormLtLex_decomp.mpr
    refine .inr ⟨init, Z.take (i + 1), [], c - 1, c, by omega, ?_, ?_⟩
    · unfold V; rw [hWPeq]
    · rw [hYeq, List.append_nil]
  have hoV_lt : o V < o Y := (wormLtLex_iff_o_lt hV_nf hY_nf).mp hVY_lex
  obtain ⟨k0, hk0⟩ := exists_expWorm_gt hY_strip hoV_lt
  let k := Nat.max k0 (i + 1)
  have hoV_lt_k : o V < o (expWorm Y k) :=
    lt_of_lt_of_le hk0 (o_expWorm_mono hne (Nat.le_max_left k0 (i + 1)))
  -- On the other hand, `expWorm Y k <_{lex} V`!
  let R := repeatWorm (B Y) k
  have hR_len : i + 1 ≤ R.length := by
    unfold R; rw [repeatWorm_length]
    have h1 : i + 1 ≤ k := Nat.le_max_right k0 (i + 1)
    have h2 : k * 1 ≤ k * (B Y).length := Nat.mul_le_mul_left k hBlen
    omega
  have htake_eq : R.take i = Z.take i := by
    apply take_eq_of_getD_eq i R Z (by omega) (by omega)
    intro j hj
    have hjl : j < (repeatWorm (B Y) k).length := by dsimp only [R] at hR_len; omega
    rw [← periodic_matches_repeatWorm (B Y) hBne k j hjl, hmatch j hj]
  let Rd := R.drop (i + 1)
  have hR_split : R = Z.take i ++ [periodic (B Y) i] ++ Rd := by
    have h1 : R = R.take (i + 1) ++ Rd := (List.take_append_drop (i + 1) R).symm
    have h2 : R.take (i + 1) = R.take i ++ [R.getD i 0] := take_succ_eq_snoc R (by omega)
    have hil : i < (repeatWorm (B Y) k).length := by dsimp only [R] at hR_len; omega
    rw [h2, htake_eq, ← periodic_matches_repeatWorm (B Y) hBne k i hil] at h1
    exact h1
  have hV_split : V = wormPred Y ++ Z.take i ++ [Z.getD i 0] ++ [] := by
    unfold V
    rw [take_succ_eq_snoc Z hi, ← List.append_assoc, List.append_nil]
  have hexp_lex : wormLtLex (expWorm Y k) V = true := by
    apply wormLtLex_decomp.mpr
    refine .inr ⟨wormPred Y ++ Z.take i, Rd, [], periodic (B Y) i, Z.getD i 0, hgt, ?_, hV_split⟩
    unfold expWorm
    change wormPred Y ++ R = _
    rw [hR_split]; simp [List.append_assoc]
  have hexp_nf : isNF (expWorm Y k) = true := isNF_expWorm hY_nf hY_strip k
  have hexp_lt_V : o (expWorm Y k) < o V := (wormLtLex_iff_o_lt hexp_nf hV_nf).mp hexp_lex
  exact absurd (lt_trans hoV_lt_k hexp_lt_V) (lt_irrefl _)

/-- Stream greedy lemma: any `Z` with `wormSize Z ≤ n + 1` and `Z ≤_{lex} f` satisfies `Z ≤_{lex} truncStream f idx n`. -/
theorem truncStream_greedy (f : Nat → Nat) :
    (Z : Worm) → (idx n : Nat) →
    wormSize Z ≤ n + 1 →
    (∀ i < Z.length, (∀ j < i, Z.getD j 0 = f (idx + j)) → Z.getD i 0 ≤ f (idx + i)) →
    wormLeLex Z (truncStream f idx n) = true
  | [], idx, n, _, _ => by
    unfold wormLeLex
    cases h : truncStream f idx n with
    | nil => simp
    | cons _ _ => simp [wormLtLex]
  | z :: zs, idx, n, hsize, hlex => by
    have hz_le_f : z ≤ f idx := by
      have := hlex 0 (Nat.succ_pos _) (fun _ hj => nomatch hj)
      simpa using this
    simp only [wormSize_cons] at hsize
    rw [truncStream]
    by_cases hnf : n ≤ f idx
    · rw [if_pos hnf]
      rcases Nat.lt_or_eq_of_le (by omega : z ≤ n) with hlt | rfl
      · unfold wormLeLex
        rw [Bool.or_eq_true]; right
        dsimp only [wormLtLex]; rw [if_pos hlt]
      · have hzs0 : wormSize zs = 0 := by omega
        have hzs_nil : zs = [] := (wormSize_eq_zero_iff zs).mp hzs0
        subst hzs_nil
        unfold wormLeLex; simp
    · rw [if_neg hnf]
      rcases Nat.lt_or_eq_of_le hz_le_f with hlt | heq
      · unfold wormLeLex
        rw [Bool.or_eq_true]; right
        dsimp only [wormLtLex]; rw [if_pos hlt]
      · subst heq
        have hcons_eq : f idx :: truncStream f (idx + 1) (n - (f idx + 1)) =
                        [f idx] ++ truncStream f (idx + 1) (n - (f idx + 1)) := rfl
        have hZ_eq : f idx :: zs = [f idx] ++ zs := rfl
        rw [hZ_eq, hcons_eq, wormLeLex_append_left]
        apply truncStream_greedy f zs (idx + 1) (n - (f idx + 1)) (by omega)
        intro i' hi' hmatch'
        have hstep := hlex (i' + 1) (Nat.succ_lt_succ hi') (by
          intro j hj
          cases j with
          | zero => simp
          | succ j' =>
            have h1 := hmatch' j' (Nat.lt_of_succ_lt_succ hj)
            have hidx : idx + (j' + 1) = idx + 1 + j' := by omega
            simpa [hidx] using h1)
        have hidx : idx + (i' + 1) = idx + 1 + i' := by omega
        simpa [hidx] using hstep

theorem wormLtLex_snoc_split : (init X : Worm) → {c : Nat} → 1 ≤ c →
    wormLtLex X (init ++ [c]) = true →
    wormLtLex X (init ++ [c - 1]) = true ∨ ∃ Z : Worm, X = (init ++ [c - 1]) ++ Z
  | [], [], c, _, _ => .inl rfl
  | [], x :: xs, c, hc, hlt => by
    simp only [List.nil_append] at hlt ⊢
    dsimp only [wormLtLex] at hlt
    by_cases hxc : x < c
    · rcases Nat.lt_or_eq_of_le (by omega : x ≤ c - 1) with hx_lt | rfl
      · left; dsimp only [wormLtLex]; rw [if_pos hx_lt]
      · exact .inr ⟨xs, rfl⟩
    · rw [if_neg hxc] at hlt
      by_cases hcx : c < x
      · rw [if_pos hcx] at hlt; cases hlt
      · rw [if_neg hcx] at hlt; cases xs <;> cases hlt
  | y :: ys, [], _, _, _ => .inl rfl
  | y :: ys, x :: xs, c, hc, hlt => by
    simp only [List.cons_append] at hlt ⊢
    dsimp only [wormLtLex] at hlt
    by_cases hxy : x < y
    · left; dsimp only [wormLtLex]; rw [if_pos hxy]
    · rw [if_neg hxy] at hlt
      by_cases hyx : y < x
      · rw [if_pos hyx] at hlt; cases hlt
      · have heq : x = y := by omega
        subst heq
        rw [if_neg hyx] at hlt
        rcases wormLtLex_snoc_split ys xs hc hlt with hlt' | ⟨Z, rfl⟩
        · left; dsimp only [wormLtLex]; rw [if_neg hyx, if_neg hyx]; exact hlt'
        · exact .inr ⟨Z, rfl⟩

/-- **Proposition 6.12 (`cand_size_greedy`)**: On NF stripped worms, `cand Y n` achieves the maximum
    ordinal `< o Y` among all ordinals of worm norm `≤ wormSize Y + n`. -/
theorem cand_size_greedy {Y : Worm} (hY_nf : isNF Y = true) (hY_strip : isStripped Y = true)
    (n : Nat) {β : E0} (hβ_lt : β < o Y) (hβ_norm : wormNorm β ≤ wormSize Y + n) :
    β ≤ o (cand Y n) := by
  let X := canonWorm β
  have hX_nf : isNF X = true := isNF_canonWorm β
  have hX_o : o X = β := o_canonWorm β
  have hX_size : wormSize X ≤ wormSize Y + n := hβ_norm
  have hC_nf : isNF (cand Y n) = true := isNF_cand hY_nf hY_strip n
  rw [← hX_o, ← wormLeLex_iff_o_le hX_nf hC_nf]
  have hXY_lex : wormLtLex X Y = true := (wormLtLex_iff_o_lt hX_nf hY_nf).mpr (by rwa [hX_o])
  obtain ⟨hne, hlast⟩ := isStripped_iff.mp hY_strip
  obtain ⟨init, hYeq, hWPeq⟩ := snoc_decomp Y hne
  let c := lastVal Y
  have hc : lastVal Y = c := rfl
  rw [hc] at hYeq hWPeq hlast
  rw [hYeq] at hXY_lex
  rcases wormLtLex_snoc_split init X hlast hXY_lex with hlt_wp | ⟨Z, hXZ⟩
  · rw [← hWPeq] at hlt_wp
    unfold wormLeLex
    rw [Bool.or_eq_true]; right
    exact wormLtLex_extend_right hlt_wp (truncStream (periodic (B Y)) 0 n)
  · rw [← hWPeq] at hXZ
    have hZ_size : wormSize Z ≤ n + 1 := by
      rw [hXZ, wormSize_append] at hX_size
      have hwp_sz := wormSize_wormPred hY_strip
      omega
    have hXZ_nf : isNF (wormPred Y ++ Z) = true := by rwa [← hXZ]
    have hZ_per := le_lex_periodic_of_isNF hY_nf hY_strip hXZ_nf
    have hZ_le := truncStream_greedy (periodic (B Y)) Z 0 n hZ_size (by
      intro i hi hmatch
      simpa using hZ_per i hi (by simpa using hmatch))
    unfold cand
    rwa [hXZ, wormLeLex_append_left]

/-- Worm-level corollary of Proposition 6.12: for any worm `X` (NF or not!) with `o X < o Y` and
    `wormSize X ≤ wormSize Y + n`, `o X ≤ o (cand Y n)`. -/
theorem cand_size_greedy_worm {Y X : Worm} (hY_nf : isNF Y = true) (hY_strip : isStripped Y = true)
    (n : Nat) (hX_lt : o X < o Y) (hX_size : wormSize X ≤ wormSize Y + n) :
    o X ≤ o (cand Y n) :=
  cand_size_greedy hY_nf hY_strip n hX_lt (Nat.le_trans (wormNorm_o_le X) hX_size)

/-! ## 8. Padded-Trajectory & `[1, 0]`-Prefix Helpers (for `M_51 .. M_30`) -/

/-- Lemma 3.2 specialized to the `[1, 0]` tape header: `drop 2 (cand ([1, 0] ++ Y) m) = cand Y m`
    for every stripped worm `Y` and `m : Nat`. -/
theorem drop_two_cand_one_zero {Y : Worm} (hY : isStripped Y = true) (m : Nat) :
    (cand ([1, 0] ++ Y) m).drop 2 = cand Y m := by
  have heq : [1, 0] ++ Y = [1] ++ [0] ++ Y := rfl
  rw [heq, cand_prefix_intact [1] hY m]
  rfl

/-- Appending `p` trailing zeros leaves `(splitTrailingZeros V).1` unchanged and adds `p` to `.2`. -/
theorem splitTrailingZeros_append_replicate (V : Worm) (p : Nat) :
    splitTrailingZeros (V ++ List.replicate p 0) =
    ((splitTrailingZeros V).1, (splitTrailingZeros V).2 + p) := by
  have hspec := splitTrailingZeros_spec V
  rcases hsp : splitTrailingZeros V with ⟨Y, q⟩
  rw [hsp] at hspec
  rcases hspec.2 with ⟨rfl, _, _⟩ | ⟨hstrip, _⟩
  · have hrep_add : ∀ a b, List.replicate a 0 ++ List.replicate b 0 = List.replicate (a + b) 0 := by
      intro a b; induction a with
      | zero => simp
      | succ a iha => simp [List.replicate_succ, iha, Nat.succ_add]
    rw [hspec.1, List.nil_append, hrep_add q p, splitTrailingZeros_allZero]
  · have hrep_add : ∀ a b, List.replicate a 0 ++ List.replicate b 0 = List.replicate (a + b) 0 := by
      intro a b; induction a with
      | zero => simp
      | succ a iha => simp [List.replicate_succ, iha, Nat.succ_add]
    rw [hspec.1, List.append_assoc, hrep_add q p, splitTrailingZeros_stripped hstrip]

theorem ord_stripped_le (W : Worm) : ord (splitTrailingZeros W).1 ≤ ord W := by
  have hspec := (splitTrailingZeros_spec W).1
  conv => rhs; rw [hspec]
  rw [ord_append_replicate_zero]
  exact le_add_right _ _

theorem o_stripped_le (W : Worm) : o (splitTrailingZeros W).1 ≤ o W := by
  have hspec := (splitTrailingZeros_spec W).1
  conv => rhs; rw [hspec]
  rw [o_append_replicate_zero]
  exact le_add_right _ _

/-- Stripped rank strictly drops across any padded candidate step `cand Y m ++ 0^p`! -/
theorem ord_stripped_cand_lt {Y : Worm} (hY : isStripped Y = true) (m p : Nat) :
    ord (splitTrailingZeros (cand Y m ++ List.replicate p 0)).1 < ord Y := by
  rw [splitTrailingZeros_append_replicate]
  exact lt_of_le_of_lt (ord_stripped_le (cand Y m)) (ord_cand_lt hY m)

theorem o_stripped_cand_lt {Y : Worm} (hY : isStripped Y = true) (m p : Nat) :
    o (splitTrailingZeros (cand Y m ++ List.replicate p 0)).1 < o Y := by
  rw [splitTrailingZeros_append_replicate]
  exact lt_of_le_of_lt (o_stripped_le (cand Y m)) (o_cand_lt hY m)

end BeeperPA.Worm
