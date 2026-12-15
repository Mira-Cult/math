import BuchholzOrdinals.ProofTheory.InfProof

/-!
# Cut-Elimination (`§4.5`), Collapsing (`§4.6`), & Positive Substitution (`§4.12`)

Proves the three pillars of Buchholz's (1987) ordinal analysis of `ID_ω`:
1. **Cut-Elimination (`§4.5`)**:
   - `reduce_atomP`: eliminates cuts on `.atomP` in height `a ++ b` with zero new cuts and zero
     unfolding (because `.atomP false S e` is never principal except in `axAtom`).
   - `reduce_all0` and `reduce_all1`: asymmetric quantifier reductions in height `a ++ b`.
   - `lower_once` and `cut_elim`: lowers cut-rank `r → 0` at cost `a ↦ iterDOm r a` (preserving
     small `N`-cuts `cutN`).
2. **Collapsing Theorem (`§4.6`, `collapse_infProof`)**:
   For any `j : Nat` and `Γ ⊆ Pos_j`, collapses `InfProof 0 a K Γ` into `CFProof j (dNat (2 * j) a) K Γ`.
3. **Positive Operator Substitution (`§4.12`, `substPos_cfProof`)**:
   Transforms any `CFProof (stg S) z K' Σ` (`Σ ⊆ Pos_{stg S}`) into
   `InfProof r (A ++ z) K' (Σ.map (substPosP S G) ++ Γ_ctx)` whenever `G` is progressive for `S` at `A`.
-/
set_option autoImplicit false

namespace BuchholzOrdinals.ProofTheory

open PALogic.Spec
open L2Logic
open BuchholzOrdinals
open BuchholzOrdinals.Ordinal

/-! ## 1. Context & Prefix Helpers for Reduction Lemmas (`§4.5`) -/

private theorem subCtx_insert_second (P Q : InfForm) (Γ : List InfForm) :
    SubCtx (P :: Γ) (P :: Q :: Γ) := by
  intro X hX
  rcases List.mem_cons.mp hX with rfl | hxg
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxg)

private theorem subCtx_insert_second2 (P Q1 Q2 : InfForm) (Γ : List InfForm) :
    SubCtx (P :: Γ) (P :: Q1 :: Q2 :: Γ) := by
  intro X hX
  rcases List.mem_cons.mp hX with rfl | hxg
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxg))

private theorem subCtx_omega_maj_red (P : InfForm) (Ξ_front : List InfForm) {Δ Γ : List InfForm}
    (hsub : SubCtx Δ (P :: Γ)) : SubCtx (Ξ_front ++ Δ) (P :: (Ξ_front ++ Γ)) := by
  intro X hX
  rcases List.mem_append.mp hX with hl | hr
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ hl)
  · rcases List.mem_cons.mp (hsub _ hr) with rfl | hg
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hg)

private theorem subCtx_omega_min_red (P : InfForm) (Ξ_back : List InfForm) {Δ Γ : List InfForm}
    (hsub : SubCtx Δ (P :: Γ)) : SubCtx (Δ ++ Ξ_back) (P :: (Γ ++ Ξ_back)) := by
  intro X hX
  rcases List.mem_append.mp hX with hl | hr
  · rcases List.mem_cons.mp (hsub _ hl) with rfl | hg
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hg)
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ hr)

private theorem seqK_red_le [HydraRule] {K : Nat} {P : InfForm} (hP : IsNonNegGuard P)
    {Δ Γ : List InfForm} (hsub : SubCtx Δ (P :: Γ)) :
    seqK K Δ ≤ seqK K Γ := by
  calc seqK K Δ
    _ ≤ seqK K (P :: Γ) := seqK_mono (Nat.le_refl K) hsub
    _ = seqK K Γ := seqK_cons_nonNegGuard K hP Γ

private theorem leK_prefix_add1 [HydraRule] (rules : OrdRules) {k1 k2 : Nat} (hk : k1 ≤ k2)
    (a : OT) {b0 b : OT} (h : LeK k1 (b0 ++ oneOT) b) :
    LeK k2 ((a ++ b0) ++ oneOT) (a ++ b) := by
  rw [List.append_assoc]
  exact rules.leK_mono_k hk (rules.leK_add_left a h)

private theorem leK_prefix_add2 [HydraRule] (rules : OrdRules) {k1 k2 : Nat} (hk : k1 ≤ k2)
    (a : OT) {b0 b : OT} (h : LeK k1 (b0 ++ twoOT) b) :
    LeK k2 ((a ++ b0) ++ twoOT) (a ++ b) := by
  rw [List.append_assoc]
  exact rules.leK_mono_k hk (rules.leK_add_left a h)

/-! ## 2. `P`-Atom Reduction (`reduce_atomP`) and Quantifier Reductions (`reduce_all0`, `reduce_all1`) -/

/-- Buchholz Lemma 4.5(a): cuts on `.atomP` reduce in height `a ++ b` with zero new cuts! -/
theorem reduce_atomP [HydraRule] (rules : OrdRules) {r : Nat} {a b : OT} {K : Nat}
    {S : SetCode} {e : Elem} {Δ Γ : List InfForm}
    (hd2 : InfProof r b K Δ)
    (hd1 : InfProof r a K (.atomP true S e :: Γ))
    (hsub : SubCtx Δ (.atomP false S e :: Γ)) :
    InfProof r (a ++ b) K Γ := by
  have hP : IsNonNegGuard (.atomP false S e) := trivial
  have ha_om : HasOmega a := hasOmega_infProof rules hd1
  induction hd2 generalizing Γ with
  | axLit hb hm =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .axLit (hasOmega_append_left _ ha_om) hmg
  | @axAtom b0 _ S' e' _ hb hp hn =>
    rcases List.mem_cons.mp (hsub _ hp) with hbad | hpg
    · cases hbad
    · rcases List.mem_cons.mp (hsub _ hn) with heq | hng
      · injection heq with _ hS he; subst hS; subst he
        have hd1_g : InfProof r a _ Γ := weaken_ctx rules hd1 (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hx
          · exact hpg
          · exact hx)
        exact .sub (.lt (rules.ltK_append_nonempty a (hasOmega_nonempty hb))) hd1_g
      · exact .axAtom (hasOmega_append_left _ ha_om) hpg hng
  | axN0 _ hm =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .axN0 (hasOmega_append_left _ ha_om) hmg
  | axN _ hp hn =>
    rcases List.mem_cons.mp (hsub _ hp) with hbad | hpg
    · cases hbad
    · rcases List.mem_cons.mp (hsub _ hn) with hbad | hng
      · cases hbad
      · exact .axN (hasOmega_append_left _ ha_om) hpg hng
  | stepN hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .stepN hmg (leK_prefix_add2 rules (seqK_red_le hP hsub) a hle)
        (ih (weaken_ctx rules hd1 (subCtx_insert_second _ _ Γ))
          (subCtx_swap_head (.atomP false S e) _ hsub))
  | stepP hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .stepP hmg (leK_prefix_add2 rules (seqK_red_le hP hsub) a hle)
        (ih (weaken_ctx rules hd1 (subCtx_insert_second _ _ Γ))
          (subCtx_swap_head (.atomP false S e) _ hsub))
  | @and _ _ _ _ _ A' B' _ hm hb hle1 hle2 hle _ _ ih1 ih2 =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .and hmg (hasOmega_append_left _ ha_om)
        (rules.leK_mono_k (seqK_red_le hP (subCtx_swap_head (.atomP false S e) A' hsub))
          (rules.leK_add_left a hle1))
        (rules.leK_mono_k (seqK_red_le hP (subCtx_swap_head (.atomP false S e) B' hsub))
          (rules.leK_add_left a hle2))
        (leK_prefix_add1 rules (seqK_red_le hP hsub) a hle)
        (ih1 (weaken_ctx rules hd1 (subCtx_insert_second _ A' Γ))
          (subCtx_swap_head (.atomP false S e) A' hsub))
        (ih2 (weaken_ctx rules hd1 (subCtx_insert_second _ B' Γ))
          (subCtx_swap_head (.atomP false S e) B' hsub))
  | @or _ _ _ A' B' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .or hmg (leK_prefix_add1 rules (seqK_red_le hP hsub) a hle)
        (ih (weaken_ctx rules hd1 (subCtx_insert_second2 _ A' B' Γ))
          (subCtx_swap_head2 (.atomP false S e) A' B' hsub))
  | @all0 _ _ _ f' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .all0 hmg
        (fun n => leK_prefix_add1 rules
          (seqK_red_le hP (subCtx_swap_head (.atomP false S e) (f' n) hsub)) a (hle n))
        (fun n => ih n (weaken_ctx rules hd1 (subCtx_insert_second _ (f' n) Γ))
          (subCtx_swap_head (.atomP false S e) (f' n) hsub))
  | @ex0 _ _ _ _ f' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .ex0 hmg (leK_prefix_add1 rules (seqK_red_le hP hsub) a hle)
        (ih (weaken_ctx rules hd1 (subCtx_insert_second _ (f' _) Γ))
          (subCtx_swap_head (.atomP false S e) (f' _) hsub))
  | @all1 _ _ _ F' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .all1 hmg
        (fun S' => leK_prefix_add1 rules
          (seqK_red_le hP (subCtx_swap_head (.atomP false S e) (F' S') hsub)) a (hle S'))
        (fun S' => ih S' (weaken_ctx rules hd1 (subCtx_insert_second _ (F' S') Γ))
          (subCtx_swap_head (.atomP false S e) (F' S') hsub))
  | @ex1 _ _ _ _ F' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .ex1 hmg (leK_prefix_add1 rules (seqK_red_le hP hsub) a hle)
        (ih (weaken_ctx rules hd1 (subCtx_insert_second _ (F' _) Γ))
          (subCtx_swap_head (.atomP false S e) (F' _) hsub))
  | cutN hb hle1 hle2 hle _ _ ih1 ih2 =>
    exact .cutN (hasOmega_append_left _ ha_om)
      (rules.leK_mono_k (seqK_red_le hP hsub) (rules.leK_add_left a hle1))
      (rules.leK_mono_k (seqK_red_le hP (subCtx_swap_head (.atomP false S e) _ hsub))
        (rules.leK_add_left a hle2))
      (leK_prefix_add1 rules (seqK_red_le hP hsub) a hle)
      (ih1 (weaken_ctx rules hd1 (subCtx_insert_second _ _ Γ))
        (subCtx_swap_head (.atomP false S e) _ hsub))
      (ih2 (weaken_ctx rules hd1 (subCtx_insert_second _ _ Γ))
        (subCtx_swap_head (.atomP false S e) _ hsub))
  | @cut _ _ _ _ _ _ C _ hr' hrl hb hle1 hle2 hle _ _ ih1 ih2 =>
    exact .cut hr' hrl (hasOmega_append_left _ ha_om)
      (rules.leK_mono_k (seqK_red_le hP (subCtx_swap_head (.atomP false S e) C hsub))
        (rules.leK_add_left a hle1))
      (rules.leK_mono_k (seqK_red_le hP (subCtx_swap_head (.atomP false S e) C.neg hsub))
        (rules.leK_add_left a hle2))
      (leK_prefix_add1 rules (seqK_red_le hP hsub) a hle)
      (ih1 (weaken_ctx rules hd1 (subCtx_insert_second _ C Γ))
        (subCtx_swap_head (.atomP false S e) C hsub))
      (ih2 (weaken_ctx rules hd1 (subCtx_insert_second _ C.neg Γ))
        (subCtx_swap_head (.atomP false S e) C.neg hsub))
  | sub hle _ ih =>
    exact .sub (rules.leK_mono_k (seqK_red_le hP hsub) (rules.leK_add_left a hle)) (ih hd1 hsub)
  | @omegaRule b0 K0 i hip Δ_om _ hdom hOm hΔ _ _ ih_maj ih_min =>
    have hb0_ne : b0 ≠ [] := otDom_nonempty_of_typed hdom
    have hdom' : otDom (a ++ b0) = .typed (2 * i) := by
      rw [otDom_append_nonempty a hb0_ne]; exact hdom
    have hOm' : HasOmega (subTypedOT [] (a ++ b0)) := by
      rw [subTypedOT_append_nonempty [] a hb0_ne]
      exact hasOmega_append_left _ ha_om
    refine .omegaRule hip hdom' hOm' hΔ ?_ ?_
    · rw [subTypedOT_append_nonempty [] a hb0_ne]
      refine ih_maj (weaken_ctx rules hd1 ?_) (subCtx_omega_maj_red (.atomP false S e) Δ_om hsub)
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hg
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ hg)
    · intro z Ξ K' hK' hIn hOz hΞ hcf
      rw [subTypedOT_append_nonempty z a hb0_ne]
      refine ih_min z Ξ K' hK' hIn hOz hΞ hcf
        (weaken_infProof rules hd1 (Nat.le_refl r) hK' ?_)
        (subCtx_omega_min_red (.atomP false S e) Ξ hsub)
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hg
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hg)

theorem reduce_all0 [HydraRule] (rules : OrdRules) {r r0 : Nat} {a b : OT} {K : Nat}
    {f : Nat → InfForm} {Δ Γ : List InfForm}
    (hr0 : r0 < r) (hf_rank : ∀ n : Nat, RankLe r0 (f n))
    (hd2 : InfProof r b K Δ)
    (hd1 : InfProof r a K (.all0 f :: Γ))
    (hsub : SubCtx Δ ((InfForm.all0 f).neg :: Γ)) :
    InfProof r (a ++ b) K Γ := by
  have hP : IsNonNegGuard (InfForm.all0 f).neg := trivial
  have ha_om : HasOmega a := hasOmega_infProof rules hd1
  induction hd2 generalizing Γ with
  | axLit _ hm =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .axLit (hasOmega_append_left _ ha_om) hmg
  | axAtom _ hp hn =>
    rcases List.mem_cons.mp (hsub _ hp) with hbad | hpg
    · cases hbad
    · rcases List.mem_cons.mp (hsub _ hn) with hbad | hng
      · cases hbad
      · exact .axAtom (hasOmega_append_left _ ha_om) hpg hng
  | axN0 _ hm =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .axN0 (hasOmega_append_left _ ha_om) hmg
  | axN _ hp hn =>
    rcases List.mem_cons.mp (hsub _ hp) with hbad | hpg
    · cases hbad
    · rcases List.mem_cons.mp (hsub _ hn) with hbad | hng
      · cases hbad
      · exact .axN (hasOmega_append_left _ ha_om) hpg hng
  | stepN hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .stepN hmg (leK_prefix_add2 rules (seqK_red_le hP hsub) a hle)
        (ih (weaken_ctx rules hd1 (subCtx_insert_second _ _ Γ))
          (subCtx_swap_head (InfForm.all0 f).neg _ hsub))
  | stepP hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .stepP hmg (leK_prefix_add2 rules (seqK_red_le hP hsub) a hle)
        (ih (weaken_ctx rules hd1 (subCtx_insert_second _ _ Γ))
          (subCtx_swap_head (InfForm.all0 f).neg _ hsub))
  | @and _ _ _ _ _ A' B' _ hm _ hle1 hle2 hle _ _ ih1 ih2 =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .and hmg (hasOmega_append_left _ ha_om)
        (rules.leK_mono_k (seqK_red_le hP (subCtx_swap_head (InfForm.all0 f).neg A' hsub))
          (rules.leK_add_left a hle1))
        (rules.leK_mono_k (seqK_red_le hP (subCtx_swap_head (InfForm.all0 f).neg B' hsub))
          (rules.leK_add_left a hle2))
        (leK_prefix_add1 rules (seqK_red_le hP hsub) a hle)
        (ih1 (weaken_ctx rules hd1 (subCtx_insert_second _ A' Γ))
          (subCtx_swap_head (InfForm.all0 f).neg A' hsub))
        (ih2 (weaken_ctx rules hd1 (subCtx_insert_second _ B' Γ))
          (subCtx_swap_head (InfForm.all0 f).neg B' hsub))
  | @or _ _ _ A' B' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .or hmg (leK_prefix_add1 rules (seqK_red_le hP hsub) a hle)
        (ih (weaken_ctx rules hd1 (subCtx_insert_second2 _ A' B' Γ))
          (subCtx_swap_head2 (InfForm.all0 f).neg A' B' hsub))
  | @all0 _ _ _ f' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .all0 hmg
        (fun n => leK_prefix_add1 rules
          (seqK_red_le hP (subCtx_swap_head (InfForm.all0 f).neg (f' n) hsub)) a (hle n))
        (fun n => ih n (weaken_ctx rules hd1 (subCtx_insert_second _ (f' n) Γ))
          (subCtx_swap_head (InfForm.all0 f).neg (f' n) hsub))
  | @ex0 b_cur b0 K0 m g _ hm hle d_b0 ih =>
    rcases List.mem_cons.mp (hsub _ hm) with heq | hmg
    · change InfForm.ex0 g = InfForm.ex0 (fun n => (f n).neg) at heq
      injection heq with hg; subst hg
      have hb0_ne : b0 ≠ [] := hasOmega_nonempty (hasOmega_infProof rules d_b0)
      have he2 : InfProof r (a ++ b0) K0 ((f m).neg :: Γ) :=
        ih (weaken_ctx rules hd1 (subCtx_insert_second _ (f m).neg Γ))
          (subCtx_swap_head (InfForm.all0 f).neg (f m).neg hsub)
      have he1 : InfProof r a K0 (f m :: Γ) :=
        inv_all0 rules hd1 (SubCtx.refl _) m
      exact .cut hr0 (hf_rank m) (hasOmega_append_left _ ha_om)
        (.lt (rules.ltK_append_nonempty a hb0_ne))
        (.refl _)
        (leK_prefix_add1 rules (seqK_red_le hP hsub) a hle)
        he1 he2
    · exact .ex0 hmg (leK_prefix_add1 rules (seqK_red_le hP hsub) a hle)
        (ih (weaken_ctx rules hd1 (subCtx_insert_second _ (g m) Γ))
          (subCtx_swap_head (InfForm.all0 f).neg (g m) hsub))
  | @all1 _ _ _ F' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .all1 hmg
        (fun S' => leK_prefix_add1 rules
          (seqK_red_le hP (subCtx_swap_head (InfForm.all0 f).neg (F' S') hsub)) a (hle S'))
        (fun S' => ih S' (weaken_ctx rules hd1 (subCtx_insert_second _ (F' S') Γ))
          (subCtx_swap_head (InfForm.all0 f).neg (F' S') hsub))
  | @ex1 _ _ _ _ F' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .ex1 hmg (leK_prefix_add1 rules (seqK_red_le hP hsub) a hle)
        (ih (weaken_ctx rules hd1 (subCtx_insert_second _ (F' _) Γ))
          (subCtx_swap_head (InfForm.all0 f).neg (F' _) hsub))
  | cutN _ hle1 hle2 hle _ _ ih1 ih2 =>
    exact .cutN (hasOmega_append_left _ ha_om)
      (rules.leK_mono_k (seqK_red_le hP hsub) (rules.leK_add_left a hle1))
      (rules.leK_mono_k (seqK_red_le hP (subCtx_swap_head (InfForm.all0 f).neg _ hsub))
        (rules.leK_add_left a hle2))
      (leK_prefix_add1 rules (seqK_red_le hP hsub) a hle)
      (ih1 (weaken_ctx rules hd1 (subCtx_insert_second _ _ Γ))
        (subCtx_swap_head (InfForm.all0 f).neg _ hsub))
      (ih2 (weaken_ctx rules hd1 (subCtx_insert_second _ _ Γ))
        (subCtx_swap_head (InfForm.all0 f).neg _ hsub))
  | @cut _ _ _ _ _ _ C _ hr' hrl _ hle1 hle2 hle _ _ ih1 ih2 =>
    exact .cut hr' hrl (hasOmega_append_left _ ha_om)
      (rules.leK_mono_k (seqK_red_le hP (subCtx_swap_head (InfForm.all0 f).neg C hsub))
        (rules.leK_add_left a hle1))
      (rules.leK_mono_k (seqK_red_le hP (subCtx_swap_head (InfForm.all0 f).neg C.neg hsub))
        (rules.leK_add_left a hle2))
      (leK_prefix_add1 rules (seqK_red_le hP hsub) a hle)
      (ih1 (weaken_ctx rules hd1 (subCtx_insert_second _ C Γ))
        (subCtx_swap_head (InfForm.all0 f).neg C hsub))
      (ih2 (weaken_ctx rules hd1 (subCtx_insert_second _ C.neg Γ))
        (subCtx_swap_head (InfForm.all0 f).neg C.neg hsub))
  | sub hle _ ih =>
    exact .sub (rules.leK_mono_k (seqK_red_le hP hsub) (rules.leK_add_left a hle)) (ih hd1 hsub)
  | @omegaRule b0 K0 i hip Δ_om _ hdom _ hΔ _ _ ih_maj ih_min =>
    have hb0_ne : b0 ≠ [] := otDom_nonempty_of_typed hdom
    have hdom' : otDom (a ++ b0) = .typed (2 * i) := by
      rw [otDom_append_nonempty a hb0_ne]; exact hdom
    have hOm' : HasOmega (subTypedOT [] (a ++ b0)) := by
      rw [subTypedOT_append_nonempty [] a hb0_ne]
      exact hasOmega_append_left _ ha_om
    refine .omegaRule hip hdom' hOm' hΔ ?_ ?_
    · rw [subTypedOT_append_nonempty [] a hb0_ne]
      refine ih_maj (weaken_ctx rules hd1 ?_) (subCtx_omega_maj_red (InfForm.all0 f).neg Δ_om hsub)
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hg
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ hg)
    · intro z Ξ K' hK' hIn hOz hΞ hcf
      rw [subTypedOT_append_nonempty z a hb0_ne]
      refine ih_min z Ξ K' hK' hIn hOz hΞ hcf
        (weaken_infProof rules hd1 (Nat.le_refl r) hK' ?_)
        (subCtx_omega_min_red (InfForm.all0 f).neg Ξ hsub)
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hg
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hg)

theorem reduce_all1 [HydraRule] (rules : OrdRules) {r r0 : Nat} {a b : OT} {K : Nat}
    {F : SetCode → InfForm} {Δ Γ : List InfForm}
    (hr0 : r0 < r) (hF_rank : ∀ S : SetCode, RankLe r0 (F S))
    (hd2 : InfProof r b K Δ)
    (hd1 : InfProof r a K (.all1 F :: Γ))
    (hsub : SubCtx Δ ((InfForm.all1 F).neg :: Γ)) :
    InfProof r (a ++ b) K Γ := by
  have hP : IsNonNegGuard (InfForm.all1 F).neg := trivial
  have ha_om : HasOmega a := hasOmega_infProof rules hd1
  induction hd2 generalizing Γ with
  | axLit _ hm =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .axLit (hasOmega_append_left _ ha_om) hmg
  | axAtom _ hp hn =>
    rcases List.mem_cons.mp (hsub _ hp) with hbad | hpg
    · cases hbad
    · rcases List.mem_cons.mp (hsub _ hn) with hbad | hng
      · cases hbad
      · exact .axAtom (hasOmega_append_left _ ha_om) hpg hng
  | axN0 _ hm =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .axN0 (hasOmega_append_left _ ha_om) hmg
  | axN _ hp hn =>
    rcases List.mem_cons.mp (hsub _ hp) with hbad | hpg
    · cases hbad
    · rcases List.mem_cons.mp (hsub _ hn) with hbad | hng
      · cases hbad
      · exact .axN (hasOmega_append_left _ ha_om) hpg hng
  | stepN hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .stepN hmg (leK_prefix_add2 rules (seqK_red_le hP hsub) a hle)
        (ih (weaken_ctx rules hd1 (subCtx_insert_second _ _ Γ))
          (subCtx_swap_head (InfForm.all1 F).neg _ hsub))
  | stepP hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .stepP hmg (leK_prefix_add2 rules (seqK_red_le hP hsub) a hle)
        (ih (weaken_ctx rules hd1 (subCtx_insert_second _ _ Γ))
          (subCtx_swap_head (InfForm.all1 F).neg _ hsub))
  | @and _ _ _ _ _ A' B' _ hm _ hle1 hle2 hle _ _ ih1 ih2 =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .and hmg (hasOmega_append_left _ ha_om)
        (rules.leK_mono_k (seqK_red_le hP (subCtx_swap_head (InfForm.all1 F).neg A' hsub))
          (rules.leK_add_left a hle1))
        (rules.leK_mono_k (seqK_red_le hP (subCtx_swap_head (InfForm.all1 F).neg B' hsub))
          (rules.leK_add_left a hle2))
        (leK_prefix_add1 rules (seqK_red_le hP hsub) a hle)
        (ih1 (weaken_ctx rules hd1 (subCtx_insert_second _ A' Γ))
          (subCtx_swap_head (InfForm.all1 F).neg A' hsub))
        (ih2 (weaken_ctx rules hd1 (subCtx_insert_second _ B' Γ))
          (subCtx_swap_head (InfForm.all1 F).neg B' hsub))
  | @or _ _ _ A' B' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .or hmg (leK_prefix_add1 rules (seqK_red_le hP hsub) a hle)
        (ih (weaken_ctx rules hd1 (subCtx_insert_second2 _ A' B' Γ))
          (subCtx_swap_head2 (InfForm.all1 F).neg A' B' hsub))
  | @all0 _ _ _ f' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .all0 hmg
        (fun n => leK_prefix_add1 rules
          (seqK_red_le hP (subCtx_swap_head (InfForm.all1 F).neg (f' n) hsub)) a (hle n))
        (fun n => ih n (weaken_ctx rules hd1 (subCtx_insert_second _ (f' n) Γ))
          (subCtx_swap_head (InfForm.all1 F).neg (f' n) hsub))
  | @ex0 _ _ _ _ f' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .ex0 hmg (leK_prefix_add1 rules (seqK_red_le hP hsub) a hle)
        (ih (weaken_ctx rules hd1 (subCtx_insert_second _ (f' _) Γ))
          (subCtx_swap_head (InfForm.all1 F).neg (f' _) hsub))
  | @all1 _ _ _ F' _ hm hle _ ih =>
    rcases List.mem_cons.mp (hsub _ hm) with hbad | hmg
    · cases hbad
    · exact .all1 hmg
        (fun S' => leK_prefix_add1 rules
          (seqK_red_le hP (subCtx_swap_head (InfForm.all1 F).neg (F' S') hsub)) a (hle S'))
        (fun S' => ih S' (weaken_ctx rules hd1 (subCtx_insert_second _ (F' S') Γ))
          (subCtx_swap_head (InfForm.all1 F).neg (F' S') hsub))
  | @ex1 b_cur b0 K0 S0 G _ hm hle d_b0 ih =>
    rcases List.mem_cons.mp (hsub _ hm) with heq | hmg
    · change InfForm.ex1 G = InfForm.ex1 (fun S => (F S).neg) at heq
      injection heq with hG; subst hG
      have hb0_ne : b0 ≠ [] := hasOmega_nonempty (hasOmega_infProof rules d_b0)
      have he2 : InfProof r (a ++ b0) K0 ((F S0).neg :: Γ) :=
        ih (weaken_ctx rules hd1 (subCtx_insert_second _ (F S0).neg Γ))
          (subCtx_swap_head (InfForm.all1 F).neg (F S0).neg hsub)
      have he1 : InfProof r a K0 (F S0 :: Γ) :=
        inv_all1 rules hd1 (SubCtx.refl _) S0
      exact .cut hr0 (hF_rank S0) (hasOmega_append_left _ ha_om)
        (.lt (rules.ltK_append_nonempty a hb0_ne))
        (.refl _)
        (leK_prefix_add1 rules (seqK_red_le hP hsub) a hle)
        he1 he2
    · exact .ex1 hmg (leK_prefix_add1 rules (seqK_red_le hP hsub) a hle)
        (ih (weaken_ctx rules hd1 (subCtx_insert_second _ (G S0) Γ))
          (subCtx_swap_head (InfForm.all1 F).neg (G S0) hsub))
  | cutN _ hle1 hle2 hle _ _ ih1 ih2 =>
    exact .cutN (hasOmega_append_left _ ha_om)
      (rules.leK_mono_k (seqK_red_le hP hsub) (rules.leK_add_left a hle1))
      (rules.leK_mono_k (seqK_red_le hP (subCtx_swap_head (InfForm.all1 F).neg _ hsub))
        (rules.leK_add_left a hle2))
      (leK_prefix_add1 rules (seqK_red_le hP hsub) a hle)
      (ih1 (weaken_ctx rules hd1 (subCtx_insert_second _ _ Γ))
        (subCtx_swap_head (InfForm.all1 F).neg _ hsub))
      (ih2 (weaken_ctx rules hd1 (subCtx_insert_second _ _ Γ))
        (subCtx_swap_head (InfForm.all1 F).neg _ hsub))
  | @cut _ _ _ _ _ _ C _ hr' hrl _ hle1 hle2 hle _ _ ih1 ih2 =>
    exact .cut hr' hrl (hasOmega_append_left _ ha_om)
      (rules.leK_mono_k (seqK_red_le hP (subCtx_swap_head (InfForm.all1 F).neg C hsub))
        (rules.leK_add_left a hle1))
      (rules.leK_mono_k (seqK_red_le hP (subCtx_swap_head (InfForm.all1 F).neg C.neg hsub))
        (rules.leK_add_left a hle2))
      (leK_prefix_add1 rules (seqK_red_le hP hsub) a hle)
      (ih1 (weaken_ctx rules hd1 (subCtx_insert_second _ C Γ))
        (subCtx_swap_head (InfForm.all1 F).neg C hsub))
      (ih2 (weaken_ctx rules hd1 (subCtx_insert_second _ C.neg Γ))
        (subCtx_swap_head (InfForm.all1 F).neg C.neg hsub))
  | sub hle _ ih =>
    exact .sub (rules.leK_mono_k (seqK_red_le hP hsub) (rules.leK_add_left a hle)) (ih hd1 hsub)
  | @omegaRule b0 K0 i hip Δ_om _ hdom _ hΔ _ _ ih_maj ih_min =>
    have hb0_ne : b0 ≠ [] := otDom_nonempty_of_typed hdom
    have hdom' : otDom (a ++ b0) = .typed (2 * i) := by
      rw [otDom_append_nonempty a hb0_ne]; exact hdom
    have hOm' : HasOmega (subTypedOT [] (a ++ b0)) := by
      rw [subTypedOT_append_nonempty [] a hb0_ne]
      exact hasOmega_append_left _ ha_om
    refine .omegaRule hip hdom' hOm' hΔ ?_ ?_
    · rw [subTypedOT_append_nonempty [] a hb0_ne]
      refine ih_maj (weaken_ctx rules hd1 ?_) (subCtx_omega_maj_red (InfForm.all1 F).neg Δ_om hsub)
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hg
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ hg)
    · intro z Ξ K' hK' hIn hOz hΞ hcf
      rw [subTypedOT_append_nonempty z a hb0_ne]
      refine ih_min z Ξ K' hK' hIn hOz hΞ hcf
        (weaken_infProof rules hd1 (Nat.le_refl r) hK' ?_)
        (subCtx_omega_min_red (InfForm.all1 F).neg Ξ hsub)
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hg
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hg)

/-! ## 3. Cut-Rank Lowering (`lower_once`) and Full Cut-Elimination (`cut_elim`, `§4.5`) -/

private theorem leK_sub_oneOT_ce [HydraRule] (rules : OrdRules) {k : Nat} {b a : OT}
    (h : LeK k (b ++ oneOT) a) : LeK k b a :=
  .lt (rules.ltK_of_ltK_of_leK (rules.ltK_append_nonempty b (by simp [oneOT])) h)

private theorem dWrap_step1_le [HydraRule] (rules : OrdRules) {k : Nat} (hk : 2 ≤ k) (v : Label)
    {b a : OT} (hb : HasOmega b) (hle : LeK k (b ++ oneOT) a) :
    LeK k ([.D v b] ++ oneOT) [.D v a] :=
  .lt (rules.ltK_of_ltK_of_leK (dWrap_add_one_lt rules hk v hb) (rules.leK_D_mono v hle))

private theorem dWrap_step2_le [HydraRule] (rules : OrdRules) {k : Nat} (hk : 2 ≤ k) (v : Label)
    {b a : OT} (hb : HasOmega b) (hle : LeK k (b ++ twoOT) a) :
    LeK k ([.D v b] ++ twoOT) [.D v a] :=
  .lt (rules.ltK_of_ltK_of_leK (dWrap_add_two_lt rules hk v hb) (rules.leK_D_mono v hle))

/-- Lower cut-rank `r + 1 → r` at cost `a ↦ dOm a` (`D_Ω(a)`). -/
theorem lower_once [HydraRule] (rules : OrdRules) {r : Nat} {a : OT} {K : Nat} {Γ : List InfForm}
    (hd : InfProof (r + 1) a K Γ) (hK : 2 ≤ K) :
    InfProof r (dOm a) K Γ := by
  induction hd with
  | axLit _ hm => exact .axLit (hasOmega_dOm _) hm
  | axAtom _ hp hn => exact .axAtom (hasOmega_dOm _) hp hn
  | axN0 _ hm => exact .axN0 (hasOmega_dOm _) hm
  | axN _ hp hn => exact .axN (hasOmega_dOm _) hp hn
  | stepN hm hle d_b ih =>
    exact .stepN hm
      (dWrap_step2_le rules (Nat.le_trans hK (le_seqK_left _ _)) .omega
        (hasOmega_infProof rules d_b) hle)
      (ih hK)
  | stepP hm hle d_b ih =>
    exact .stepP hm
      (dWrap_step2_le rules (Nat.le_trans hK (le_seqK_left _ _)) .omega
        (hasOmega_infProof rules d_b) hle)
      (ih hK)
  | and hm hb hle1 hle2 hle _ _ ih1 ih2 =>
    exact .and hm (hasOmega_dOm _)
      (rules.leK_D_mono .omega hle1)
      (rules.leK_D_mono .omega hle2)
      (dWrap_step1_le rules (Nat.le_trans hK (le_seqK_left _ _)) .omega hb hle)
      (ih1 hK) (ih2 hK)
  | or hm hle d_b ih =>
    exact .or hm
      (dWrap_step1_le rules (Nat.le_trans hK (le_seqK_left _ _)) .omega
        (hasOmega_infProof rules d_b) hle)
      (ih hK)
  | all0 hm hle d_b ih =>
    exact .all0 hm
      (fun n => dWrap_step1_le rules (Nat.le_trans hK (le_seqK_left _ _)) .omega
        (hasOmega_infProof rules (d_b n)) (hle n))
      (fun n => ih n hK)
  | ex0 hm hle d_b ih =>
    exact .ex0 hm
      (dWrap_step1_le rules (Nat.le_trans hK (le_seqK_left _ _)) .omega
        (hasOmega_infProof rules d_b) hle)
      (ih hK)
  | all1 hm hle d_b ih =>
    exact .all1 hm
      (fun S => dWrap_step1_le rules (Nat.le_trans hK (le_seqK_left _ _)) .omega
        (hasOmega_infProof rules (d_b S)) (hle S))
      (fun S => ih S hK)
  | ex1 hm hle d_b ih =>
    exact .ex1 hm
      (dWrap_step1_le rules (Nat.le_trans hK (le_seqK_left _ _)) .omega
        (hasOmega_infProof rules d_b) hle)
      (ih hK)
  | cutN hb hle1 hle2 hle _ _ ih1 ih2 =>
    exact .cutN (hasOmega_dOm _)
      (rules.leK_D_mono .omega hle1)
      (rules.leK_D_mono .omega hle2)
      (dWrap_step1_le rules (Nat.le_trans hK (le_seqK_left _ _)) .omega hb hle)
      (ih1 hK) (ih2 hK)
  | sub hle _ ih =>
    exact .sub (rules.leK_D_mono .omega hle) (ih hK)
  | @omegaRule a0 K0 i hip Δ_om Γ0 hdom hOm hΔ _ _ ih_maj ih_min =>
    have ha0_ne : a0 ≠ [] := otDom_nonempty_of_typed hdom
    have hdom' : otDom (dOm a0) = .typed (2 * i) := otDom_dOm_typed hdom
    have hOm' : HasOmega (subTypedOT [] (dOm a0)) := by
      rw [subTypedOT_dOm [] ha0_ne]; exact hasOmega_dOm _
    refine .omegaRule hip hdom' hOm' hΔ ?_ ?_
    · rw [subTypedOT_dOm [] ha0_ne]; exact ih_maj hK
    · intro z Ξ K' hK' hIn hOz hΞ hcf
      rw [subTypedOT_dOm z ha0_ne]
      exact ih_min z Ξ K' hK' hIn hOz hΞ hcf (Nat.le_trans hK hK')
  | @cut a0 b b1 b2 r' K0 A Γ0 hr' hrl hb hle1 hle2 hle _ _ ih1 ih2 =>
    have e1 := ih1 hK
    have e2 := ih2 hK
    have hk_base : 2 ≤ seqK K0 Γ0 := Nat.le_trans hK (le_seqK_left K0 Γ0)
    by_cases hr_lt : r' < r
    · exact .cut hr_lt hrl (hasOmega_dOm _)
        (rules.leK_D_mono .omega hle1)
        (rules.leK_D_mono .omega hle2)
        (dWrap_step1_le rules hk_base .omega hb hle)
        e1 e2
    · have hr_eq : r' = r := by omega
      subst hr_eq
      have d1 : InfProof r' (dOm b) K0 (A :: Γ0) :=
        .sub (rules.leK_D_mono .omega hle1) e1
      have d2 : InfProof r' (dOm b) K0 (A.neg :: Γ0) :=
        .sub (rules.leK_D_mono .omega hle2) e2
      have hdOm_le_a0 : LeK (seqK K0 Γ0) (dOm b) (dOm a0) :=
        rules.leK_D_mono .omega (leK_sub_oneOT_ce rules hle)
      have htwo_copies_le : LeK (seqK K0 Γ0) (dOm b ++ dOm b) (dOm a0) :=
        .lt (rules.ltK_of_ltK_of_leK (rules.d_succ_two_copies _ .omega b)
          (rules.leK_D_mono .omega hle))
      have hpad2_le : LeK (seqK K0 Γ0) (dOm b ++ twoOT) (dOm a0) :=
        .lt (rules.ltK_of_ltK_of_leK
          (rules.d_succ_pad .omega hk_base (by simp [oneOT]))
          (rules.leK_D_mono .omega hle))
      cases hrl with
      | lit _ bv =>
        cases bv with
        | true => exact .sub hdOm_le_a0 (lit_false_elim rules d2 (SubCtx.refl _))
        | false => exact .sub hdOm_le_a0 (lit_false_elim rules d1 (SubCtx.refl _))
      | guardN _ pos j =>
        cases pos with
        | true =>
          exact .cutN (hasOmega_dOm b) (.refl _) (.refl _)
            (dWrap_step1_le rules hk_base .omega hb hle) d1 d2
        | false =>
          exact .cutN (hasOmega_dOm b) (.refl _) (.refl _)
            (dWrap_step1_le rules hk_base .omega hb hle) d2 d1
      | atomP _ pos S e =>
        cases pos with
        | true =>
          exact .sub htwo_copies_le (reduce_atomP rules d2 d1 (SubCtx.refl _))
        | false =>
          exact .sub htwo_copies_le (reduce_atomP rules d1 d2 (SubCtx.refl _))
      | @and r0 B C hB hC =>
        have d1B := inv_and_left rules d1 (SubCtx.refl _)
        have d1C := inv_and_right rules d1 (SubCtx.refl _)
        have d2BC := inv_or rules d2 (SubCtx.refl _)
        have cut1 : InfProof (r0 + 1) (dOm b ++ oneOT) K0 (C.neg :: Γ0) :=
          .cut (Nat.lt_succ_self r0) hB (hasOmega_dOm b)
            (.refl _) (.refl _) (.refl _)
            (weaken_ctx rules d1B (subCtx_insert_second B C.neg Γ0))
            d2BC
        have cut2 : InfProof (r0 + 1) ((dOm b ++ oneOT) ++ oneOT) K0 Γ0 :=
          .cut (Nat.lt_succ_self r0) hC
            (hasOmega_append_left oneOT (hasOmega_dOm b))
            (.lt (rules.ltK_append_nonempty (dOm b) (by simp [oneOT])))
            (.refl _)
            (.refl _)
            d1C cut1
        have heq : (dOm b ++ oneOT) ++ oneOT = dOm b ++ twoOT := by
          simp [oneOT, twoOT]
        rw [heq] at cut2
        exact .sub hpad2_le cut2
      | @or r0 B C hB hC =>
        have d2B := inv_and_left rules d2 (SubCtx.refl _)
        have d2C := inv_and_right rules d2 (SubCtx.refl _)
        have d1BC := inv_or rules d1 (SubCtx.refl _)
        have cut1 : InfProof (r0 + 1) (dOm b ++ oneOT) K0 (C :: Γ0) :=
          .cut (Nat.lt_succ_self r0) hB (hasOmega_dOm b)
            (.refl _) (.refl _) (.refl _)
            d1BC
            (weaken_ctx rules d2B (subCtx_insert_second B.neg C Γ0))
        have cut2 : InfProof (r0 + 1) ((dOm b ++ oneOT) ++ oneOT) K0 Γ0 :=
          .cut (Nat.lt_succ_self r0) hC
            (hasOmega_append_left oneOT (hasOmega_dOm b))
            (.refl _)
            (.lt (rules.ltK_append_nonempty (dOm b) (by simp [oneOT])))
            (.refl _)
            cut1 d2C
        have heq : (dOm b ++ oneOT) ++ oneOT = dOm b ++ twoOT := by
          simp [oneOT, twoOT]
        rw [heq] at cut2
        exact .sub hpad2_le cut2
      | @all0 r0 f hf =>
        exact .sub htwo_copies_le
          (reduce_all0 rules (Nat.lt_succ_self r0) hf d2 d1 (SubCtx.refl _))
      | @ex0 r0 f hf =>
        have hfn_rank : ∀ n : Nat, RankLe r0 ((f n).neg) := fun n => RankLe_neg (hf n)
        have hd1_sub : SubCtx (.ex0 f :: Γ0) ((InfForm.all0 (fun n => (f n).neg)).neg :: Γ0) := by
          have heq : (InfForm.all0 (fun n => (f n).neg)).neg = InfForm.ex0 f := by
            simp [InfForm.neg]
          rw [heq]; exact SubCtx.refl _
        exact .sub htwo_copies_le
          (reduce_all0 rules (Nat.lt_succ_self r0) hfn_rank d1 d2 hd1_sub)
      | @all1 r0 F hF =>
        exact .sub htwo_copies_le
          (reduce_all1 rules (Nat.lt_succ_self r0) hF d2 d1 (SubCtx.refl _))
      | @ex1 r0 F hF =>
        have hFn_rank : ∀ S : SetCode, RankLe r0 ((F S).neg) := fun S => RankLe_neg (hF S)
        have hd1_sub : SubCtx (.ex1 F :: Γ0) ((InfForm.all1 (fun S => (F S).neg)).neg :: Γ0) := by
          have heq : (InfForm.all1 (fun S => (F S).neg)).neg = InfForm.ex1 F := by
            simp [InfForm.neg]
          rw [heq]; exact SubCtx.refl _
        exact .sub htwo_copies_le
          (reduce_all1 rules (Nat.lt_succ_self r0) hFn_rank d1 d2 hd1_sub)

def iterDOm : Nat → OT → OT
  | 0, a => a
  | n + 1, a => iterDOm n (dOm a)

theorem iterDOm_towerOmega : (n d : Nat) →
    iterDOm n (towerOmega d) = towerOmega (d + n)
  | 0, d => by simp [iterDOm]
  | n + 1, d => by
    calc iterDOm (n + 1) (towerOmega d)
      _ = iterDOm n (towerOmega (d + 1)) := rfl
      _ = towerOmega (d + 1 + n) := iterDOm_towerOmega n (d + 1)
      _ = towerOmega (d + (n + 1)) := by congr 1; omega

/-- Full cut-elimination: lowers `InfProof r a K Γ` to `InfProof 0 (iterDOm r a) K Γ`. -/
theorem cut_elim [HydraRule] (rules : OrdRules) : (r : Nat) → {a : OT} → {K : Nat} → {Γ : List InfForm} →
    2 ≤ K → InfProof r a K Γ → InfProof 0 (iterDOm r a) K Γ
  | 0, _, _, _, _, hd => hd
  | r + 1, _, _, _, hK, hd => cut_elim rules r hK (lower_once rules hd hK)

/-! ## 4. Collapsing Theorem (`§4.6`, `collapse_infProof`) -/

/-- Buchholz Lemma 4.6: any `r = 0` derivation of `Pos_j` formulas collapses to `CFProof j` at
    height `dNat (2 * j) a` (`D_{2j}(a)`). -/
theorem collapse_infProof [HydraRule] (rules : OrdRules) {a : OT} {K : Nat} {Γ : List InfForm}
    (hd : InfProof 0 a K Γ) (hK : 2 ≤ K) :
    ∀ (j : Nat), (∀ F ∈ Γ, IsPos j F) → CFProof j (dNat (2 * j) a) K Γ := by
  induction hd with
  | axLit ha hm =>
    intro j _; rw [CFProof_def]; exact .axLit (hasOmega_dNat ha) hm
  | axAtom ha hp hn =>
    intro j _; rw [CFProof_def]; exact .axAtom (hasOmega_dNat ha) hp hn
  | axN0 ha hm =>
    intro j _; rw [CFProof_def]; exact .axN0 (hasOmega_dNat ha) hm
  | axN ha hp hn =>
    intro j _; rw [CFProof_def]; exact .axN (hasOmega_dNat ha) hp hn
  | stepN hm hle d_b ih =>
    intro j hΓ
    have ih_b := ih hK j (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hmg
      · trivial
      · exact hΓ X hmg)
    rw [CFProof_def] at ih_b ⊢
    exact .stepN hm
      (dWrap_step2_le rules (Nat.le_trans hK (le_seqK_left _ _)) (.fin (2 * j))
        (hasOmega_infProof rules d_b) hle)
      ih_b
  | @stepP _ _ _ S e _ hm hle d_b ih =>
    intro j hΓ
    have hS_le : stg S ≤ j := hΓ _ hm
    have hUnf_pos : IsPos j (unfoldSetCode S e) :=
      IsPos_mono hS_le (unfoldSetCode_isPos S e)
    have ih_b := ih hK j (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hmg
      · exact hUnf_pos
      · exact hΓ X hmg)
    rw [CFProof_def] at ih_b ⊢
    exact .stepP hm
      (dWrap_step2_le rules (Nat.le_trans hK (le_seqK_left _ _)) (.fin (2 * j))
        (hasOmega_infProof rules d_b) hle)
      ih_b
  | @and _ _ _ _ _ A B _ hm hb hle1 hle2 hle _ _ ih1 ih2 =>
    intro j hΓ
    obtain ⟨hA, hB⟩ := hΓ _ hm
    have c1 := ih1 hK j (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hmg; exact hA; exact hΓ X hmg)
    have c2 := ih2 hK j (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hmg; exact hB; exact hΓ X hmg)
    rw [CFProof_def] at c1 c2 ⊢
    exact .and hm (hasOmega_dNat hb)
      (rules.leK_D_mono (.fin (2 * j)) hle1)
      (rules.leK_D_mono (.fin (2 * j)) hle2)
      (dWrap_step1_le rules (Nat.le_trans hK (le_seqK_left _ _)) (.fin (2 * j)) hb hle)
      c1 c2
  | @or _ _ _ A B _ hm hle d_b ih =>
    intro j hΓ
    obtain ⟨hA, hB⟩ := hΓ _ hm
    have c1 := ih hK j (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hx1
      · exact hA
      · rcases List.mem_cons.mp hx1 with rfl | hmg
        · exact hB
        · exact hΓ X hmg)
    rw [CFProof_def] at c1 ⊢
    exact .or hm
      (dWrap_step1_le rules (Nat.le_trans hK (le_seqK_left _ _)) (.fin (2 * j))
        (hasOmega_infProof rules d_b) hle)
      c1
  | @all0 _ _ _ f _ hm hle d_b ih =>
    intro j hΓ
    have hf := hΓ _ hm
    have cf : ∀ n, CFProofStep j (fun i _ => CFProof i) (dNat (2 * j) _) _ (f n :: _) := fun n => by
      have cn := ih n hK j (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hmg; exact hf n; exact hΓ X hmg)
      rwa [CFProof_def] at cn
    rw [CFProof_def]
    exact .all0 hm
      (fun n => dWrap_step1_le rules (Nat.le_trans hK (le_seqK_left _ _)) (.fin (2 * j))
        (hasOmega_infProof rules (d_b n)) (hle n))
      cf
  | @ex0 _ _ _ m f _ hm hle d_b ih =>
    intro j hΓ
    have hf := hΓ _ hm
    have c1 := ih hK j (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hmg; exact hf m; exact hΓ X hmg)
    rw [CFProof_def] at c1 ⊢
    exact .ex0 hm
      (dWrap_step1_le rules (Nat.le_trans hK (le_seqK_left _ _)) (.fin (2 * j))
        (hasOmega_infProof rules d_b) hle)
      c1
  | all1 hm _ _ _ =>
    intro j hΓ; exact nomatch (hΓ _ hm)
  | ex1 hm _ _ _ =>
    intro j hΓ; exact nomatch (hΓ _ hm)
  | cutN hb hle1 hle2 hle _ _ ih1 ih2 =>
    intro j hΓ
    have c1 := ih1 hK j (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hmg; trivial; exact hΓ X hmg)
    have c2 := ih2 hK j (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hmg; trivial; exact hΓ X hmg)
    rw [CFProof_def] at c1 c2 ⊢
    exact .cutN (hasOmega_dNat hb)
      (rules.leK_D_mono (.fin (2 * j)) hle1)
      (rules.leK_D_mono (.fin (2 * j)) hle2)
      (dWrap_step1_le rules (Nat.le_trans hK (le_seqK_left _ _)) (.fin (2 * j)) hb hle)
      c1 c2
  | cut hr' _ _ _ _ _ _ _ _ _ =>
    exact nomatch hr'
  | sub hle _ ih =>
    intro j hΓ
    have c1 := ih hK j hΓ
    rw [CFProof_def] at c1 ⊢
    exact .sub (rules.leK_D_mono (.fin (2 * j)) hle) c1
  | @omegaRule a0 K0 i hip Δ_om Γ0 hdom hOm hΔ _ _ ih_maj ih_min =>
    intro j hΓ
    have ha0_ne : a0 ≠ [] := otDom_nonempty_of_typed hdom
    by_cases hji : j ≤ i
    · -- Collapse case (`j ≤ i`): collapse major premise at `2 * i`, feed into minor premise!
      have hΓ_i : ∀ F ∈ Γ0, IsPos i F := fun F hF => IsPos_mono hji (hΓ F hF)
      have hΔΓ_i : ∀ F ∈ Δ_om ++ Γ0, IsPos i F := fun F hF => by
        rcases List.mem_append.mp hF with hl | hr
        · exact hΔ F hl
        · exact hΓ_i F hr
      have hcf_z : CFProof i (dNat (2 * i) (subTypedOT [] a0)) K0 (Δ_om ++ Γ0) :=
        ih_maj hK i hΔΓ_i
      let z := dNat (2 * i) (subTypedOT [] a0)
      have hΓΓ_j : ∀ F ∈ Γ0 ++ Γ0, IsPos j F := fun F hF => by
        rcases List.mem_append.mp hF with hl | hr <;> exact hΓ F ‹_›
      have hcf_min : CFProof j (dNat (2 * j) (subTypedOT z a0)) K0 (Γ0 ++ Γ0) :=
        ih_min z Γ0 K0 (Nat.le_refl K0) (inT_dNat_self (2 * i) _)
          (hasOmega_dNat hOm) hΓ_i hcf_z hK j hΓΓ_j
      have hcf_contract : CFProof j (dNat (2 * j) (subTypedOT z a0)) K0 Γ0 :=
        weaken_cfProof rules hcf_min (Nat.le_refl K0) (fun X hX => by
          rcases List.mem_append.mp hX with hl | hr
          · exact hl
          · exact hr)
      have hfan2 : otDom (dNat (2 * j) a0) = .fan2 :=
        otDom_dNat_even_capture rules hji hdom
      have hstep_eq : stepConstOT (dNat (2 * j) a0) = dNat (2 * j) (subTypedOT z a0) :=
        stepConstOT_dNat_even_nonbare rules hji hdom (hasOmega_nonempty hOm)
      have hlt_cap : LtK (seqK K0 Γ0) (dNat (2 * j) (subTypedOT z a0)) (dNat (2 * j) a0) := by
        refine LtK.stepConst (.inr hfan2) ?_
        rw [hstep_eq]
        exact .refl _
      rw [CFProof_def] at hcf_contract ⊢
      exact .sub (.lt hlt_cap) hcf_contract
    · -- Pass-through case (`i < j`): `2 * i < 2 * j`, so `D_{2j}` passes over `T_{2i}`!
      have hij : i < j := by omega
      have hdom' : otDom (dNat (2 * j) a0) = .typed (2 * i) :=
        otDom_dNat_even_pass rules hij hdom
      have hOm' : HasOmega (subTypedOT [] (dNat (2 * j) a0)) := by
        rw [subTypedOT_dNat [] (2 * j) ha0_ne]
        exact hasOmega_dNat hOm
      have hΔΓ_j : ∀ F ∈ Δ_om ++ Γ0, IsPos j F := fun F hF => by
        rcases List.mem_append.mp hF with hl | hr
        · exact IsPos_mono (Nat.le_of_lt hij) (hΔ F hl)
        · exact hΓ F hr
      have cmaj : CFProof j (subTypedOT [] (dNat (2 * j) a0)) K0 (Δ_om ++ Γ0) := by
        rw [subTypedOT_dNat [] (2 * j) ha0_ne]
        exact ih_maj hK j hΔΓ_j
      rw [CFProof_def] at cmaj ⊢
      refine .omegaRule hij hip hdom' hOm' hΔ cmaj ?_
      intro z Ξ K' hK' hIn hOz hΞ hcf_i
      have hΓΞ_j : ∀ F ∈ Γ0 ++ Ξ, IsPos j F := fun F hF => by
        rcases List.mem_append.mp hF with hl | hr
        · exact hΓ F hl
        · exact IsPos_mono (Nat.le_of_lt hij) (hΞ F hr)
      have cmin : CFProof j (subTypedOT z (dNat (2 * j) a0)) K' (Γ0 ++ Ξ) := by
        rw [subTypedOT_dNat z (2 * j) ha0_ne]
        exact ih_min z Ξ K' hK' hIn hOz hΞ hcf_i (Nat.le_trans hK hK') j hΓΞ_j
      rwa [CFProof_def] at cmin

/-! ## 5. Positive Operator Substitution (`§4.12`, `substPos_cfProof`) -/

private theorem seqK_substPos_split_le [HydraRule] (S : SetCode) (G : Elem → InfForm) (K : Nat)
    {Φ0 Φ Ξ : List InfForm} (hsub : SubCtx Φ0 (Φ ++ Ξ)) (Γ_ctx : List InfForm) :
    seqK K Φ0 ≤ seqK K (Φ.map (substPosP S G) ++ Ξ ++ Γ_ctx) := by
  refine Nat.max_le.mpr ⟨le_seqK_left K _, ?_⟩
  induction Φ0 with
  | nil => exact Nat.zero_le _
  | cons hd tl ih =>
    have ih' := ih (fun X hX => hsub X (List.mem_cons_of_mem _ hX))
    cases hd with
    | guardN pos j =>
      cases pos with
      | true => simpa [maxNegGuard] using ih'
      | false =>
        simp only [maxNegGuard]
        refine Nat.max_le.mpr ⟨?_, ih'⟩
        rcases List.mem_append.mp (hsub _ List.mem_cons_self) with hl | hr
        · have hm : InfForm.guardN false j ∈ Φ.map (substPosP S G) ++ Ξ ++ Γ_ctx :=
            List.mem_append_left _ (List.mem_append_left _
              (by simpa [substPosP] using List.mem_map_of_mem (f := substPosP S G) hl))
          exact mem_negGuard_le_seqK K hm
        · have hm : InfForm.guardN false j ∈ Φ.map (substPosP S G) ++ Ξ ++ Γ_ctx :=
            List.mem_append_left _ (List.mem_append_right _ hr)
          exact mem_negGuard_le_seqK K hm
    | _ => simpa [maxNegGuard] using ih'

private theorem map_substPos_id_of_isPos_lt {S : SetCode} {G : Elem → InfForm} {i0 : Nat}
    (hi0 : i0 < stg S) {Ξ : List InfForm} (hΞ : ∀ F ∈ Ξ, IsPos i0 F) :
    Ξ.map (substPosP S G) = Ξ := by
  induction Ξ with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons]
    rw [substPosP_id_of_isPos_lt hi0 (hΞ hd List.mem_cons_self),
        ih (fun F hF => hΞ F (List.mem_cons_of_mem _ hF))]

private theorem subCtx_push_left (X : InfForm) {Φ0 Φ Ξ : List InfForm}
    (hsub : SubCtx Φ0 (Φ ++ Ξ)) : SubCtx (X :: Φ0) ((X :: Φ) ++ Ξ) := by
  intro Y hY
  rcases List.mem_cons.mp hY with rfl | hm
  · exact List.mem_cons_self
  · rcases List.mem_append.mp (hsub Y hm) with hl | hr
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ hl)
    · exact List.mem_append_right _ hr

private theorem subCtx_push_right (X : InfForm) {Φ0 Φ Ξ : List InfForm}
    (hsub : SubCtx Φ0 (Φ ++ Ξ)) : SubCtx (X :: Φ0) (Φ ++ (X :: Ξ)) := by
  intro Y hY
  rcases List.mem_cons.mp hY with rfl | hm
  · exact List.mem_append_right _ List.mem_cons_self
  · rcases List.mem_append.mp (hsub Y hm) with hl | hr
    · exact List.mem_append_left _ hl
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)

private theorem subCtx_lift_xi_head (X : InfForm) (Φ' Ξ Γ_ctx : List InfForm) :
    SubCtx (Φ' ++ (X :: Ξ) ++ Γ_ctx) (X :: (Φ' ++ Ξ ++ Γ_ctx)) := by
  intro Y hY
  rcases List.mem_append.mp hY with h1 | hctx
  · rcases List.mem_append.mp h1 with hphi | hxi
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hphi))
    · rcases List.mem_cons.mp hxi with rfl | hxi'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hxi'))
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ hctx)

private theorem subCtx_lift_xi_head2 (X1 X2 : InfForm) (Φ' Ξ Γ_ctx : List InfForm) :
    SubCtx (Φ' ++ (X1 :: X2 :: Ξ) ++ Γ_ctx) (X1 :: X2 :: (Φ' ++ Ξ ++ Γ_ctx)) := by
  intro Y hY
  rcases List.mem_append.mp hY with h1 | hctx
  · rcases List.mem_append.mp h1 with hphi | hxi
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_left _ hphi)))
    · rcases List.mem_cons.mp hxi with rfl | hxi1
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp hxi1 with rfl | hxi2
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_append_right _ hxi2)))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hctx))

/-- Buchholz Lemma 4.12 (Boundedness / Asymmetric Positive Operator Substitution):
    Any `CFProof (stg S) z K' Φ0` with `SubCtx Φ0 (Φ ++ Ξ)` (`Φ, Ξ ⊆ Pos_{stg S}`) lifts to
    `InfProof r (A ++ z) K' (Φ.map (substPosP S G) ++ Ξ ++ Γ_ctx)`, substituting `G` for `S`
    on `Φ` while keeping `Ξ` completely intact! -/
theorem substPos_cfProof [HydraRule] (rules : OrdRules)
    {S : SetCode} {G : Elem → InfForm} {r rG : Nat}
    {A : OT} {K : Nat} {Γ_ctx : List InfForm}
    (hr_cut : uRank S + rG < r)
    (hG_rank : ∀ e : Elem, RankLe rG (G e))
    (hA_om : HasOmega A)
    (hStep : ∀ (e : Elem) (K' : Nat), K ≤ K' →
      InfProof r A K' ((substPosP S G (unfoldSetCode S e)).neg :: G e :: Γ_ctx)) :
    ∀ {z : OT} {K' : Nat} {Φ0 Φ Ξ : List InfForm},
    K ≤ K' →
    SubCtx Φ0 (Φ ++ Ξ) →
    (∀ F ∈ Φ, IsPos (stg S) F) →
    (∀ F ∈ Ξ, IsPos (stg S) F) →
    CFProof (stg S) z K' Φ0 →
    InfProof r (A ++ z) K' (Φ.map (substPosP S G) ++ Ξ ++ Γ_ctx) := by
  intro z K' Φ0 Φ Ξ hK' hsub hΦ hΞ hd
  rw [CFProof_def] at hd
  induction hd generalizing Φ Ξ with
  | axLit _ hm =>
    refine .axLit (hasOmega_append_left _ hA_om) ?_
    rcases List.mem_append.mp (hsub _ hm) with hl | hr
    · exact List.mem_append_left _ (List.mem_append_left _
        (by simpa [substPosP] using List.mem_map_of_mem (f := substPosP S G) hl))
    · exact List.mem_append_left _ (List.mem_append_right _ hr)
  | @axAtom _ _ S' e' _ _ hp hn =>
    have hlt : stg S' < stg S := by
      rcases List.mem_append.mp (hsub _ hn) with hl | hr
      · exact hΦ _ hl
      · exact hΞ _ hr
    have hne : S' ≠ S := fun heq => by subst heq; omega
    have hp_m : InfForm.atomP true S' e' ∈ Φ.map (substPosP S G) ++ Ξ ++ Γ_ctx := by
      rcases List.mem_append.mp (hsub _ hp) with hl | hr
      · exact List.mem_append_left _ (List.mem_append_left _
          (by simpa [substPosP, hne] using List.mem_map_of_mem (f := substPosP S G) hl))
      · exact List.mem_append_left _ (List.mem_append_right _ hr)
    have hn_m : InfForm.atomP false S' e' ∈ Φ.map (substPosP S G) ++ Ξ ++ Γ_ctx := by
      rcases List.mem_append.mp (hsub _ hn) with hl | hr
      · exact List.mem_append_left _ (List.mem_append_left _
          (by simpa [substPosP] using List.mem_map_of_mem (f := substPosP S G) hl))
      · exact List.mem_append_left _ (List.mem_append_right _ hr)
    exact .axAtom (hasOmega_append_left _ hA_om) hp_m hn_m
  | axN0 _ hm =>
    refine .axN0 (hasOmega_append_left _ hA_om) ?_
    rcases List.mem_append.mp (hsub _ hm) with hl | hr
    · exact List.mem_append_left _ (List.mem_append_left _
        (by simpa [substPosP] using List.mem_map_of_mem (f := substPosP S G) hl))
    · exact List.mem_append_left _ (List.mem_append_right _ hr)
  | @axN _ _ j _ _ hp hn =>
    refine .axN (j := j) (hasOmega_append_left _ hA_om) ?_ ?_
    · rcases List.mem_append.mp (hsub _ hp) with hl | hr
      · exact List.mem_append_left _ (List.mem_append_left _
          (by simpa [substPosP] using List.mem_map_of_mem (f := substPosP S G) hl))
      · exact List.mem_append_left _ (List.mem_append_right _ hr)
    · rcases List.mem_append.mp (hsub _ hn) with hl | hr
      · exact List.mem_append_left _ (List.mem_append_left _
          (by simpa [substPosP] using List.mem_map_of_mem (f := substPosP S G) hl))
      · exact List.mem_append_left _ (List.mem_append_right _ hr)
  | @stepN _ b0 K0 j Φ_cur hm hle _ ih =>
    have hm' : InfForm.guardN true (j + 1) ∈ Φ.map (substPosP S G) ++ Ξ ++ Γ_ctx := by
      rcases List.mem_append.mp (hsub _ hm) with hl | hr
      · exact List.mem_append_left _ (List.mem_append_left _
          (by simpa [substPosP] using List.mem_map_of_mem (f := substPosP S G) hl))
      · exact List.mem_append_left _ (List.mem_append_right _ hr)
    have hprem := ih hK' (subCtx_push_left _ hsub)
      (fun X hX => by rcases List.mem_cons.mp hX with rfl | hx; trivial; exact hΦ X hx) hΞ
    exact .stepN hm'
      (leK_prefix_add2 rules (seqK_substPos_split_le S G K0 hsub Γ_ctx) A hle)
      hprem
  | @stepP a0 b0 K0 S' e Φ_cur hm hle d_b0 ih =>
    rcases List.mem_append.mp (hsub _ hm) with hm_phi | hm_xi
    · -- Principal `.atomP true S' e` came from `Φ`!
      have hS'_le : stg S' ≤ stg S := hΦ _ hm_phi
      have hUnf_pos : IsPos (stg S) (unfoldSetCode S' e) :=
        IsPos_mono hS'_le (unfoldSetCode_isPos S' e)
      have d_prem := ih hK' (subCtx_push_left _ hsub)
        (fun X hX => by rcases List.mem_cons.mp hX with rfl | hx; exact hUnf_pos; exact hΦ X hx) hΞ
      by_cases hSS : S' = S
      · subst hSS
        let U := substPosP S' G (unfoldSetCode S' e)
        let Out := Φ.map (substPosP S' G) ++ Ξ ++ Γ_ctx
        have hGe_mem : G e ∈ Out :=
          List.mem_append_left _ (List.mem_append_left _
            (by simpa [substPosP] using List.mem_map_of_mem (f := substPosP S' G) hm_phi))
        have hb0_ne : b0 ≠ [] := hasOmega_nonempty (hasOmega_cfProofStep rules d_b0)
        have d_st : InfProof r A K0 (U.neg :: Out) :=
          weaken_ctx rules (hStep e K0 hK') (fun X hX => by
            rcases List.mem_cons.mp hX with rfl | hx1
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp hx1 with rfl | hx2
              · exact List.mem_cons_of_mem _ hGe_mem
              · exact List.mem_cons_of_mem _ (List.mem_append_right _ hx2))
        have hU_rank : RankLe (uRank S' + rG) U :=
          RankLe_substPosP hG_rank (RankLe_unfoldSetCode S' e)
        have hpad_lt : LtK (seqK K0 Out) ((A ++ b0) ++ oneOT) (A ++ a0) := by
          have h1 : LtK (seqK K0 Out) ((A ++ b0) ++ oneOT) (((A ++ b0) ++ oneOT) ++ oneOT) :=
            rules.ltK_append_nonempty ((A ++ b0) ++ oneOT) (by simp [oneOT])
          have heq : (((A ++ b0) ++ oneOT) ++ oneOT) = (A ++ b0) ++ twoOT := by
            simp [oneOT, twoOT]
          rw [heq] at h1
          exact rules.ltK_of_ltK_of_leK h1
            (leK_prefix_add2 rules (seqK_substPos_split_le S' G K0 hsub Γ_ctx) A hle)
        exact .cut hr_cut hU_rank (hasOmega_append_left _ hA_om)
          (.refl _)
          (.lt (rules.ltK_append_nonempty A hb0_ne))
          (.lt hpad_lt)
          d_prem d_st
      · have hUnf_eq : substPosP S G (unfoldSetCode S' e) = unfoldSetCode S' e :=
          substPosP_id_of_not_mentions (unfoldSetCode_not_mentions_of_ne hSS hS'_le e)
        have hm' : InfForm.atomP true S' e ∈ Φ.map (substPosP S G) ++ Ξ ++ Γ_ctx :=
          List.mem_append_left _ (List.mem_append_left _
            (by simpa [substPosP, hSS] using List.mem_map_of_mem (f := substPosP S G) hm_phi))
        simp only [List.map_cons, List.cons_append, hUnf_eq] at d_prem
        exact .stepP hm'
          (leK_prefix_add2 rules (seqK_substPos_split_le S G K0 hsub Γ_ctx) A hle)
          d_prem
    · -- Principal `.atomP true S' e` came from `Ξ`: keep `unfoldSetCode S' e` in `Ξ`!
      have hS'_le : stg S' ≤ stg S := hΞ _ hm_xi
      have hUnf_pos : IsPos (stg S) (unfoldSetCode S' e) :=
        IsPos_mono hS'_le (unfoldSetCode_isPos S' e)
      have d_prem := ih hK' (subCtx_push_right _ hsub) hΦ
        (fun X hX => by rcases List.mem_cons.mp hX with rfl | hx; exact hUnf_pos; exact hΞ X hx)
      have hm' : InfForm.atomP true S' e ∈ Φ.map (substPosP S G) ++ Ξ ++ Γ_ctx :=
        List.mem_append_left _ (List.mem_append_right _ hm_xi)
      exact .stepP hm'
        (leK_prefix_add2 rules (seqK_substPos_split_le S G K0 hsub Γ_ctx) A hle)
        (weaken_ctx rules d_prem (subCtx_lift_xi_head _ _ _ _))
  | @and _ _ _ _ K0 P Q Φ_cur hm _ hle1 hle2 hle _ _ ih1 ih2 =>
    rcases List.mem_append.mp (hsub _ hm) with hm_phi | hm_xi
    · obtain ⟨hP, hQ⟩ := hΦ _ hm_phi
      have hm' : InfForm.and (substPosP S G P) (substPosP S G Q) ∈ Φ.map (substPosP S G) ++ Ξ ++ Γ_ctx :=
        List.mem_append_left _ (List.mem_append_left _
          (by simpa [substPosP] using List.mem_map_of_mem (f := substPosP S G) hm_phi))
      have c1 := ih1 hK' (subCtx_push_left P hsub)
        (fun X hX => by rcases List.mem_cons.mp hX with rfl | hx; exact hP; exact hΦ X hx) hΞ
      have c2 := ih2 hK' (subCtx_push_left Q hsub)
        (fun X hX => by rcases List.mem_cons.mp hX with rfl | hx; exact hQ; exact hΦ X hx) hΞ
      exact .and hm' (hasOmega_append_left _ hA_om)
        (rules.leK_mono_k (seqK_substPos_split_le S G K0 (subCtx_push_left P hsub) Γ_ctx)
          (rules.leK_add_left A hle1))
        (rules.leK_mono_k (seqK_substPos_split_le S G K0 (subCtx_push_left Q hsub) Γ_ctx)
          (rules.leK_add_left A hle2))
        (leK_prefix_add1 rules (seqK_substPos_split_le S G K0 hsub Γ_ctx) A hle)
        c1 c2
    · obtain ⟨hP, hQ⟩ := hΞ _ hm_xi
      have hm' : InfForm.and P Q ∈ Φ.map (substPosP S G) ++ Ξ ++ Γ_ctx :=
        List.mem_append_left _ (List.mem_append_right _ hm_xi)
      have c1 := weaken_ctx rules
        (ih1 hK' (subCtx_push_right P hsub) hΦ
          (fun X hX => by rcases List.mem_cons.mp hX with rfl | hx; exact hP; exact hΞ X hx))
        (subCtx_lift_xi_head P _ _ _)
      have c2 := weaken_ctx rules
        (ih2 hK' (subCtx_push_right Q hsub) hΦ
          (fun X hX => by rcases List.mem_cons.mp hX with rfl | hx; exact hQ; exact hΞ X hx))
        (subCtx_lift_xi_head Q _ _ _)
      have hkP : seqK K0 (P :: Φ_cur) ≤ seqK K0 (P :: (Φ.map (substPosP S G) ++ Ξ ++ Γ_ctx)) :=
        Nat.le_trans (seqK_substPos_split_le S G K0 (subCtx_push_right P hsub) Γ_ctx)
          (seqK_mono (Nat.le_refl K0) (subCtx_lift_xi_head P _ _ _))
      have hkQ : seqK K0 (Q :: Φ_cur) ≤ seqK K0 (Q :: (Φ.map (substPosP S G) ++ Ξ ++ Γ_ctx)) :=
        Nat.le_trans (seqK_substPos_split_le S G K0 (subCtx_push_right Q hsub) Γ_ctx)
          (seqK_mono (Nat.le_refl K0) (subCtx_lift_xi_head Q _ _ _))
      exact .and hm' (hasOmega_append_left _ hA_om)
        (rules.leK_mono_k hkP (rules.leK_add_left A hle1))
        (rules.leK_mono_k hkQ (rules.leK_add_left A hle2))
        (leK_prefix_add1 rules (seqK_substPos_split_le S G K0 hsub Γ_ctx) A hle)
        c1 c2
  | @or _ _ K0 P Q Φ_cur hm hle _ ih =>
    rcases List.mem_append.mp (hsub _ hm) with hm_phi | hm_xi
    · obtain ⟨hP, hQ⟩ := hΦ _ hm_phi
      have hm' : InfForm.or (substPosP S G P) (substPosP S G Q) ∈ Φ.map (substPosP S G) ++ Ξ ++ Γ_ctx :=
        List.mem_append_left _ (List.mem_append_left _
          (by simpa [substPosP] using List.mem_map_of_mem (f := substPosP S G) hm_phi))
      have c1 := ih hK' (subCtx_push_left P (subCtx_push_left Q hsub))
        (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hx1
          · exact hP
          · rcases List.mem_cons.mp hx1 with rfl | hx2; exact hQ; exact hΦ X hx2) hΞ
      exact .or hm' (leK_prefix_add1 rules (seqK_substPos_split_le S G K0 hsub Γ_ctx) A hle) c1
    · obtain ⟨hP, hQ⟩ := hΞ _ hm_xi
      have hm' : InfForm.or P Q ∈ Φ.map (substPosP S G) ++ Ξ ++ Γ_ctx :=
        List.mem_append_left _ (List.mem_append_right _ hm_xi)
      have c1 := weaken_ctx rules
        (ih hK' (subCtx_push_right P (subCtx_push_right Q hsub)) hΦ
          (fun X hX => by
            rcases List.mem_cons.mp hX with rfl | hx1
            · exact hP
            · rcases List.mem_cons.mp hx1 with rfl | hx2; exact hQ; exact hΞ X hx2))
        (subCtx_lift_xi_head2 P Q _ _ _)
      exact .or hm' (leK_prefix_add1 rules (seqK_substPos_split_le S G K0 hsub Γ_ctx) A hle) c1
  | @all0 _ _ K0 f Φ_cur hm hle _ ih =>
    rcases List.mem_append.mp (hsub _ hm) with hm_phi | hm_xi
    · have hf := hΦ _ hm_phi
      have hm' : InfForm.all0 (fun n => substPosP S G (f n)) ∈ Φ.map (substPosP S G) ++ Ξ ++ Γ_ctx :=
        List.mem_append_left _ (List.mem_append_left _
          (by simpa [substPosP] using List.mem_map_of_mem (f := substPosP S G) hm_phi))
      refine .all0 hm'
        (fun n => leK_prefix_add1 rules
          (seqK_substPos_split_le S G K0 (subCtx_push_left (f n) hsub) Γ_ctx) A (hle n))
        (fun n => ih n hK' (subCtx_push_left (f n) hsub)
          (fun X hX => by rcases List.mem_cons.mp hX with rfl | hx; exact hf n; exact hΦ X hx) hΞ)
    · have hf := hΞ _ hm_xi
      have hm' : InfForm.all0 f ∈ Φ.map (substPosP S G) ++ Ξ ++ Γ_ctx :=
        List.mem_append_left _ (List.mem_append_right _ hm_xi)
      refine .all0 hm'
        (fun n => leK_prefix_add1 rules
          (Nat.le_trans (seqK_substPos_split_le S G K0 (subCtx_push_right (f n) hsub) Γ_ctx)
            (seqK_mono (Nat.le_refl K0) (subCtx_lift_xi_head (f n) _ _ _)))
          A (hle n))
        (fun n => weaken_ctx rules
          (ih n hK' (subCtx_push_right (f n) hsub) hΦ
            (fun X hX => by rcases List.mem_cons.mp hX with rfl | hx; exact hf n; exact hΞ X hx))
          (subCtx_lift_xi_head (f n) _ _ _))
  | @ex0 _ _ K0 m f Φ_cur hm hle _ ih =>
    rcases List.mem_append.mp (hsub _ hm) with hm_phi | hm_xi
    · have hf := hΦ _ hm_phi
      have hm' : InfForm.ex0 (fun n => substPosP S G (f n)) ∈ Φ.map (substPosP S G) ++ Ξ ++ Γ_ctx :=
        List.mem_append_left _ (List.mem_append_left _
          (by simpa [substPosP] using List.mem_map_of_mem (f := substPosP S G) hm_phi))
      exact .ex0 (n := m) hm'
        (leK_prefix_add1 rules (seqK_substPos_split_le S G K0 hsub Γ_ctx) A hle)
        (ih hK' (subCtx_push_left (f m) hsub)
          (fun X hX => by rcases List.mem_cons.mp hX with rfl | hx; exact hf m; exact hΦ X hx) hΞ)
    · have hf := hΞ _ hm_xi
      have hm' : InfForm.ex0 f ∈ Φ.map (substPosP S G) ++ Ξ ++ Γ_ctx :=
        List.mem_append_left _ (List.mem_append_right _ hm_xi)
      exact .ex0 (n := m) hm'
        (leK_prefix_add1 rules (seqK_substPos_split_le S G K0 hsub Γ_ctx) A hle)
        (weaken_ctx rules
          (ih hK' (subCtx_push_right (f m) hsub) hΦ
            (fun X hX => by rcases List.mem_cons.mp hX with rfl | hx; exact hf m; exact hΞ X hx))
          (subCtx_lift_xi_head (f m) _ _ _))
  | all1 hm _ _ _ =>
    rcases List.mem_append.mp (hsub _ hm) with hl | hr
    · exact nomatch (hΦ _ hl)
    · exact nomatch (hΞ _ hr)
  | ex1 hm _ _ _ =>
    rcases List.mem_append.mp (hsub _ hm) with hl | hr
    · exact nomatch (hΦ _ hl)
    · exact nomatch (hΞ _ hr)
  | @cutN _ _ _ _ K0 j Φ_cur _ hle1 hle2 hle _ _ ih1 ih2 =>
    have c1 := ih1 hK' (subCtx_push_left (.guardN true j) hsub)
      (fun X hX => by rcases List.mem_cons.mp hX with rfl | hx; trivial; exact hΦ X hx) hΞ
    have c2 := ih2 hK' (subCtx_push_left (.guardN false j) hsub)
      (fun X hX => by rcases List.mem_cons.mp hX with rfl | hx; trivial; exact hΦ X hx) hΞ
    exact .cutN (hasOmega_append_left _ hA_om)
      (rules.leK_mono_k (seqK_substPos_split_le S G K0 hsub Γ_ctx) (rules.leK_add_left A hle1))
      (rules.leK_mono_k (seqK_substPos_split_le S G K0 (subCtx_push_left (.guardN false j) hsub) Γ_ctx)
        (rules.leK_add_left A hle2))
      (leK_prefix_add1 rules (seqK_substPos_split_le S G K0 hsub Γ_ctx) A hle)
      c1 c2
  | @sub _ _ K0 Φ_cur hle _ ih =>
    exact .sub (rules.leK_mono_k (seqK_substPos_split_le S G K0 hsub Γ_ctx) (rules.leK_add_left A hle))
      (ih hK' hsub hΦ hΞ)
  | @omegaRule a0 K0 i0 hi0 hip Δ0 Φ_cur hdom _ hΔ0 _ _ ih_maj ih_min =>
    have ha0_ne : a0 ≠ [] := otDom_nonempty_of_typed hdom
    have hdom' : otDom (A ++ a0) = .typed (2 * i0) := by
      rw [otDom_append_nonempty A ha0_ne]; exact hdom
    have hOm' : HasOmega (subTypedOT [] (A ++ a0)) := by
      rw [subTypedOT_append_nonempty [] A ha0_ne]
      exact hasOmega_append_left _ hA_om
    have hΔ0_map : Δ0.map (substPosP S G) = Δ0 :=
      map_substPos_id_of_isPos_lt hi0 hΔ0
    refine .omegaRule hip hdom' hOm' hΔ0 ?_ ?_
    · rw [subTypedOT_append_nonempty [] A ha0_ne]
      have hsub_maj : SubCtx (Δ0 ++ Φ_cur) ((Δ0 ++ Φ) ++ Ξ) := by
        rw [List.append_assoc]
        exact SubCtx.append_left Δ0 hsub
      have cmaj := ih_maj hK' hsub_maj
        (fun F hF => by
          rcases List.mem_append.mp hF with hl | hr
          · exact IsPos_mono (Nat.le_of_lt hi0) (hΔ0 F hl)
          · exact hΦ F hr) hΞ
      simpa [List.map_append, hΔ0_map, List.append_assoc] using cmaj
    · intro z0 Ξ0 K'' hK'' hIn0 hOz0 hΞ0 hcf0
      rw [subTypedOT_append_nonempty z0 A ha0_ne]
      have hsub_min : SubCtx (Φ_cur ++ Ξ0) (Φ ++ (Ξ ++ Ξ0)) := by
        rw [← List.append_assoc]
        exact SubCtx.append_right Ξ0 hsub
      have cmin := ih_min z0 Ξ0 K'' hK'' hIn0 hOz0 hΞ0 hcf0 (Nat.le_trans hK' hK'')
        hsub_min hΦ
        (fun F hF => by
          rcases List.mem_append.mp hF with hl | hr
          · exact hΞ F hl
          · exact IsPos_mono (Nat.le_of_lt hi0) (hΞ0 F hr))
      refine weaken_ctx rules cmin ?_
      intro X hX
      rcases List.mem_append.mp hX with h1 | hctx
      · rcases List.mem_append.mp h1 with hphi | hxx0
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hphi))
        · rcases List.mem_append.mp hxx0 with hxi | hxi0
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hxi))
          · exact List.mem_append_right _ hxi0
      · exact List.mem_append_left _ (List.mem_append_right _ hctx)

/-- High-level `Ω_{i+1}` elimination combinator (`§4.13`):
    Derives `(.atomP false S e :: G e :: Γ)` at height `towerOmega (d_step + 2)` whenever `G`
    is progressive for `S` at height `towerOmega d_step` and `.guardN false (stg S) ∈ Γ`. -/
theorem omega_elim_single [HydraRule] (rules : OrdRules)
    {S : SetCode} {e : Elem} {G : Elem → InfForm} {r rG d_step K : Nat}
    {Γ : List InfForm}
    (hd_pos : 1 ≤ d_step)
    (hr_cut : uRank S + rG < r)
    (hG_rank : ∀ e' : Elem, RankLe rG (G e'))
    (hStep : ∀ (e' : Elem) (K' : Nat), K ≤ K' →
      InfProof r (towerOmega d_step) K'
        ((substPosP S G (unfoldSetCode S e')).neg :: G e' :: Γ))
    (h_guard : InfForm.guardN false (stg S) ∈ Γ) :
    InfProof r (towerOmega (d_step + 2)) K (.atomP false S e :: G e :: Γ) := by
  let i := stg S
  have hi_pos : 1 ≤ i := stg_pos S
  let A := towerOmega d_step
  have hA_om : HasOmega A := hasOmega_towerOmega hd_pos
  let a_om := A ++ dNat (2 * i + 1) []
  have hdom : otDom a_om = .typed (2 * i) := by
    rw [otDom_append_nonempty A (by simp [dNat])]
    exact otDom_dNat_succ_zero (2 * i)
  have hsub0 : subTypedOT [] a_om = A := by
    rw [subTypedOT_append_nonempty [] A (by simp [dNat]),
        subTypedOT_dNat_succ_zero [] (2 * i), List.append_nil]
  have hOm0 : HasOmega (subTypedOT [] a_om) := by rw [hsub0]; exact hA_om
  have hΔ : ∀ F ∈ ([.atomP true S e] : List InfForm), IsPos i F := by
    intro F hF; rcases List.mem_singleton.mp hF with rfl; exact Nat.le_refl i
  let Γ_full := InfForm.atomP false S e :: G e :: Γ
  have d_om : InfProof r a_om K Γ_full := by
    refine .omegaRule hi_pos hdom hOm0 hΔ ?_ ?_
    · rw [hsub0]
      exact .axAtom hA_om List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    · intro z Ξ K' hK' hIn hOz hΞ hcf
      have hsub_z : subTypedOT z a_om = A ++ z := by
        rw [subTypedOT_append_nonempty z A (by simp [dNat]),
            subTypedOT_dNat_succ_zero z (2 * i)]
      rw [hsub_z]
      have h_lifted := substPos_cfProof rules (S := S) (G := G) (A := A) (K := K) (Γ_ctx := Γ)
        hr_cut hG_rank hA_om hStep hK' (SubCtx.refl _) hΔ hΞ hcf
      simp only [List.map_cons, List.map_nil, substPosP, ↓reduceIte, List.cons_append,
        List.nil_append] at h_lifted
      refine weaken_ctx rules h_lifted ?_
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hrest
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_append.mp hrest with hxi | hg
        · exact List.mem_append_right _ hxi
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg))
  have hk_seq : 2 * i + 2 ≤ seqK K Γ_full :=
    mem_negGuard_le_seqK K (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h_guard))
  have hlt1 : LtK (seqK K Γ_full) a_om (A ++ dOm []) :=
    rules.omega_promote A hk_seq
  have hle2 : LeK (seqK K Γ_full) (A ++ dOm []) (A ++ A) :=
    rules.leK_add_left A (towerOmega_mono rules _ hd_pos)
  have hlt3 : LtK (seqK K Γ_full) (A ++ A) (towerOmega (d_step + 1)) :=
    rules.towerOmega_double_lt hd_pos
  have hlt4 : LtK (seqK K Γ_full) (towerOmega (d_step + 1)) (towerOmega (d_step + 2)) :=
    towerOmega_step_lt rules _ (d_step + 1)
  have hle_final : LeK (seqK K Γ_full) a_om (towerOmega (d_step + 2)) :=
    .lt (rules.ltK_of_ltK_of_leK hlt1
      (.lt (rules.ltK_of_leK_of_ltK hle2 (rules.ltK_of_ltK_of_leK hlt3 (.lt hlt4)))))
  exact .sub hle_final d_om

end BuchholzOrdinals.ProofTheory

