import PAAnalysis.ProofTheory.OrdinalProps
import PAAnalysis.ProofTheory.InfForm

/-!
# Normed Infinitary Tait Sequent Calculus & `< ε₀` Cut-Elimination

Buchholz-style normed infinitary Tait sequent calculus `InfProof α r k Γ` (`import Init` only),
where:
- `α : E0` is the ordinal height bound,
- `r : Nat` is the strict cut-rank bound (`r = 0` means syntactically cut-free),
- `k : Nat` is the coefficient-norm and existential-witness parameter bound,
- `Γ : List InfForm` is a finite multi-conclusion (disjunctive) sequent.
-/

set_option autoImplicit false

namespace BeeperPA.CutElim

open BeeperPA.Ordinal
open BeeperPA.Ordinal.E0

/-! ## 1. Normed Infinitary Tait Sequent Calculus (`InfProofR` / `InfProof`) -/

inductive InfProofR (r : Nat) : E0 → Nat → List InfForm → Prop
  | axLit {α : E0} {k : Nat} {Γ : List InfForm} :
      InfForm.lit true ∈ Γ →
      InfProofR r α k Γ
  | and {α β1 β2 : E0} {k : Nat} {A B : InfForm} {Γ : List InfForm} :
      InfForm.and A B ∈ Γ →
      β1 < α → norm β1 ≤ k →
      β2 < α → norm β2 ≤ k →
      InfProofR r β1 k (A :: Γ) →
      InfProofR r β2 k (B :: Γ) →
      InfProofR r α k Γ
  | or {α β : E0} {k : Nat} {A B : InfForm} {Γ : List InfForm} :
      InfForm.or A B ∈ Γ →
      β < α → norm β ≤ k →
      InfProofR r β k (A :: B :: Γ) →
      InfProofR r α k Γ
  | all {α : E0} {β : Nat → E0} {k : Nat} {f : Nat → InfForm} {Γ : List InfForm} :
      InfForm.all f ∈ Γ →
      (∀ n : Nat, β n < α) →
      (∀ n : Nat, norm (β n) ≤ max k n) →
      (∀ n : Nat, InfProofR r (β n) (max k n) (f n :: Γ)) →
      InfProofR r α k Γ
  | ex {α β : E0} {k m : Nat} {f : Nat → InfForm} {Γ : List InfForm} :
      InfForm.ex f ∈ Γ →
      m ≤ k →
      β < α → norm β ≤ k →
      InfProofR r β k (f m :: Γ) →
      InfProofR r α k Γ
  | cut {α β1 β2 : E0} {r' k : Nat} {A : InfForm} {Γ : List InfForm} :
      r' < r → RankLe r' A →
      β1 < α → norm β1 ≤ k →
      β2 < α → norm β2 ≤ k →
      InfProofR r β1 k (A :: Γ) →
      InfProofR r β2 k (A.neg :: Γ) →
      InfProofR r α k Γ
  | bump {α β : E0} {k : Nat} {Γ : List InfForm} :
      1 ≤ k → (1 : E0) ≤ β →
      β < α → norm β ≤ k →
      InfProofR r β (stepParam k) Γ →
      InfProofR r α k Γ

abbrev InfProof (α : E0) (r k : Nat) (Γ : List InfForm) : Prop :=
  InfProofR r α k Γ

/-! ## 2. Structural Rules (Weakening, Inversion, Tautology, Iterated Bump) -/

abbrev SubCtx (Γ Δ : List InfForm) : Prop := ∀ X : InfForm, X ∈ Γ → X ∈ Δ

theorem SubCtx.refl (Γ : List InfForm) : SubCtx Γ Γ := fun _ h => h

theorem SubCtx.cons {Γ Δ : List InfForm} (A : InfForm) (h : SubCtx Γ Δ) :
    SubCtx (A :: Γ) (A :: Δ) := by
  intro X hX
  rcases List.mem_cons.mp hX with rfl | hm
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h X hm)

theorem SubCtx.cons2 {Γ Δ : List InfForm} (A B : InfForm) (h : SubCtx Γ Δ) :
    SubCtx (A :: B :: Γ) (A :: B :: Δ) :=
  SubCtx.cons A (SubCtx.cons B h)

theorem weaken_ctx {α : E0} {r k : Nat} {Γ Δ : List InfForm}
    (hd : InfProof α r k Γ) (hsub : SubCtx Γ Δ) : InfProof α r k Δ := by
  induction hd generalizing Δ with
  | axLit hmem => exact .axLit (hsub _ hmem)
  | and hmem hb1 hn1 hb2 hn2 _ _ ih1 ih2 =>
    exact .and (hsub _ hmem) hb1 hn1 hb2 hn2 (ih1 (hsub.cons _)) (ih2 (hsub.cons _))
  | or hmem hb hn _ ih =>
    exact .or (hsub _ hmem) hb hn (ih (hsub.cons2 _ _))
  | all hmem hb hn _ ih =>
    exact .all (hsub _ hmem) hb hn (fun n => ih n (hsub.cons _))
  | ex hmem hm hb hn _ ih =>
    exact .ex (hsub _ hmem) hm hb hn (ih (hsub.cons _))
  | cut hr hrl hb1 hn1 hb2 hn2 _ _ ih1 ih2 =>
    exact .cut hr hrl hb1 hn1 hb2 hn2 (ih1 (hsub.cons _)) (ih2 (hsub.cons _))
  | bump hk h1b hb hn _ ih =>
    exact .bump hk h1b hb hn (ih hsub)

theorem weaken_ord {α α' : E0} {r k : Nat} {Γ : List InfForm}
    (hle : α ≤ α') (hd : InfProof α r k Γ) : InfProof α' r k Γ := by
  cases hd with
  | axLit hmem => exact .axLit hmem
  | and hmem hb1 hn1 hb2 hn2 d1 d2 =>
    exact .and hmem (lt_of_lt_of_le_e0 hb1 hle) hn1 (lt_of_lt_of_le_e0 hb2 hle) hn2 d1 d2
  | or hmem hb hn d1 =>
    exact .or hmem (lt_of_lt_of_le_e0 hb hle) hn d1
  | all hmem hb hn df =>
    exact .all hmem (fun n => lt_of_lt_of_le_e0 (hb n) hle) hn df
  | ex hmem hm hb hn d1 =>
    exact .ex hmem hm (lt_of_lt_of_le_e0 hb hle) hn d1
  | cut hr hrl hb1 hn1 hb2 hn2 d1 d2 =>
    exact .cut hr hrl (lt_of_lt_of_le_e0 hb1 hle) hn1 (lt_of_lt_of_le_e0 hb2 hle) hn2 d1 d2
  | bump hk h1b hb hn d1 =>
    exact .bump hk h1b (lt_of_lt_of_le_e0 hb hle) hn d1

theorem weaken_rank {α : E0} {r r' k : Nat} {Γ : List InfForm}
    (hle : r ≤ r') (hd : InfProof α r k Γ) : InfProof α r' k Γ := by
  induction hd with
  | axLit hmem => exact .axLit hmem
  | and hmem hb1 hn1 hb2 hn2 _ _ ih1 ih2 =>
    exact .and hmem hb1 hn1 hb2 hn2 ih1 ih2
  | or hmem hb hn _ ih =>
    exact .or hmem hb hn ih
  | all hmem hb hn _ ih =>
    exact .all hmem hb hn ih
  | ex hmem hm hb hn _ ih =>
    exact .ex hmem hm hb hn ih
  | cut hr hrl hb1 hn1 hb2 hn2 _ _ ih1 ih2 =>
    exact .cut (Nat.lt_of_lt_of_le hr hle) hrl hb1 hn1 hb2 hn2 ih1 ih2
  | bump hk h1b hb hn _ ih =>
    exact .bump hk h1b hb hn ih

theorem weaken_param {α : E0} {r k k' : Nat} {Γ : List InfForm}
    (hd : InfProof α r k Γ) (hle : k ≤ k') : InfProof α r k' Γ := by
  induction hd generalizing k' with
  | axLit hmem => exact .axLit hmem
  | and hmem hb1 hn1 hb2 hn2 _ _ ih1 ih2 =>
    exact .and hmem hb1 (Nat.le_trans hn1 hle) hb2 (Nat.le_trans hn2 hle) (ih1 hle) (ih2 hle)
  | or hmem hb hn _ ih =>
    exact .or hmem hb (Nat.le_trans hn hle) (ih hle)
  | @all _ _ k0 _ _ hmem hb hn _ ih =>
    refine .all hmem hb (fun n => ?_) (fun n => ih n ?_)
    · have hmax : max k0 n ≤ max k' n :=
        Nat.max_le.mpr ⟨Nat.le_trans hle (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
      exact Nat.le_trans (hn n) hmax
    · exact Nat.max_le.mpr ⟨Nat.le_trans hle (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  | ex hmem hm hb hn _ ih =>
    exact .ex hmem (Nat.le_trans hm hle) hb (Nat.le_trans hn hle) (ih hle)
  | cut hr hrl hb1 hn1 hb2 hn2 _ _ ih1 ih2 =>
    exact .cut hr hrl hb1 (Nat.le_trans hn1 hle) hb2 (Nat.le_trans hn2 hle) (ih1 hle) (ih2 hle)
  | bump hk h1b hb hn _ ih =>
    exact .bump (Nat.le_trans hk hle) h1b hb (Nat.le_trans hn hle) (ih (stepParam_mono hle))

/-! ### Context Helpers, Inversions, and `.lit false` Elimination -/

private theorem subCtx_swap_head (P Q : InfForm) {Δ Γ : List InfForm}
    (hsub : SubCtx Δ (P :: Γ)) : SubCtx (Q :: Δ) (P :: Q :: Γ) := by
  intro X hX
  rcases List.mem_cons.mp hX with rfl | hx
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rcases List.mem_cons.mp (hsub _ hx) with rfl | hxg
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxg)

private theorem subCtx_swap_head2 (P Q1 Q2 : InfForm) {Δ Γ : List InfForm}
    (hsub : SubCtx Δ (P :: Γ)) : SubCtx (Q1 :: Q2 :: Δ) (P :: Q1 :: Q2 :: Γ) := by
  intro X hX
  rcases List.mem_cons.mp hX with rfl | hx1
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rcases List.mem_cons.mp hx1 with rfl | hx2
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rcases List.mem_cons.mp (hsub _ hx2) with rfl | hxg
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxg))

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

private theorem subCtx_comm_head (A B : InfForm) (Γ : List InfForm) :
    SubCtx (A :: B :: Γ) (B :: A :: Γ) := by
  intro X hX
  rcases List.mem_cons.mp hX with rfl | hx
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rcases List.mem_cons.mp hx with rfl | hxg
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxg)

private theorem subCtx_contract_head (A : InfForm) (Γ : List InfForm) :
    SubCtx (A :: A :: Γ) (A :: Γ) := by
  intro X hX
  rcases List.mem_cons.mp hX with rfl | hx
  · exact List.mem_cons_self
  · exact hx

private theorem subCtx_rot3 (A A' B' : InfForm) (Γ : List InfForm) :
    SubCtx (A :: A' :: B' :: Γ) (A' :: B' :: A :: Γ) := by
  intro X hX
  rcases List.mem_cons.mp hX with rfl | hx1
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases List.mem_cons.mp hx1 with rfl | hx2
    · exact List.mem_cons_self
    · rcases List.mem_cons.mp hx2 with rfl | hxg
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxg))

private theorem subCtx_rot21 (A B C : InfForm) (Γ : List InfForm) :
    SubCtx (A :: B :: C :: Γ) (C :: A :: B :: Γ) := by
  intro X hX
  rcases List.mem_cons.mp hX with rfl | hx1
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rcases List.mem_cons.mp hx1 with rfl | hx2
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rcases List.mem_cons.mp hx2 with rfl | hxg
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxg))

private theorem subCtx_rot22 (A B A' B' : InfForm) (Γ : List InfForm) :
    SubCtx (A :: B :: A' :: B' :: Γ) (A' :: B' :: A :: B :: Γ) := by
  intro X hX
  rcases List.mem_cons.mp hX with rfl | hx1
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases List.mem_cons.mp hx1 with rfl | hx2
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · rcases List.mem_cons.mp hx2 with rfl | hx3
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp hx3 with rfl | hxg
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxg)))

theorem lit_false_elim {α : E0} {r k : Nat} {Δ Γ : List InfForm}
    (hd : InfProof α r k Δ) (hsub : SubCtx Δ (.lit false :: Γ)) : InfProof α r k Γ := by
  induction hd generalizing Γ with
  | axLit hmem =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · exact .axLit hm
  | and hmem hb1 hn1 hb2 hn2 _ _ ih1 ih2 =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · exact .and hm hb1 hn1 hb2 hn2
        (ih1 (subCtx_swap_head (.lit false) _ hsub))
        (ih2 (subCtx_swap_head (.lit false) _ hsub))
  | or hmem hb hn _ ih =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · exact .or hm hb hn (ih (subCtx_swap_head2 (.lit false) _ _ hsub))
  | all hmem hb hn _ ih =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · exact .all hm hb hn (fun n => ih n (subCtx_swap_head (.lit false) _ hsub))
  | ex hmem hm_le hb hn _ ih =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · exact .ex hm hm_le hb hn (ih (subCtx_swap_head (.lit false) _ hsub))
  | cut hr hrl hb1 hn1 hb2 hn2 _ _ ih1 ih2 =>
    exact .cut hr hrl hb1 hn1 hb2 hn2
      (ih1 (subCtx_swap_head (.lit false) _ hsub))
      (ih2 (subCtx_swap_head (.lit false) _ hsub))
  | bump hk h1b hb hn _ ih =>
    exact .bump hk h1b hb hn (ih hsub)

theorem inv_and_left {α : E0} {r k : Nat} {A B : InfForm} {Δ Γ : List InfForm}
    (hd : InfProof α r k Δ) (hsub : SubCtx Δ (.and A B :: Γ)) :
    InfProof α r k (A :: Γ) := by
  induction hd generalizing Γ with
  | axLit hmem =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · exact .axLit (List.mem_cons_of_mem _ hm)
  | @and _ β1 _ _ A' B' _ hmem hb1 hn1 hb2 hn2 _ _ ih1 ih2 =>
    rcases List.mem_cons.mp (hsub _ hmem) with heq | hm
    · injection heq with hA hB; subst hA; subst hB
      have h1 := ih1 (subCtx_swap_head (.and A' B') A' hsub)
      exact weaken_ord (le_of_lt_e0 hb1) (weaken_ctx h1 (subCtx_contract_head A' Γ))
    · refine .and (List.mem_cons_of_mem _ hm) hb1 hn1 hb2 hn2 ?_ ?_
      · exact weaken_ctx (ih1 (subCtx_swap_head (.and A B) A' hsub)) (subCtx_comm_head A A' Γ)
      · exact weaken_ctx (ih2 (subCtx_swap_head (.and A B) B' hsub)) (subCtx_comm_head A B' Γ)
  | @or _ _ _ A' B' _ hmem hb hn _ ih =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · exact .or (List.mem_cons_of_mem _ hm) hb hn
        (weaken_ctx (ih (subCtx_swap_head2 (.and A B) A' B' hsub)) (subCtx_rot3 A A' B' Γ))
  | @all _ _ _ f' _ hmem hb hn _ ih =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · refine .all (List.mem_cons_of_mem _ hm) hb hn (fun n => ?_)
      exact weaken_ctx (ih n (subCtx_swap_head (.and A B) (f' n) hsub))
        (subCtx_comm_head A (f' n) Γ)
  | @ex _ _ _ _ f' _ hmem hm_le hb hn _ ih =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · refine .ex (List.mem_cons_of_mem _ hm) hm_le hb hn ?_
      exact weaken_ctx (ih (subCtx_swap_head (.and A B) (f' _) hsub))
        (subCtx_comm_head A (f' _) Γ)
  | @cut _ _ _ _ _ C _ hr hrl hb1 hn1 hb2 hn2 _ _ ih1 ih2 =>
    refine .cut hr hrl hb1 hn1 hb2 hn2 ?_ ?_
    · exact weaken_ctx (ih1 (subCtx_swap_head (.and A B) C hsub)) (subCtx_comm_head A C Γ)
    · exact weaken_ctx (ih2 (subCtx_swap_head (.and A B) C.neg hsub)) (subCtx_comm_head A C.neg Γ)
  | bump hk h1b hb hn _ ih =>
    exact .bump hk h1b hb hn (ih hsub)

theorem inv_and_right {α : E0} {r k : Nat} {A B : InfForm} {Δ Γ : List InfForm}
    (hd : InfProof α r k Δ) (hsub : SubCtx Δ (.and A B :: Γ)) :
    InfProof α r k (B :: Γ) := by
  induction hd generalizing Γ with
  | axLit hmem =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · exact .axLit (List.mem_cons_of_mem _ hm)
  | @and _ _ β2 _ A' B' _ hmem hb1 hn1 hb2 hn2 _ _ ih1 ih2 =>
    rcases List.mem_cons.mp (hsub _ hmem) with heq | hm
    · injection heq with hA hB; subst hA; subst hB
      have h2 := ih2 (subCtx_swap_head (.and A' B') B' hsub)
      exact weaken_ord (le_of_lt_e0 hb2) (weaken_ctx h2 (subCtx_contract_head B' Γ))
    · refine .and (List.mem_cons_of_mem _ hm) hb1 hn1 hb2 hn2 ?_ ?_
      · exact weaken_ctx (ih1 (subCtx_swap_head (.and A B) A' hsub)) (subCtx_comm_head B A' Γ)
      · exact weaken_ctx (ih2 (subCtx_swap_head (.and A B) B' hsub)) (subCtx_comm_head B B' Γ)
  | @or _ _ _ A' B' _ hmem hb hn _ ih =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · exact .or (List.mem_cons_of_mem _ hm) hb hn
        (weaken_ctx (ih (subCtx_swap_head2 (.and A B) A' B' hsub)) (subCtx_rot3 B A' B' Γ))
  | @all _ _ _ f' _ hmem hb hn _ ih =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · refine .all (List.mem_cons_of_mem _ hm) hb hn (fun n => ?_)
      exact weaken_ctx (ih n (subCtx_swap_head (.and A B) (f' n) hsub))
        (subCtx_comm_head B (f' n) Γ)
  | @ex _ _ _ _ f' _ hmem hm_le hb hn _ ih =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · refine .ex (List.mem_cons_of_mem _ hm) hm_le hb hn ?_
      exact weaken_ctx (ih (subCtx_swap_head (.and A B) (f' _) hsub))
        (subCtx_comm_head B (f' _) Γ)
  | @cut _ _ _ _ _ C _ hr hrl hb1 hn1 hb2 hn2 _ _ ih1 ih2 =>
    refine .cut hr hrl hb1 hn1 hb2 hn2 ?_ ?_
    · exact weaken_ctx (ih1 (subCtx_swap_head (.and A B) C hsub)) (subCtx_comm_head B C Γ)
    · exact weaken_ctx (ih2 (subCtx_swap_head (.and A B) C.neg hsub)) (subCtx_comm_head B C.neg Γ)
  | bump hk h1b hb hn _ ih =>
    exact .bump hk h1b hb hn (ih hsub)

theorem inv_or {α : E0} {r k : Nat} {A B : InfForm} {Δ Γ : List InfForm}
    (hd : InfProof α r k Δ) (hsub : SubCtx Δ (.or A B :: Γ)) :
    InfProof α r k (A :: B :: Γ) := by
  induction hd generalizing Γ with
  | axLit hmem =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · exact .axLit (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  | @and _ _ _ _ A' B' _ hmem hb1 hn1 hb2 hn2 _ _ ih1 ih2 =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · exact .and (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hb1 hn1 hb2 hn2
        (weaken_ctx (ih1 (subCtx_swap_head (.or A B) A' hsub)) (subCtx_rot21 A B A' Γ))
        (weaken_ctx (ih2 (subCtx_swap_head (.or A B) B' hsub)) (subCtx_rot21 A B B' Γ))
  | @or _ β _ A' B' _ hmem hb hn _ ih =>
    rcases List.mem_cons.mp (hsub _ hmem) with heq | hm
    · injection heq with hA hB; subst hA; subst hB
      have h1 := ih (subCtx_swap_head2 (.or A' B') A' B' hsub)
      refine weaken_ord (le_of_lt_e0 hb) (weaken_ctx h1 ?_)
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hx1
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp hx1 with rfl | hx2
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact hx2
    · exact .or (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hb hn
        (weaken_ctx (ih (subCtx_swap_head2 (.or A B) A' B' hsub)) (subCtx_rot22 A B A' B' Γ))
  | @all _ _ _ f' _ hmem hb hn _ ih =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · exact .all (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hb hn (fun n =>
        weaken_ctx (ih n (subCtx_swap_head (.or A B) (f' n) hsub)) (subCtx_rot21 A B (f' n) Γ))
  | @ex _ _ _ _ f' _ hmem hm_le hb hn _ ih =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · exact .ex (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hm_le hb hn
        (weaken_ctx (ih (subCtx_swap_head (.or A B) (f' _) hsub)) (subCtx_rot21 A B (f' _) Γ))
  | @cut _ _ _ _ _ C _ hr hrl hb1 hn1 hb2 hn2 _ _ ih1 ih2 =>
    exact .cut hr hrl hb1 hn1 hb2 hn2
      (weaken_ctx (ih1 (subCtx_swap_head (.or A B) C hsub)) (subCtx_rot21 A B C Γ))
      (weaken_ctx (ih2 (subCtx_swap_head (.or A B) C.neg hsub)) (subCtx_rot21 A B C.neg Γ))
  | bump hk h1b hb hn _ ih =>
    exact .bump hk h1b hb hn (ih hsub)

theorem inv_all {α : E0} {r k : Nat} {f : Nat → InfForm} {Δ Γ : List InfForm}
    (hd : InfProof α r k Δ) (hsub : SubCtx Δ (.all f :: Γ)) (m : Nat) :
    InfProof α r (max k m) (f m :: Γ) := by
  induction hd generalizing Γ m with
  | axLit hmem =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · exact .axLit (List.mem_cons_of_mem _ hm)
  | @and _ _ _ k0 A' B' _ hmem hb1 hn1 hb2 hn2 _ _ ih1 ih2 =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · have hk_le : k0 ≤ max k0 m := Nat.le_max_left _ _
      refine .and (List.mem_cons_of_mem _ hm)
        hb1 (Nat.le_trans hn1 hk_le) hb2 (Nat.le_trans hn2 hk_le) ?_ ?_
      · exact weaken_ctx (ih1 (subCtx_swap_head (.all f) A' hsub) m) (subCtx_comm_head (f m) A' Γ)
      · exact weaken_ctx (ih2 (subCtx_swap_head (.all f) B' hsub) m) (subCtx_comm_head (f m) B' Γ)
  | @or _ _ k0 A' B' _ hmem hb hn _ ih =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · have hk_le : k0 ≤ max k0 m := Nat.le_max_left _ _
      exact .or (List.mem_cons_of_mem _ hm) hb (Nat.le_trans hn hk_le)
        (weaken_ctx (ih (subCtx_swap_head2 (.all f) A' B' hsub) m) (subCtx_rot3 (f m) A' B' Γ))
  | @all _ β' k0 f' _ hmem hb hn _ ih =>
    rcases List.mem_cons.mp (hsub _ hmem) with heq | hm
    · injection heq with hf; subst hf
      have h1 := ih m (subCtx_swap_head (.all f') (f' m) hsub) m
      have hmax : max (max k0 m) m = max k0 m :=
        Nat.max_eq_left (Nat.le_max_right _ _)
      rw [hmax] at h1
      exact weaken_ord (le_of_lt_e0 (hb m)) (weaken_ctx h1 (subCtx_contract_head (f' m) Γ))
    · refine .all (List.mem_cons_of_mem _ hm) hb (fun n => ?_) (fun n => ?_)
      · exact Nat.le_trans (hn n) (by omega)
      · have h1 := ih n (subCtx_swap_head (.all f) (f' n) hsub) m
        have hmax : max (max k0 n) m = max (max k0 m) n := by omega
        rw [hmax] at h1
        exact weaken_ctx h1 (subCtx_comm_head (f m) (f' n) Γ)
  | @ex _ _ k0 _ f' _ hmem hm_le hb hn _ ih =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · have hk_le : k0 ≤ max k0 m := Nat.le_max_left _ _
      refine .ex (List.mem_cons_of_mem _ hm) (Nat.le_trans hm_le hk_le)
        hb (Nat.le_trans hn hk_le) ?_
      exact weaken_ctx (ih (subCtx_swap_head (.all f) (f' _) hsub) m)
        (subCtx_comm_head (f m) (f' _) Γ)
  | @cut _ _ _ _ k0 C _ hr hrl hb1 hn1 hb2 hn2 _ _ ih1 ih2 =>
    have hk_le : k0 ≤ max k0 m := Nat.le_max_left _ _
    refine .cut hr hrl hb1 (Nat.le_trans hn1 hk_le) hb2 (Nat.le_trans hn2 hk_le) ?_ ?_
    · exact weaken_ctx (ih1 (subCtx_swap_head (.all f) C hsub) m) (subCtx_comm_head (f m) C Γ)
    · exact weaken_ctx (ih2 (subCtx_swap_head (.all f) C.neg hsub) m)
        (subCtx_comm_head (f m) C.neg Γ)
  | @bump _ _ k0 _ hk h1b hb hn _ ih =>
    have hk_le : k0 ≤ max k0 m := Nat.le_max_left _ _
    have h1 := weaken_param (ih hsub m) max_stepParam_le
    exact .bump (Nat.le_trans hk hk_le) h1b hb (Nat.le_trans hn hk_le) h1

/-! ### Iterated `bump` and Cut-Free Identity `tautology` -/

theorem bump_iter {β : E0} {r : Nat} (h1b : (1 : E0) ≤ β) :
    (d : Nat) → {k : Nat} → {Γ : List InfForm} →
    1 ≤ k → norm β + d ≤ k →
    InfProof β r (iterStepParam d k) Γ →
    InfProof (addNat β d) r k Γ
  | 0,     _, _, _, _, hd => hd
  | d + 1, k, _, hk, hnorm, hd => by
    rw [iterStepParam_succ_right d k] at hd
    have ih := bump_iter h1b d (stepParam_pos hk)
      (Nat.le_trans (by omega) (le_stepParam k)) hd
    refine .bump hk (one_le_addNat_of_one_le h1b d) (lt_add_one _) ?_ ih
    have := norm_addNat_le β d
    omega

theorem tautology {r : Nat} {A : InfForm} (hr : RankLe r A) :
    ∀ {k : Nat} {Γ : List InfForm},
    2 * r + 2 ≤ k → A.neg ∈ Γ → A ∈ Γ →
    InfProof (ofNat (2 * r + 1)) 0 k Γ := by
  induction hr with
  | lit _ b =>
    intro k Γ _ hneg hpos
    cases b with
    | true => exact .axLit hpos
    | false => exact .axLit hneg
  | @and r0 _ _ _ _ ih1 ih2 =>
    intro k Γ hk hneg hpos
    refine .or hneg (ofNat_strictMono (m := 2 * r0 + 2) (by omega))
      (by rw [norm_ofNat]; omega) ?_
    refine .and (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpos))
      (ofNat_strictMono (m := 2 * r0 + 1) (by omega)) (by rw [norm_ofNat]; omega)
      (ofNat_strictMono (m := 2 * r0 + 1) (by omega)) (by rw [norm_ofNat]; omega) ?_ ?_
    · exact ih1 (by omega)
        (List.mem_cons_of_mem _ List.mem_cons_self)
        List.mem_cons_self
    · exact ih2 (by omega)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        List.mem_cons_self
  | @or r0 _ _ _ _ ih1 ih2 =>
    intro k Γ hk hneg hpos
    refine .or hpos (ofNat_strictMono (m := 2 * r0 + 2) (by omega))
      (by rw [norm_ofNat]; omega) ?_
    refine .and (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hneg))
      (ofNat_strictMono (m := 2 * r0 + 1) (by omega)) (by rw [norm_ofNat]; omega)
      (ofNat_strictMono (m := 2 * r0 + 1) (by omega)) (by rw [norm_ofNat]; omega) ?_ ?_
    · exact ih1 (by omega)
        List.mem_cons_self
        (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact ih2 (by omega)
        List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  | @all r0 _ _ ihf =>
    intro k Γ hk hneg hpos
    refine .all hpos (fun _ => ofNat_strictMono (m := 2 * r0 + 2) (by omega))
      (fun n => by rw [norm_ofNat]; omega) (fun n => ?_)
    refine .ex (List.mem_cons_of_mem _ hneg) (Nat.le_max_right k n)
      (ofNat_strictMono (m := 2 * r0 + 1) (by omega))
      (by rw [norm_ofNat]; omega) ?_
    exact ihf n (by omega)
      List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self)
  | @ex r0 _ _ ihf =>
    intro k Γ hk hneg hpos
    refine .all hneg (fun _ => ofNat_strictMono (m := 2 * r0 + 2) (by omega))
      (fun n => by rw [norm_ofNat]; omega) (fun n => ?_)
    refine .ex (List.mem_cons_of_mem _ hpos) (Nat.le_max_right k n)
      (ofNat_strictMono (m := 2 * r0 + 1) (by omega))
      (by rw [norm_ofNat]; omega) ?_
    exact ihf n (by omega)
      (List.mem_cons_of_mem _ List.mem_cons_self)
      List.mem_cons_self

/-! ## 3. Asymmetric Universal/Existential Reduction & Cut-Elimination -/

theorem reduce_all {μ β : E0} {r r0 k : Nat} {f : Nat → InfForm} {Δ Γ : List InfForm}
    (hr0 : r0 < r) (hf_rank : ∀ n : Nat, RankLe r0 (f n))
    (hd2 : InfProof β r k Δ)
    (hk : 2 ≤ k) (hμ : norm μ ≤ k)
    (hd1 : InfProof (omegaPow μ) r k (.all f :: Γ))
    (hble : β ≤ omegaPow μ)
    (hsub : SubCtx Δ ((InfForm.all f).neg :: Γ)) :
    InfProof (omegaPow μ + β) r k Γ := by
  induction hd2 generalizing Γ with
  | axLit hmem =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · exact .axLit hm
  | @and _ β1 β2 k0 A' B' _ hmem hb1 hn1 hb2 hn2 _ _ ih1 ih2 =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · have hb1_om : β1 < omegaPow μ := lt_of_lt_of_le_e0 hb1 hble
      have hb2_om : β2 < omegaPow μ := lt_of_lt_of_le_e0 hb2 hble
      refine .and hm
        (omegaPow_add_lt_right hb1_om hble hb1)
        (norm_omegaPow_add_of_lt (by omega) hb1_om hμ hn1)
        (omegaPow_add_lt_right hb2_om hble hb2)
        (norm_omegaPow_add_of_lt (by omega) hb2_om hμ hn2) ?_ ?_
      · exact ih1 hk hμ (weaken_ctx hd1 (subCtx_insert_second (.all f) A' Γ))
          (le_of_lt_e0 hb1_om) (subCtx_swap_head (InfForm.all f).neg A' hsub)
      · exact ih2 hk hμ (weaken_ctx hd1 (subCtx_insert_second (.all f) B' Γ))
          (le_of_lt_e0 hb2_om) (subCtx_swap_head (InfForm.all f).neg B' hsub)
  | @or _ β1 k0 A' B' _ hmem hb1 hn1 _ ih =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · have hb1_om : β1 < omegaPow μ := lt_of_lt_of_le_e0 hb1 hble
      refine .or hm
        (omegaPow_add_lt_right hb1_om hble hb1)
        (norm_omegaPow_add_of_lt (by omega) hb1_om hμ hn1) ?_
      exact ih hk hμ (weaken_ctx hd1 (subCtx_insert_second2 (.all f) A' B' Γ))
        (le_of_lt_e0 hb1_om) (subCtx_swap_head2 (InfForm.all f).neg A' B' hsub)
  | @all _ βf k0 f' _ hmem hb hn _ ih =>
    rcases List.mem_cons.mp (hsub _ hmem) with hbad | hm
    · cases hbad
    · refine .all hm
        (fun n => omegaPow_add_lt_right (lt_of_lt_of_le_e0 (hb n) hble) hble (hb n))
        (fun n => norm_omegaPow_add_of_lt (by omega) (lt_of_lt_of_le_e0 (hb n) hble)
          (Nat.le_trans hμ (Nat.le_max_left _ _)) (hn n))
        (fun n => ?_)
      have hd1_n := weaken_param hd1 (Nat.le_max_left k0 n)
      exact ih n (by omega) (Nat.le_trans hμ (Nat.le_max_left _ _))
        (weaken_ctx hd1_n (subCtx_insert_second (.all f) (f' n) Γ))
        (le_of_lt_e0 (lt_of_lt_of_le_e0 (hb n) hble))
        (subCtx_swap_head (InfForm.all f).neg (f' n) hsub)
  | @ex β0 β1 k0 m g _ hmem hm_le hb1 hn1 _ ih =>
    have hb1_om : β1 < omegaPow μ := lt_of_lt_of_le_e0 hb1 hble
    rcases List.mem_cons.mp (hsub _ hmem) with heq | hm
    · change InfForm.ex g = InfForm.ex (fun n => (f n).neg) at heq
      injection heq with hg; subst hg
      have he2 : InfProof (omegaPow μ + β1) r k0 ((f m).neg :: Γ) :=
        ih hk hμ (weaken_ctx hd1 (subCtx_insert_second (.all f) (f m).neg Γ))
          (le_of_lt_e0 hb1_om)
          (subCtx_swap_head (InfForm.all f).neg (f m).neg hsub)
      have he1_raw := inv_all hd1 (SubCtx.refl _) m
      rw [Nat.max_eq_left hm_le] at he1_raw
      have hb0_pos : (0 : E0) < β0 := lt_of_le_of_lt_e0 (zero_le β1) hb1
      exact .cut hr0 (hf_rank m)
        (omegaPow_lt_add_pos hble hb0_pos)
        (by rw [norm_omegaPow]; omega)
        (omegaPow_add_lt_right hb1_om hble hb1)
        (norm_omegaPow_add_of_lt (by omega) hb1_om hμ hn1)
        he1_raw he2
    · refine .ex hm hm_le
        (omegaPow_add_lt_right hb1_om hble hb1)
        (norm_omegaPow_add_of_lt (by omega) hb1_om hμ hn1) ?_
      exact ih hk hμ (weaken_ctx hd1 (subCtx_insert_second (.all f) (g m) Γ))
        (le_of_lt_e0 hb1_om)
        (subCtx_swap_head (InfForm.all f).neg (g m) hsub)
  | @cut _ β1 β2 _ k0 C _ hr hrl hb1 hn1 hb2 hn2 _ _ ih1 ih2 =>
    have hb1_om : β1 < omegaPow μ := lt_of_lt_of_le_e0 hb1 hble
    have hb2_om : β2 < omegaPow μ := lt_of_lt_of_le_e0 hb2 hble
    refine .cut hr hrl
      (omegaPow_add_lt_right hb1_om hble hb1)
      (norm_omegaPow_add_of_lt (by omega) hb1_om hμ hn1)
      (omegaPow_add_lt_right hb2_om hble hb2)
      (norm_omegaPow_add_of_lt (by omega) hb2_om hμ hn2) ?_ ?_
    · exact ih1 hk hμ (weaken_ctx hd1 (subCtx_insert_second (.all f) C Γ))
        (le_of_lt_e0 hb1_om) (subCtx_swap_head (InfForm.all f).neg C hsub)
    · exact ih2 hk hμ (weaken_ctx hd1 (subCtx_insert_second (.all f) C.neg Γ))
        (le_of_lt_e0 hb2_om) (subCtx_swap_head (InfForm.all f).neg C.neg hsub)
  | @bump _ β1 k0 _ hk1 _ hb1 hn1 _ ih =>
    have hb1_om : β1 < omegaPow μ := lt_of_lt_of_le_e0 hb1 hble
    have hk_sp : k0 ≤ stepParam k0 := le_stepParam k0
    have hd1_sp := weaken_param hd1 hk_sp
    have hprem := ih (Nat.le_trans hk hk_sp) (Nat.le_trans hμ hk_sp) hd1_sp
      (le_of_lt_e0 hb1_om) hsub
    exact .bump hk1 (one_le_omegaPow_add μ β1)
      (omegaPow_add_lt_right hb1_om hble hb1)
      (norm_omegaPow_add_of_lt hk1 hb1_om hμ hn1)
      hprem

/-- Eliminate one rank of cuts (`r + 1 → r`) at cost `α ↦ ω^α`. -/
theorem lower_once {α : E0} {r k : Nat} {Γ : List InfForm}
    (hd : InfProof α (r + 1) k Γ) (hk : 2 ≤ k) :
    InfProof (omegaPow α) r k Γ := by
  induction hd with
  | axLit hmem => exact .axLit hmem
  | and hmem hb1 hn1 hb2 hn2 _ _ ih1 ih2 =>
    refine .and hmem (omegaPow_lt_omegaPow hb1) (by rw [norm_omegaPow]; omega)
      (omegaPow_lt_omegaPow hb2) (by rw [norm_omegaPow]; omega) (ih1 hk) (ih2 hk)
  | or hmem hb hn _ ih =>
    exact .or hmem (omegaPow_lt_omegaPow hb) (by rw [norm_omegaPow]; omega) (ih hk)
  | all hmem hb hn _ ih =>
    refine .all hmem (fun n => omegaPow_lt_omegaPow (hb n))
      (fun n => by rw [norm_omegaPow]; have := hn n; omega)
      (fun n => ih n (by omega))
  | ex hmem hm hb hn _ ih =>
    exact .ex hmem hm (omegaPow_lt_omegaPow hb) (by rw [norm_omegaPow]; omega) (ih hk)
  | @bump _ β k0 _ hk1 _ hb hn _ ih =>
    exact .bump hk1 (one_le_omegaPow β) (omegaPow_lt_omegaPow hb)
      (by rw [norm_omegaPow]; omega) (ih (Nat.le_trans hk (le_stepParam k0)))
  | @cut δ β1 β2 r' k0 A Γ0 hr hrl hb1 hn1 hb2 hn2 _ _ ih1 ih2 =>
    have e1 := ih1 hk
    have e2 := ih2 hk
    by_cases hr_lt : r' < r
    · exact .cut hr_lt hrl
        (omegaPow_lt_omegaPow hb1) (by rw [norm_omegaPow]; omega)
        (omegaPow_lt_omegaPow hb2) (by rw [norm_omegaPow]; omega)
        e1 e2
    · have hr_eq : r' = r := by omega
      subst hr_eq
      let μ := maxE0 β1 β2
      have hμ_lt : μ < δ := maxE0_lt hb1 hb2
      have hμ_norm : norm μ ≤ k0 := norm_maxE0_le hn1 hn2
      have d1 : InfProof (omegaPow μ) r' k0 (A :: Γ0) :=
        weaken_ord (omegaPow_le_omegaPow (le_maxE0_left β1 β2)) e1
      have d2 : InfProof (omegaPow μ) r' k0 (A.neg :: Γ0) :=
        weaken_ord (omegaPow_le_omegaPow (le_maxE0_right β1 β2)) e2
      cases hrl with
      | lit _ b =>
        cases b with
        | true =>
          exact weaken_ord (le_of_lt_e0 (omegaPow_lt_omegaPow hμ_lt))
            (lit_false_elim d2 (SubCtx.refl _))
        | false =>
          exact weaken_ord (le_of_lt_e0 (omegaPow_lt_omegaPow hμ_lt))
            (lit_false_elim d1 (SubCtx.refl _))
      | @and r0 B C hB hC =>
        have d1B := inv_and_left d1 (SubCtx.refl _)
        have d1C := inv_and_right d1 (SubCtx.refl _)
        have d2BC := inv_or d2 (SubCtx.refl _)
        have cut1 : InfProof (omegaPow μ + 1) (r0 + 1) k0 (C.neg :: Γ0) :=
          .cut (Nat.lt_succ_self r0) hB
            (lt_add_one _) (by rw [norm_omegaPow]; omega)
            (lt_add_one _) (by rw [norm_omegaPow]; omega)
            (weaken_ctx d1B (subCtx_insert_second B C.neg Γ0))
            d2BC
        exact .cut (Nat.lt_succ_self r0) hC
          (omegaPow_lt_omegaPow hμ_lt) (by rw [norm_omegaPow]; omega)
          (omegaPow_add_one_lt hμ_lt) (norm_omegaPow_add_one hk hμ_norm)
          d1C cut1
      | @or r0 B C hB hC =>
        have d2B := inv_and_left d2 (SubCtx.refl _)
        have d2C := inv_and_right d2 (SubCtx.refl _)
        have d1BC := inv_or d1 (SubCtx.refl _)
        have cut1 : InfProof (omegaPow μ + 1) (r0 + 1) k0 (C :: Γ0) :=
          .cut (Nat.lt_succ_self r0) hB
            (lt_add_one _) (by rw [norm_omegaPow]; omega)
            (lt_add_one _) (by rw [norm_omegaPow]; omega)
            d1BC
            (weaken_ctx d2B (subCtx_insert_second B.neg C Γ0))
        exact .cut (Nat.lt_succ_self r0) hC
          (omegaPow_add_one_lt hμ_lt) (norm_omegaPow_add_one hk hμ_norm)
          (omegaPow_lt_omegaPow hμ_lt) (by rw [norm_omegaPow]; omega)
          cut1 d2C
      | @all r0 f hf =>
        have hred := reduce_all (Nat.lt_succ_self r0) hf d2 hk hμ_norm d1
          (le_refl_e0 _) (SubCtx.refl _)
        exact weaken_ord (le_of_lt_e0 (omegaPow_double_lt hμ_lt)) hred
      | @ex r0 f hf =>
        have hfn_rank : ∀ n : Nat, RankLe r0 ((f n).neg) := fun n => RankLe_neg (hf n)
        have hd1_sub : SubCtx (.ex f :: Γ0) ((InfForm.all (fun n => (f n).neg)).neg :: Γ0) := by
          have heq : (InfForm.all (fun n => (f n).neg)).neg = InfForm.ex f := by
            simp [InfForm.neg]
          rw [heq]
          exact SubCtx.refl _
        have hred := reduce_all (Nat.lt_succ_self r0) hfn_rank d1 hk hμ_norm d2
          (le_refl_e0 _) hd1_sub
        exact weaken_ord (le_of_lt_e0 (omegaPow_double_lt hμ_lt)) hred

/-- Full cut-elimination: eliminate all cuts of rank `< r` at cost `iterOmegaPow r α`. -/
theorem cut_elim : (r : Nat) → {α : E0} → {k : Nat} → {Γ : List InfForm} →
    2 ≤ k → InfProof α r k Γ → InfProof (iterOmegaPow r α) 0 k Γ
  | 0,     _, _, _, _,  hd => hd
  | r + 1, _, _, _, hk, hd => cut_elim r hk (lower_once hd hk)

end BeeperPA.CutElim
