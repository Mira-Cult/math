import Stair28ToHardy.RadixOps2PA

/-!
# `Blocks7`, `Len7`, `Tile7`, `Take7`, and `Paid7` Inside `BeeperPA.Spec.PA`

Formalizes the radix-7 block encoding of words and the queue rotation / periodic tiling
algebra (`Stair28/Queue.lean` and `Stair28/Word.lean`) inside `BeeperPA.Spec.PA`:
- `Blocks7 (w out)`: radix-7 block encoding `blocks w` (`d :: ds ↦ X^d ++ P :: blocks ds`),
- `Len7 (xs n)`: digit length of `Nz7` radix-7 tapes,
- `Tile7 (q n out)`: `n`-fold repetition `tile q n`,
- `Take7 (n xs out)`: prefix of length `n`,
- `Paid7 (n q q1 q2)`: `n` paid queue rotations, with `paid7_tape` and `paid7_periodic`.
-/
namespace Stair28ToHardy.BlocksPaidPA

open BeeperPA.Spec.PA
open PAKit.ND PAKit.Code PAKit.Horn
open Stair28ToHardy.Radix7Tape Stair28ToHardy.GuardStepPA
open Stair28ToHardy.WormOpsPA Stair28ToHardy.BattleOpsPA
open Stair28ToHardy.PlanCyclePA Stair28ToHardy.CycleCandPA
open Stair28ToHardy.RadixOpsPA Stair28ToHardy.RadixOps2PA
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## 0. Small Shared Helpers -/

theorem tagT_subst (k : Nat) (a : Term) (x : Nat) (s : Term) :
    (tagT k a).subst x s = tagT k (a.subst x s) := by
  simp only [tagT, pairT_subst, term_subst_num]

theorem mem_tagT_vars {k : Nat} {a : Term} {u : Nat} (h : u ∈ (tagT k a).vars) : u ∈ a.vars := by
  rcases (pairT_vars (.num k) a u).mp h with h1 | h2
  · rw [term_vars_num] at h1; exact nomatch h1
  · exact h2

theorem not_mem_tagT_vars {k u : Nat} {a : Term} (ha : u ∉ a.vars) : u ∉ (tagT k a).vars :=
  fun hm => ha (mem_tagT_vars hm)

theorem termOutside_tagT {lo hi : Nat} (k : Nat) {a : Term} (ha : TermOutside lo hi a) :
    TermOutside lo hi (tagT k a) := fun x hx => ha x (mem_tagT_vars hx)

theorem tagT_congr {Γ : List Form} (k : Nat) {a b : Term} (h : Prov Γ (.eq a b)) :
    Prov Γ (.eq (tagT k a) (tagT k b)) :=
  pair_congr (eqRefl _) h

theorem mem_consT_vars {a b : Term} {u : Nat} (h : u ∈ (consT a b).vars) :
    u ∈ a.vars ∨ u ∈ b.vars := by
  simpa [consT, Term.vars] using (pairT_vars (.succ a) (.succ b) u).mp h

theorem allE_outside {Γ : List Form} {lo hi : Nat} (x : Nat) (t : Term) (φ : Form)
    (hb : AllBoundIn lo hi φ) (ht : TermOutside lo hi t) (h : Prov Γ (.all x φ)) :
    Prov Γ (φ.subst x t) :=
  allE x t φ (safe_of_boundIn_outside hb ht) h

theorem rev7_boundIn (xs out : Term) : AllBoundIn 800 906 (Rev7 xs out) :=
  rev7Acc_boundIn xs .zero out

theorem rev7_freeVars (xs out : Term) (u : Nat) (h : u ∈ (Rev7 xs out).freeVars) :
    u ∈ xs.vars ∨ u ∈ out.vars := by
  rcases rev7Acc_freeVars xs .zero out u h with h1 | h2 | h3
  · exact Or.inl h1
  · simp [Term.vars] at h2
  · exact Or.inr h3

theorem rev7_not_free {xs out : Term} {u : Nat} (h1 : u ∉ xs.vars) (h2 : u ∉ out.vars) :
    u ∉ (Rev7 xs out).freeVars := fun hm =>
  (rev7_freeVars xs out u hm).elim h1 h2

theorem rev7_subst (xs out : Term) (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (Rev7 xs out).subst v s = Rev7 (xs.subst v s) (out.subst v s) := by
  unfold Rev7; rw [rev7Acc_subst xs .zero out v hv s]; rfl

theorem rev7_nil {Γ : List Form} : Prov Γ (Rev7 .zero .zero) :=
  rev7Acc_nil tb0

theorem termOutside_push7 {lo hi : Nat} (d : Nat) {t : Term} (ht : TermOutside lo hi t) :
    TermOutside lo hi (push7 d t) := fun x hx => by
  simp only [push7, radix, Term.vars, term_vars_num, List.mem_append, List.not_mem_nil, false_or] at hx
  exact ht x hx

theorem termOutside_consT {lo hi : Nat} {a b : Term} (ha : TermOutside lo hi a) (hb : TermOutside lo hi b) :
    TermOutside lo hi (consT a b) := fun x hx =>
  (mem_consT_vars hx).elim (ha x) (hb x)

theorem not_mem_freeVars_lt {u : Nat} {a b : Term} (ha : u ∉ a.vars) (hb : u ∉ b.vars) :
    u ∉ (Form.lt a b).freeVars := by
  intro hm; simp only [Form.freeVars, List.mem_append] at hm; exact hm.elim ha hb

theorem tagT_inj_same {Γ : List Form} {k : Nat} {a b : Term}
    (h : Prov Γ (.eq (tagT k a) (tagT k b))) : Prov Γ (.eq a b) :=
  andER (pair_inj h)

theorem tagT_ne_of_ne {Γ : List Form} {k1 k2 : Nat} (hne : k1 ≠ k2) {a b : Term} :
    Prov Γ (.neg (.eq (tagT k1 a) (tagT k2 b))) :=
  negI (negE (num_ne hne) (andEL (pair_inj assumeHead)))

theorem add_succ_eq_succ_add {Γ : List Form} (a b : Term) :
    Prov Γ (.eq (.add a (.succ b)) (.add (.succ a) b)) :=
  eqTrans (addSucc a b) (eqSymm (succAdd a b))

/-- Close a 6-argument theorem proved on `.var 700 .. .var 705` and instantiate at any `TermBelow 800` terms. -/
theorem close_inst6 {Γ : List Form} (f : Term → Term → Term → Term → Term → Term → Form)
    (hB : ∀ a b c d e g, AllBoundIn 800 906 (f a b c d e g))
    (hSub : ∀ a b c d e g v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (f a b c d e g).subst v s = f (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s) (g.subst v s))
    {t1 t2 t3 t4 t5 t6 : Term} (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2) (ht3 : TermBelow 800 t3)
    (ht4 : TermBelow 800 t4) (ht5 : TermBelow 800 t5) (ht6 : TermBelow 800 t6)
    (h : Prov [] (f (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705))) :
    Prov Γ (f t1 t2 t3 t4 t5 t6) := by
  have hAll : Prov [] (.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705
      (f (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705)))))))) :=
    allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _)
      (allI 703 (freshInCtx_nil _) (allI 704 (freshInCtx_nil _) (allI 705 (freshInCtx_nil _) h)))))
  have hHigh : Prov [] (.all 940 (.all 941 (.all 942 (.all 943 (.all 944 (.all 945
      (f (.var 940) (.var 941) (.var 942) (.var 943) (.var 944) (.var 945)))))))) := by
    refine allI 940 (freshInCtx_nil _) (allI 941 (freshInCtx_nil _) (allI 942 (freshInCtx_nil _)
      (allI 943 (freshInCtx_nil _) (allI 944 (freshInCtx_nil _) (allI 945 (freshInCtx_nil _) ?_)))))
    have e1 := allE_outside (lo := 701) (hi := 906) 700 (.var 940) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _)))))))
      (termOutside_var_ge (by omega)) hAll
    simp only [Form.subst, show (701 : Nat) ≠ 700 by decide, show (702 : Nat) ≠ 700 by decide, show (703 : Nat) ≠ 700 by decide,
      show (704 : Nat) ≠ 700 by decide, show (705 : Nat) ≠ 700 by decide, ↓reduceIte, hSub _ _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst] at e1
    have e2 := allE_outside (lo := 702) (hi := 906) 701 (.var 941) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _))))))
      (termOutside_var_ge (by omega)) e1
    simp only [Form.subst, show (702 : Nat) ≠ 701 by decide, show (703 : Nat) ≠ 701 by decide, show (704 : Nat) ≠ 701 by decide,
      show (705 : Nat) ≠ 701 by decide, show (940 : Nat) ≠ 701 by decide, ↓reduceIte, hSub _ _ _ _ _ _ 701 (Or.inl (by decide)), Term.subst] at e2
    have e3 := allE_outside (lo := 703) (hi := 906) 702 (.var 942) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _)))))
      (termOutside_var_ge (by omega)) e2
    simp only [Form.subst, show (703 : Nat) ≠ 702 by decide, show (704 : Nat) ≠ 702 by decide, show (705 : Nat) ≠ 702 by decide,
      show (940 : Nat) ≠ 702 by decide, show (941 : Nat) ≠ 702 by decide, ↓reduceIte, hSub _ _ _ _ _ _ 702 (Or.inl (by decide)), Term.subst] at e3
    have e4 := allE_outside (lo := 704) (hi := 906) 703 (.var 943) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _))))
      (termOutside_var_ge (by omega)) e3
    simp only [Form.subst, show (704 : Nat) ≠ 703 by decide, show (705 : Nat) ≠ 703 by decide, show (940 : Nat) ≠ 703 by decide,
      show (941 : Nat) ≠ 703 by decide, show (942 : Nat) ≠ 703 by decide, ↓reduceIte, hSub _ _ _ _ _ _ 703 (Or.inl (by decide)), Term.subst] at e4
    have e5 := allE_outside (lo := 705) (hi := 906) 704 (.var 944) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _)))
      (termOutside_var_ge (by omega)) e4
    simp only [Form.subst, show (705 : Nat) ≠ 704 by decide, show (940 : Nat) ≠ 704 by decide, show (941 : Nat) ≠ 704 by decide,
      show (942 : Nat) ≠ 704 by decide, show (943 : Nat) ≠ 704 by decide, ↓reduceIte, hSub _ _ _ _ _ _ 704 (Or.inl (by decide)), Term.subst] at e5
    have e6 := allE_outside (lo := 800) (hi := 906) 705 (.var 945) _ (hB _ _ _ _ _ _)
      (termOutside_var_ge (by omega)) e5
    simp only [show (940 : Nat) ≠ 705 by decide, show (941 : Nat) ≠ 705 by decide, show (942 : Nat) ≠ 705 by decide,
      show (943 : Nat) ≠ 705 by decide, show (944 : Nat) ≠ 705 by decide, ↓reduceIte, hSub _ _ _ _ _ _ 705 (Or.inl (by decide)), Term.subst] at e6
    exact e6
  have i1 := allE_below (lo := 800) (hi := 946) 940 t1 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _)))))))
    ht1 (ofDerives (Γ := Γ) hHigh)
  simp only [Form.subst, show (941 : Nat) ≠ 940 by decide, show (942 : Nat) ≠ 940 by decide, show (943 : Nat) ≠ 940 by decide,
    show (944 : Nat) ≠ 940 by decide, show (945 : Nat) ≠ 940 by decide, ↓reduceIte, hSub _ _ _ _ _ _ 940 (Or.inr (by decide)), Term.subst] at i1
  have i2 := allE_below (lo := 800) (hi := 946) 941 t2 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _)))))) ht2 i1
  simp only [Form.subst, show (942 : Nat) ≠ 941 by decide, show (943 : Nat) ≠ 941 by decide, show (944 : Nat) ≠ 941 by decide,
    show (945 : Nat) ≠ 941 by decide, ↓reduceIte, hSub _ _ _ _ _ _ 941 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t1 941 t2 (termBelow_not_mem ht1 (by omega))] at i2
  have i3 := allE_below (lo := 800) (hi := 946) 942 t3 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _))))) ht3 i2
  simp only [Form.subst, show (943 : Nat) ≠ 942 by decide, show (944 : Nat) ≠ 942 by decide, show (945 : Nat) ≠ 942 by decide,
    ↓reduceIte, hSub _ _ _ _ _ _ 942 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t1 942 t3 (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t2 942 t3 (termBelow_not_mem ht2 (by omega))] at i3
  have i4 := allE_below (lo := 800) (hi := 946) 943 t4 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _)))) ht4 i3
  simp only [Form.subst, show (944 : Nat) ≠ 943 by decide, show (945 : Nat) ≠ 943 by decide, ↓reduceIte,
    hSub _ _ _ _ _ _ 943 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t1 943 t4 (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t2 943 t4 (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free t3 943 t4 (termBelow_not_mem ht3 (by omega))] at i4
  have i5 := allE_below (lo := 800) (hi := 946) 944 t5 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _))) ht5 i4
  simp only [Form.subst, show (945 : Nat) ≠ 944 by decide, ↓reduceIte, hSub _ _ _ _ _ _ 944 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t1 944 t5 (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t2 944 t5 (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free t3 944 t5 (termBelow_not_mem ht3 (by omega)),
    term_subst_of_not_free t4 944 t5 (termBelow_not_mem ht4 (by omega))] at i5
  have i6 := allE_below (lo := 800) (hi := 906) 945 t6 _ (hB _ _ _ _ _ _) ht6 i5
  simp only [↓reduceIte, hSub _ _ _ _ _ _ 945 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t1 945 t6 (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t2 945 t6 (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free t3 945 t6 (termBelow_not_mem ht3 (by omega)),
    term_subst_of_not_free t4 945 t6 (termBelow_not_mem ht4 (by omega)),
    term_subst_of_not_free t5 945 t6 (termBelow_not_mem ht5 (by omega))] at i6
  exact i6

/-- Close a 7-argument theorem proved on `.var 700 .. .var 706` and instantiate at any `TermBelow 800` terms. -/
theorem close_inst7 {Γ : List Form} (f : Term → Term → Term → Term → Term → Term → Term → Form)
    (hB : ∀ a b c d e g h, AllBoundIn 800 906 (f a b c d e g h))
    (hSub : ∀ a b c d e g h v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (f a b c d e g h).subst v s =
        f (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s) (g.subst v s) (h.subst v s))
    {t1 t2 t3 t4 t5 t6 t7 : Term} (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2) (ht3 : TermBelow 800 t3)
    (ht4 : TermBelow 800 t4) (ht5 : TermBelow 800 t5) (ht6 : TermBelow 800 t6) (ht7 : TermBelow 800 t7)
    (h : Prov [] (f (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706))) :
    Prov Γ (f t1 t2 t3 t4 t5 t6 t7) := by
  have hAll : Prov [] (.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706
      (f (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706))))))))) :=
    allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _)
      (allI 703 (freshInCtx_nil _) (allI 704 (freshInCtx_nil _) (allI 705 (freshInCtx_nil _) (allI 706 (freshInCtx_nil _) h))))))
  have hHigh : Prov [] (.all 940 (.all 941 (.all 942 (.all 943 (.all 944 (.all 945 (.all 946
      (f (.var 940) (.var 941) (.var 942) (.var 943) (.var 944) (.var 945) (.var 946))))))))) := by
    refine allI 940 (freshInCtx_nil _) (allI 941 (freshInCtx_nil _) (allI 942 (freshInCtx_nil _)
      (allI 943 (freshInCtx_nil _) (allI 944 (freshInCtx_nil _) (allI 945 (freshInCtx_nil _) (allI 946 (freshInCtx_nil _) ?_))))))
    have e1 := allE_outside (lo := 701) (hi := 906) 700 (.var 940) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _))))))))
      (termOutside_var_ge (by omega)) hAll
    simp only [Form.subst, show (701 : Nat) ≠ 700 by decide, show (702 : Nat) ≠ 700 by decide, show (703 : Nat) ≠ 700 by decide,
      show (704 : Nat) ≠ 700 by decide, show (705 : Nat) ≠ 700 by decide, show (706 : Nat) ≠ 700 by decide,
      ↓reduceIte, hSub _ _ _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst] at e1
    have e2 := allE_outside (lo := 702) (hi := 906) 701 (.var 941) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _)))))))
      (termOutside_var_ge (by omega)) e1
    simp only [Form.subst, show (702 : Nat) ≠ 701 by decide, show (703 : Nat) ≠ 701 by decide, show (704 : Nat) ≠ 701 by decide,
      show (705 : Nat) ≠ 701 by decide, show (706 : Nat) ≠ 701 by decide, show (940 : Nat) ≠ 701 by decide,
      ↓reduceIte, hSub _ _ _ _ _ _ _ 701 (Or.inl (by decide)), Term.subst] at e2
    have e3 := allE_outside (lo := 703) (hi := 906) 702 (.var 942) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _))))))
      (termOutside_var_ge (by omega)) e2
    simp only [Form.subst, show (703 : Nat) ≠ 702 by decide, show (704 : Nat) ≠ 702 by decide, show (705 : Nat) ≠ 702 by decide,
      show (706 : Nat) ≠ 702 by decide, show (940 : Nat) ≠ 702 by decide, show (941 : Nat) ≠ 702 by decide,
      ↓reduceIte, hSub _ _ _ _ _ _ _ 702 (Or.inl (by decide)), Term.subst] at e3
    have e4 := allE_outside (lo := 704) (hi := 906) 703 (.var 943) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _)))))
      (termOutside_var_ge (by omega)) e3
    simp only [Form.subst, show (704 : Nat) ≠ 703 by decide, show (705 : Nat) ≠ 703 by decide, show (706 : Nat) ≠ 703 by decide,
      show (940 : Nat) ≠ 703 by decide, show (941 : Nat) ≠ 703 by decide, show (942 : Nat) ≠ 703 by decide,
      ↓reduceIte, hSub _ _ _ _ _ _ _ 703 (Or.inl (by decide)), Term.subst] at e4
    have e5 := allE_outside (lo := 705) (hi := 906) 704 (.var 944) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _))))
      (termOutside_var_ge (by omega)) e4
    simp only [Form.subst, show (705 : Nat) ≠ 704 by decide, show (706 : Nat) ≠ 704 by decide, show (940 : Nat) ≠ 704 by decide,
      show (941 : Nat) ≠ 704 by decide, show (942 : Nat) ≠ 704 by decide, show (943 : Nat) ≠ 704 by decide,
      ↓reduceIte, hSub _ _ _ _ _ _ _ 704 (Or.inl (by decide)), Term.subst] at e5
    have e6 := allE_outside (lo := 706) (hi := 906) 705 (.var 945) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _)))
      (termOutside_var_ge (by omega)) e5
    simp only [Form.subst, show (706 : Nat) ≠ 705 by decide, show (940 : Nat) ≠ 705 by decide, show (941 : Nat) ≠ 705 by decide,
      show (942 : Nat) ≠ 705 by decide, show (943 : Nat) ≠ 705 by decide, show (944 : Nat) ≠ 705 by decide,
      ↓reduceIte, hSub _ _ _ _ _ _ _ 705 (Or.inl (by decide)), Term.subst] at e6
    have e7 := allE_outside (lo := 800) (hi := 906) 706 (.var 946) _ (hB _ _ _ _ _ _ _)
      (termOutside_var_ge (by omega)) e6
    simp only [show (940 : Nat) ≠ 706 by decide, show (941 : Nat) ≠ 706 by decide, show (942 : Nat) ≠ 706 by decide,
      show (943 : Nat) ≠ 706 by decide, show (944 : Nat) ≠ 706 by decide, show (945 : Nat) ≠ 706 by decide,
      ↓reduceIte, hSub _ _ _ _ _ _ _ 706 (Or.inl (by decide)), Term.subst] at e7
    exact e7
  have i1 := allE_below (lo := 800) (hi := 947) 940 t1 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _))))))))
    ht1 (ofDerives (Γ := Γ) hHigh)
  simp only [Form.subst, show (941 : Nat) ≠ 940 by decide, show (942 : Nat) ≠ 940 by decide, show (943 : Nat) ≠ 940 by decide,
    show (944 : Nat) ≠ 940 by decide, show (945 : Nat) ≠ 940 by decide, show (946 : Nat) ≠ 940 by decide,
    ↓reduceIte, hSub _ _ _ _ _ _ _ 940 (Or.inr (by decide)), Term.subst] at i1
  have i2 := allE_below (lo := 800) (hi := 947) 941 t2 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _))))))) ht2 i1
  simp only [Form.subst, show (942 : Nat) ≠ 941 by decide, show (943 : Nat) ≠ 941 by decide, show (944 : Nat) ≠ 941 by decide,
    show (945 : Nat) ≠ 941 by decide, show (946 : Nat) ≠ 941 by decide, ↓reduceIte,
    hSub _ _ _ _ _ _ _ 941 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t1 941 t2 (termBelow_not_mem ht1 (by omega))] at i2
  have i3 := allE_below (lo := 800) (hi := 947) 942 t3 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _)))))) ht3 i2
  simp only [Form.subst, show (943 : Nat) ≠ 942 by decide, show (944 : Nat) ≠ 942 by decide, show (945 : Nat) ≠ 942 by decide,
    show (946 : Nat) ≠ 942 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ 942 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t1 942 t3 (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t2 942 t3 (termBelow_not_mem ht2 (by omega))] at i3
  have i4 := allE_below (lo := 800) (hi := 947) 943 t4 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _))))) ht4 i3
  simp only [Form.subst, show (944 : Nat) ≠ 943 by decide, show (945 : Nat) ≠ 943 by decide, show (946 : Nat) ≠ 943 by decide,
    ↓reduceIte, hSub _ _ _ _ _ _ _ 943 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t1 943 t4 (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t2 943 t4 (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free t3 943 t4 (termBelow_not_mem ht3 (by omega))] at i4
  have i5 := allE_below (lo := 800) (hi := 947) 944 t5 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _)))) ht5 i4
  simp only [Form.subst, show (945 : Nat) ≠ 944 by decide, show (946 : Nat) ≠ 944 by decide,
    ↓reduceIte, hSub _ _ _ _ _ _ _ 944 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t1 944 t5 (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t2 944 t5 (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free t3 944 t5 (termBelow_not_mem ht3 (by omega)),
    term_subst_of_not_free t4 944 t5 (termBelow_not_mem ht4 (by omega))] at i5
  have i6 := allE_below (lo := 800) (hi := 947) 945 t6 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _))) ht6 i5
  simp only [Form.subst, show (946 : Nat) ≠ 945 by decide, ↓reduceIte,
    hSub _ _ _ _ _ _ _ 945 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t1 945 t6 (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t2 945 t6 (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free t3 945 t6 (termBelow_not_mem ht3 (by omega)),
    term_subst_of_not_free t4 945 t6 (termBelow_not_mem ht4 (by omega)),
    term_subst_of_not_free t5 945 t6 (termBelow_not_mem ht5 (by omega))] at i6
  have i7 := allE_below (lo := 800) (hi := 906) 946 t7 _ (hB _ _ _ _ _ _ _) ht7 i6
  simp only [↓reduceIte, hSub _ _ _ _ _ _ _ 946 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t1 946 t7 (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t2 946 t7 (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free t3 946 t7 (termBelow_not_mem ht3 (by omega)),
    term_subst_of_not_free t4 946 t7 (termBelow_not_mem ht4 (by omega)),
    term_subst_of_not_free t5 946 t7 (termBelow_not_mem ht5 (by omega)),
    term_subst_of_not_free t6 946 t7 (termBelow_not_mem ht6 (by omega))] at i7
  exact i7

/-! ## 1. `Blocks7 (w out)`: Radix-7 Block Encoding of Words -/

/-- Reverse associativity of `Push7`: `Push7 xs ys xy ∧ Push7 ys base yz ∧ Push7 xy base out → Push7 xs yz out`. -/
theorem push7_assoc_rev {Γ : List Form} {xs ys base xy yz out : Term}
    (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys) (hb : TermBelow 800 base)
    (hxy : TermBelow 800 xy) (hyz : TermBelow 800 yz) (ho : TermBelow 800 out)
    (hNzX : Prov Γ (Nz7 xs)) (hNzY : Prov Γ (Nz7 ys))
    (h1 : Prov Γ (Push7 xs ys xy)) (h2 : Prov Γ (Push7 ys base yz)) (h3 : Prov Γ (Push7 xy base out)) :
    Prov Γ (Push7 xs yz out) := by
  have hClosed : Prov Γ (.imp (Nz7 xs) (.imp (Nz7 ys) (.imp (Push7 xs ys xy) (.imp (Push7 ys base yz) (.imp (Push7 xy base out) (Push7 xs yz out)))))) := by
    refine close_inst6 (Γ := Γ)
      (fun x' y' b' xy' yz' o' => .imp (Nz7 x') (.imp (Nz7 y') (.imp (Push7 x' y' xy') (.imp (Push7 y' b' yz') (.imp (Push7 xy' b' o') (Push7 x' yz' o'))))))
      (fun _ _ _ _ _ _ => allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (push7_boundIn _ _ _)
        (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (push7_boundIn _ _ _))))))
      (fun _ _ _ _ _ _ v hv s => by simp only [Form.subst, nz7_subst _ v (by omega), push7_subst_form _ _ _ v (by omega)])
      hxs hys hb hxy hyz ho ?_
    refine impI (impI (impI (impI (impI ?_))))
    let Δ := [Push7 (.var 703) (.var 702) (.var 705), Push7 (.var 701) (.var 702) (.var 704), Push7 (.var 700) (.var 701) (.var 703),
      Nz7 (.var 701), Nz7 (.var 700)]
    have hNzX0 : Prov Δ (Nz7 (.var 700)) := weakHead (weakHead (weakHead (weakHead assumeHead)))
    have hEx : Prov Δ _ := push7_total 600 (by decide) (tbv 700) (tbv 704) ⟨by simp [Term.vars], by simp [Term.vars]⟩ hNzX0
    have hFr600 : FreshInCtx 600 Δ :=
      freshInCtx_cons (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (nz7_not_free (by simp [Term.vars])) (freshInCtx_cons (nz7_not_free (by simp [Term.vars])) (freshInCtx_nil _)))))
    refine exE 600 hFr600 (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) hEx ?_
    let Δ1 := Push7 (.var 700) (.var 704) (.var 600) :: Δ
    have hNzX1 : Prov Δ1 (Nz7 (.var 700)) := weakHead hNzX0
    have hNzY1 : Prov Δ1 (Nz7 (.var 701)) := weakHead (weakHead (weakHead (weakHead assumeHead)))
    have hP600 : Prov Δ1 (Push7 (.var 703) (.var 702) (.var 600)) :=
      push7_assoc (tbv 700) (tbv 701) (tbv 702) (tbv 703) (tbv 704) (tbv 600) hNzX1
        (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead assumeHead)) assumeHead
    have hNzXY : Prov Δ1 (Nz7 (.var 703)) := push7_nz7 (tbv 700) (tbv 701) (tbv 703) hNzX1 hNzY1 (weakHead (weakHead (weakHead assumeHead)))
    have hEq : Prov Δ1 (.eq (.var 600) (.var 705)) :=
      push7_unique (tbv 703) (tbv 702) (tbv 600) (tbv 705) hNzXY hP600 (weakHead assumeHead)
    exact push7_form_congr (to900v 700) (to900v 704) (to900v 600) (to900v 700) (to900v 704) (to900v 705) (eqRefl _) (eqRefl _) hEq assumeHead
  exact impE (impE (impE (impE (impE hClosed hNzX) hNzY) h1) h2) h3

/-- Pure Horn definition of `blocks`:
    - `Blocks7 0 0`
    - `Blocks7 (consT 0 ds) (push7 dP r) ← Blocks7 ds r`
    - `Blocks7 (consT (succ d) ds) (push7 dX r) ← Blocks7 (consT d ds) r` -/
def blocks7Body : HornBody :=
  .or (.pure (.eq (.var hornV) (tup2 .zero .zero)))
  (.or (.ex hv0 (.ex hv1
          (.and (.pure (.eq (.var hornV) (tup2 (consT .zero (.var hv0)) (push7 dP (.var hv1)))))
                (.req (tup2 (.var hv0) (.var hv1))))))
       (.ex hv0 (.ex hv1 (.ex hv2
          (.and (.pure (.eq (.var hornV) (tup2 (consT (.succ (.var hv0)) (.var hv1)) (push7 dX (.var hv2)))))
                (.req (tup2 (consT (.var hv0) (.var hv1)) (.var hv2))))))))

theorem blocks7Body_valid : blocks7Body.Valid [] :=
  ⟨valid_pure_qf rfl (by decide),
   ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    valid_pure_qf rfl (by decide), valid_req (by decide)⟩,
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide,
   valid_pure_qf rfl (by decide), valid_req (by decide)⟩

def Blocks7 (w out : Term) : Form := hornDerivable blocks7Body (tup2 w out)

theorem blocks7_boundIn (w out : Term) : AllBoundIn 800 906 (Blocks7 w out) :=
  hornDerivable_boundIn blocks7Body_valid _

theorem blocks7_freeVars (w out : Term) (u : Nat) (h : u ∈ (Blocks7 w out).freeVars) :
    u ∈ w.vars ∨ u ∈ out.vars :=
  mem_tup2_vars (hornDerivable_freeVars blocks7Body_valid (tup2 w out) u h)

theorem blocks7_not_free {w out : Term} {u : Nat} (h1 : u ∉ w.vars) (h2 : u ∉ out.vars) :
    u ∉ (Blocks7 w out).freeVars := fun hm =>
  (blocks7_freeVars w out u hm).elim h1 h2

theorem blocks7_subst (w out : Term) (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (Blocks7 w out).subst v s = Blocks7 (w.subst v s) (out.subst v s) := by
  unfold Blocks7; rw [hornDerivable_subst blocks7Body_valid (tup2 w out) hv s, tup2_subst]

private theorem blocks7_eval_subst (t : Term) :
    (blocks7Body.eval (hornDerivable blocks7Body)).subst hornV t =
    .or (.eq t (tup2 .zero .zero))
    (.or (.ex hv0 (.ex hv1 (.and (.eq t (tup2 (consT .zero (.var hv0)) (push7 dP (.var hv1)))) (Blocks7 (.var hv0) (.var hv1)))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq t (tup2 (consT (.succ (.var hv0)) (.var hv1)) (push7 dX (.var hv2))))
            (Blocks7 (consT (.var hv0) (.var hv1)) (.var hv2))))))) := by
  change (Form.or (.eq (.var hornV) (tup2 .zero .zero))
    (.or (.ex hv0 (.ex hv1 (.and (.eq (.var hornV) (tup2 (consT .zero (.var hv0)) (push7 dP (.var hv1)))) (hornDerivable blocks7Body (tup2 (.var hv0) (.var hv1))))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var hornV) (tup2 (consT (.succ (.var hv0)) (.var hv1)) (push7 dX (.var hv2))))
            (hornDerivable blocks7Body (tup2 (consT (.var hv0) (.var hv1)) (.var hv2))))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst, tup2_subst, consT_subst, push7_subst, Term.subst,
    show hv0 ≠ hornV by decide, show hv1 ≠ hornV by decide, show hv2 ≠ hornV by decide, ↓reduceIte,
    hornDerivable_subst blocks7Body_valid (tup2 (.var hv0) (.var hv1)) (x := hornV) (Or.inl (by decide)),
    hornDerivable_subst blocks7Body_valid (tup2 (consT (.var hv0) (.var hv1)) (.var hv2)) (x := hornV) (Or.inl (by decide))]
  rfl

theorem blocks7_congr {Γ : List Form} {w1 o1 w2 o2 : Term}
    (hw1 : TermOutside 900 906 w1) (ho1 : TermOutside 900 906 o1)
    (hw2 : TermOutside 900 906 w2) (ho2 : TermOutside 900 906 o2)
    (ew : Prov Γ (.eq w1 w2)) (eo : Prov Γ (.eq o1 o2))
    (h : Prov Γ (Blocks7 w1 o1)) : Prov Γ (Blocks7 w2 o2) :=
  hornDerivable_congr_any blocks7Body_valid (termOutside_tup2 hw1 ho1) (termOutside_tup2 hw2 ho2)
    (tup2_congr ew eo) h

theorem blocks7_nil {Γ : List Form} : Prov Γ (Blocks7 .zero .zero) := by
  apply horn_intro blocks7Body_valid (termBelow_tup2 tb0 tb0)
  rw [blocks7_eval_subst]; exact orIL (eqRefl _)

theorem blocks7_cons_zero {Γ : List Form} {ds r : Term}
    (hds : TermBelow 800 ds) (hr : TermBelow 800 r)
    (h : Prov Γ (Blocks7 ds r)) : Prov Γ (Blocks7 (consT .zero ds) (push7 dP r)) := by
  apply horn_intro blocks7Body_valid (termBelow_tup2 (termBelow_consT tb0 hds) (termBelow_push7 dP hr))
  rw [blocks7_eval_subst]; apply orIR; apply orIL
  refine exI_below hv0 ds _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (blocks7_boundIn _ _))) hds ?_
  simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte, tup2_subst, consT_subst, push7_subst,
    blocks7_subst _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free ds hv0 ds (termBelow_not_mem hds (by omega)),
    term_subst_of_not_free r hv0 ds (termBelow_not_mem hr (by omega))]
  refine exI_below hv1 r _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (blocks7_boundIn _ _)) hr ?_
  simp only [Form.subst, tup2_subst, consT_subst, push7_subst, blocks7_subst _ _ hv1 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free ds hv1 r (termBelow_not_mem hds (by omega)),
    term_subst_of_not_free r hv1 r (termBelow_not_mem hr (by omega))]
  exact andI (eqRefl _) h

theorem blocks7_cons_succ {Γ : List Form} {d ds r : Term}
    (hd : TermBelow 800 d) (hds : TermBelow 800 ds) (hr : TermBelow 800 r)
    (h : Prov Γ (Blocks7 (consT d ds) r)) : Prov Γ (Blocks7 (consT (.succ d) ds) (push7 dX r)) := by
  apply horn_intro blocks7Body_valid (termBelow_tup2 (termBelow_consT (termBelow_succ hd) hds) (termBelow_push7 dX hr))
  rw [blocks7_eval_subst]; apply orIR; apply orIR
  refine exI_below hv0 d _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (blocks7_boundIn _ _)))) hd ?_
  simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
    tup2_subst, consT_subst, push7_subst, blocks7_subst _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free d hv0 d (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free ds hv0 d (termBelow_not_mem hds (by omega)),
    term_subst_of_not_free r hv0 d (termBelow_not_mem hr (by omega))]
  refine exI_below hv1 ds _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (blocks7_boundIn _ _))) hds ?_
  simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte,
    tup2_subst, consT_subst, push7_subst, blocks7_subst _ _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free d hv1 ds (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free ds hv1 ds (termBelow_not_mem hds (by omega)),
    term_subst_of_not_free r hv1 ds (termBelow_not_mem hr (by omega))]
  refine exI_below hv2 r _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (blocks7_boundIn _ _)) hr ?_
  simp only [Form.subst, tup2_subst, consT_subst, push7_subst, blocks7_subst _ _ hv2 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free d hv2 r (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free ds hv2 r (termBelow_not_mem hds (by omega)),
    term_subst_of_not_free r hv2 r (termBelow_not_mem hr (by omega))]
  exact andI (eqRefl _) h

theorem blocks7_elim_nil {Γ : List Form} {out : Term} (ho : TermBelow 800 out)
    (h : Prov Γ (Blocks7 .zero out)) : Prov Γ (.eq out .zero) := by
  have hClosed : Prov [] (.imp (Blocks7 .zero out) (.eq out .zero)) := by
    refine impI ?_
    have he : Prov [Blocks7 .zero out] _ := horn_elim blocks7Body_valid (termBelow_tup2 tb0 ho) assumeHead
    rw [blocks7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 802 → FreshInCtx u [Blocks7 .zero out] := fun u _ _ =>
      freshInCtx_cons (blocks7_not_free (by simp [Term.vars]) (termBelow_not_mem ho (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 802 → u ∉ (Form.eq out .zero).freeVars := fun u _ _ =>
      not_mem_freeVars_eq_pair (termBelow_not_mem ho (by omega)) (by simp [Term.vars])
    have hNF2 : ∀ (p : Form) (u : Nat), 800 ≤ u → u ≤ 801 → u ∉ (Form.ex hv0 (.ex hv1 p)).freeVars := fun _ u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · have h1 : u = hv1 := by omega
        subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
    have hNF3 : ∀ (p : Form) (u : Nat), 800 ≤ u → u ≤ 802 → u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 p))).freeVars := fun _ u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · have h2 : u = hv2 := by omega
          subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
    refine orE he (andER (pair_inj assumeHead)) (orE assumeHead ?_ ?_)
    · refine exE2 hv0 hv1
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (not_mem_freeVars_or (hNF2 _ hv0 (by omega) (by omega)) (hNF3 _ hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (not_mem_freeVars_or (hNF2 _ hv1 (by omega) (by omega)) (hNF3 _ hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (cons_ne_zero .zero (.var hv0)) (eqSymm (andEL (pair_inj (andEL assumeHead)))))
    · have hNF2_2 : hv2 ∉ (Form.ex hv0 (.ex hv1 (.and (.eq (tup2 .zero out) (tup2 (consT .zero (.var hv0)) (push7 dP (.var hv1)))) (Blocks7 (.var hv0) (.var hv1))))).freeVars :=
        not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (not_mem_tup2_vars (by simp [Term.vars]) (termBelow_not_mem ho (by omega)))
            (not_mem_tup2_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_push7 (by simp [Term.vars]))))
          (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))
      refine exE3 hv0 hv1 hv2
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (not_mem_freeVars_or (hNF2 _ hv0 (by omega) (by omega)) (hNF3 _ hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (not_mem_freeVars_or (hNF2 _ hv1 (by omega) (by omega)) (hNF3 _ hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _)))))
          (freshInCtx_cons (not_mem_freeVars_or hNF2_2 (hNF3 _ hv2 (by omega) (by omega))) (hFr hv2 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (cons_ne_zero (.succ (.var hv0)) (.var hv1)) (eqSymm (andEL (pair_inj (andEL assumeHead)))))
  exact impE (ofDerives hClosed) h

theorem blocks7_elim_cons_zero {Γ : List Form} (rV : Nat) {ds out : Term}
    (hrV : rV < 800) (hds : TermBelow 800 ds) (ho : TermBelow 800 out)
    (hr_nf : rV ∉ ds.vars ∧ rV ∉ out.vars) (h : Prov Γ (Blocks7 (consT .zero ds) out)) :
    Prov Γ (.ex rV (.and (.eq out (push7 dP (.var rV))) (Blocks7 ds (.var rV)))) := by
  let Q := Form.ex rV (.and (.eq out (push7 dP (.var rV))) (Blocks7 ds (.var rV)))
  have hClosed : Prov [] (.imp (Blocks7 (consT .zero ds) out) Q) := by
    refine impI ?_
    have he : Prov [Blocks7 (consT .zero ds) out] _ :=
      horn_elim blocks7Body_valid (termBelow_tup2 (termBelow_consT tb0 hds) ho) assumeHead
    rw [blocks7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 802 → FreshInCtx u [Blocks7 (consT .zero ds) out] := fun u _ _ =>
      freshInCtx_cons (blocks7_not_free (not_mem_consT (by simp [Term.vars]) (termBelow_not_mem hds (by omega)))
        (termBelow_not_mem ho (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 802 → u ∉ Q.freeVars := fun u _ _ =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (termBelow_not_mem ho (by omega)) (not_mem_push7 (by simp [Term.vars]; omega)))
        (blocks7_not_free (termBelow_not_mem hds (by omega)) (by simp [Term.vars]; omega))))
    have hNF2 : ∀ (p : Form) (u : Nat), 800 ≤ u → u ≤ 801 → u ∉ (Form.ex hv0 (.ex hv1 p)).freeVars := fun _ u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · have h1 : u = hv1 := by omega
        subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
    have hNF3 : ∀ (p : Form) (u : Nat), 800 ≤ u → u ≤ 802 → u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 p))).freeVars := fun _ u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · have h2 : u = hv2 := by omega
          subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
    refine orE he (botE (negE (cons_ne_zero .zero ds) (andEL (pair_inj assumeHead)))) (orE assumeHead ?_ ?_)
    · refine exE2 hv0 hv1
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (not_mem_freeVars_or (hNF2 _ hv0 (by omega) (by omega)) (hNF3 _ hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (not_mem_freeVars_or (hNF2 _ hv1 (by omega) (by omega)) (hNF3 _ hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) assumeHead ?_
      let b0 := Form.and (.eq (tup2 (consT .zero ds) out) (tup2 (consT .zero (.var hv0)) (push7 dP (.var hv1)))) (Blocks7 (.var hv0) (.var hv1))
      let b1 := Form.and (.eq (tup2 (consT .zero ds) out) (tup2 (consT (.succ (.var hv0)) (.var hv1)) (push7 dX (.var hv2)))) (Blocks7 (consT (.var hv0) (.var hv1)) (.var hv2))
      have hb0 : rV ∉ b0.freeVars := not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (not_mem_tup2_vars (not_mem_consT (by simp [Term.vars]) hr_nf.1) hr_nf.2)
          (not_mem_tup2_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (not_mem_push7 (by simp [Term.vars]; omega))))
        (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      have hb1 : rV ∉ b1.freeVars := not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (not_mem_tup2_vars (not_mem_consT (by simp [Term.vars]) hr_nf.1) hr_nf.2)
          (not_mem_tup2_vars (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (not_mem_push7 (by simp [Term.vars]; omega))))
        (blocks7_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
      refine exE rV (freshInCtx_cons hb0 (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hb0))))
        (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hb0))))
          (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hb1)))))))
          (freshInCtx_cons (blocks7_not_free (not_mem_consT (by simp [Term.vars]) hr_nf.1) hr_nf.2) (freshInCtx_nil _)))))
        (not_mem_freeVars_ex_self rV _) (ex_eq_var rV (.var hv1) (by simp [Term.vars]; omega)) ?_
      let Δ1 := Form.eq (.var rV) (.var hv1) :: b0 :: .ex hv0 (.ex hv1 b0) ::
        .or (.ex hv0 (.ex hv1 b0)) (.ex hv0 (.ex hv1 (.ex hv2 b1))) :: [Blocks7 (consT .zero ds) out]
      have hP : Prov Δ1 _ := pair_inj (andEL (weakHead assumeHead))
      have hdsEq : Prov Δ1 (.eq (.var hv0) ds) := eqSymm (andER (cons_inj (andEL hP)))
      exact exI_self rV _ (andI (eqTrans (andER hP) (push7_congr dP (eqSymm assumeHead)))
        (blocks7_congr (to900v hv0) (to900v hv1) (to900 hds) (to900 (termBelow_var hrV))
          hdsEq (eqSymm assumeHead) (andER (weakHead assumeHead))))
    · have hNF2_2 : hv2 ∉ (Form.ex hv0 (.ex hv1 (.and (.eq (tup2 (consT .zero ds) out) (tup2 (consT .zero (.var hv0)) (push7 dP (.var hv1)))) (Blocks7 (.var hv0) (.var hv1))))).freeVars :=
        not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (not_mem_tup2_vars (not_mem_consT (by simp [Term.vars]) (termBelow_not_mem hds (by omega))) (termBelow_not_mem ho (by omega)))
            (not_mem_tup2_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_push7 (by simp [Term.vars]))))
          (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))
      refine exE3 hv0 hv1 hv2
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (not_mem_freeVars_or (hNF2 _ hv0 (by omega) (by omega)) (hNF3 _ hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (not_mem_freeVars_or (hNF2 _ hv1 (by omega) (by omega)) (hNF3 _ hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _)))))
          (freshInCtx_cons (not_mem_freeVars_or hNF2_2 (hNF3 _ hv2 (by omega) (by omega))) (hFr hv2 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (succNeZero (.var hv0)) (eqSymm (andEL (cons_inj (andEL (pair_inj (andEL assumeHead)))))))
  exact impE (ofDerives hClosed) h

theorem blocks7_elim_cons_succ {Γ : List Form} (rV : Nat) {d ds out : Term}
    (hrV : rV < 800) (hd : TermBelow 800 d) (hds : TermBelow 800 ds) (ho : TermBelow 800 out)
    (hr_nf : rV ∉ d.vars ∧ rV ∉ ds.vars ∧ rV ∉ out.vars) (h : Prov Γ (Blocks7 (consT (.succ d) ds) out)) :
    Prov Γ (.ex rV (.and (.eq out (push7 dX (.var rV))) (Blocks7 (consT d ds) (.var rV)))) := by
  let Q := Form.ex rV (.and (.eq out (push7 dX (.var rV))) (Blocks7 (consT d ds) (.var rV)))
  have hClosed : Prov [] (.imp (Blocks7 (consT (.succ d) ds) out) Q) := by
    refine impI ?_
    have he : Prov [Blocks7 (consT (.succ d) ds) out] _ :=
      horn_elim blocks7Body_valid (termBelow_tup2 (termBelow_consT (termBelow_succ hd) hds) ho) assumeHead
    rw [blocks7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 802 → FreshInCtx u [Blocks7 (consT (.succ d) ds) out] := fun u _ _ =>
      freshInCtx_cons (blocks7_not_free (not_mem_consT (termBelow_not_mem hd (by omega)) (termBelow_not_mem hds (by omega)))
        (termBelow_not_mem ho (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 802 → u ∉ Q.freeVars := fun u _ _ =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (termBelow_not_mem ho (by omega)) (not_mem_push7 (by simp [Term.vars]; omega)))
        (blocks7_not_free (not_mem_consT (termBelow_not_mem hd (by omega)) (termBelow_not_mem hds (by omega))) (by simp [Term.vars]; omega))))
    have hNF2 : ∀ (p : Form) (u : Nat), 800 ≤ u → u ≤ 801 → u ∉ (Form.ex hv0 (.ex hv1 p)).freeVars := fun _ u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · have h1 : u = hv1 := by omega
        subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
    have hNF3 : ∀ (p : Form) (u : Nat), 800 ≤ u → u ≤ 802 → u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 p))).freeVars := fun _ u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · have h2 : u = hv2 := by omega
          subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
    refine orE he (botE (negE (cons_ne_zero (.succ d) ds) (andEL (pair_inj assumeHead)))) (orE assumeHead ?_ ?_)
    · refine exE2 hv0 hv1
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (not_mem_freeVars_or (hNF2 _ hv0 (by omega) (by omega)) (hNF3 _ hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (not_mem_freeVars_or (hNF2 _ hv1 (by omega) (by omega)) (hNF3 _ hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (succNeZero d) (andEL (cons_inj (andEL (pair_inj (andEL assumeHead))))))
    · have hNF2_2 : hv2 ∉ (Form.ex hv0 (.ex hv1 (.and (.eq (tup2 (consT (.succ d) ds) out) (tup2 (consT .zero (.var hv0)) (push7 dP (.var hv1)))) (Blocks7 (.var hv0) (.var hv1))))).freeVars :=
        not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (not_mem_tup2_vars (not_mem_consT (termBelow_not_mem hd (by omega)) (termBelow_not_mem hds (by omega))) (termBelow_not_mem ho (by omega)))
            (not_mem_tup2_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_push7 (by simp [Term.vars]))))
          (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))
      refine exE3 hv0 hv1 hv2
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (not_mem_freeVars_or (hNF2 _ hv0 (by omega) (by omega)) (hNF3 _ hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (not_mem_freeVars_or (hNF2 _ hv1 (by omega) (by omega)) (hNF3 _ hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _)))))
          (freshInCtx_cons (not_mem_freeVars_or hNF2_2 (hNF3 _ hv2 (by omega) (by omega))) (hFr hv2 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) assumeHead ?_
      let b0 := Form.and (.eq (tup2 (consT (.succ d) ds) out) (tup2 (consT .zero (.var hv0)) (push7 dP (.var hv1)))) (Blocks7 (.var hv0) (.var hv1))
      let b1 := Form.and (.eq (tup2 (consT (.succ d) ds) out) (tup2 (consT (.succ (.var hv0)) (.var hv1)) (push7 dX (.var hv2)))) (Blocks7 (consT (.var hv0) (.var hv1)) (.var hv2))
      have hb0 : rV ∉ b0.freeVars := not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (not_mem_tup2_vars (not_mem_consT hr_nf.1 hr_nf.2.1) hr_nf.2.2)
          (not_mem_tup2_vars (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (not_mem_push7 (by simp [Term.vars]; omega))))
        (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      have hb1 : rV ∉ b1.freeVars := not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (not_mem_tup2_vars (not_mem_consT hr_nf.1 hr_nf.2.1) hr_nf.2.2)
          (not_mem_tup2_vars (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (not_mem_push7 (by simp [Term.vars]; omega))))
        (blocks7_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
      refine exE rV (freshInCtx_cons hb1 (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hb1))))))
        (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hb0))))
          (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hb1)))))))
          (freshInCtx_cons (blocks7_not_free (not_mem_consT hr_nf.1 hr_nf.2.1) hr_nf.2.2) (freshInCtx_nil _)))))
        (not_mem_freeVars_ex_self rV _) (ex_eq_var rV (.var hv2) (by simp [Term.vars]; omega)) ?_
      let Δ1 := Form.eq (.var rV) (.var hv2) :: b1 :: .ex hv0 (.ex hv1 (.ex hv2 b1)) ::
        .or (.ex hv0 (.ex hv1 b0)) (.ex hv0 (.ex hv1 (.ex hv2 b1))) :: [Blocks7 (consT (.succ d) ds) out]
      have hP : Prov Δ1 _ := pair_inj (andEL (weakHead assumeHead))
      have hC : Prov Δ1 _ := cons_inj (andEL hP)
      have hConsEq : Prov Δ1 (.eq (consT (.var hv0) (.var hv1)) (consT d ds)) :=
        cons_congr (eqSymm (succInj (andEL hC))) (eqSymm (andER hC))
      exact exI_self rV _ (andI (eqTrans (andER hP) (push7_congr dX (eqSymm assumeHead)))
        (blocks7_congr (termOutside_consT (to900v hv0) (to900v hv1))
          (to900v hv2) (to900 (termBelow_consT hd hds)) (to900 (termBelow_var hrV))
          hConsEq (eqSymm assumeHead) (andER (weakHead assumeHead))))
  exact impE (ofDerives hClosed) h

theorem blocks7_cons {Γ : List Form} {d ds r out : Term}
    (hd : TermBelow 800 d) (hds : TermBelow 800 ds) (hr : TermBelow 800 r) (ho : TermBelow 800 out)
    (hb : Prov Γ (Blocks7 ds r)) (hp : Prov Γ (PushRun (.num dX) d (push7 dP r) out)) :
    Prov Γ (Blocks7 (consT d ds) out) := by
  let F (n a b c : Term) : Form :=
    .imp (Blocks7 a b) (.imp (PushRun (.num dX) n (push7 dP b) c) (Blocks7 (consT n a) c))
  have hFB : ∀ n a b c, AllBoundIn 800 906 (F n a b c) := fun _ _ _ _ =>
    allBoundIn_imp (blocks7_boundIn _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (blocks7_boundIn _ _))
  have hFFV : ∀ n a b c z, z ∈ (F n a b c).freeVars → z ∈ n.vars ∨ z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars := fun _ _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3
    · rcases blocks7_freeVars _ _ z h1 with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases pushRun_freeVars _ _ _ _ z h2 with h | h | h | h
      · rw [term_vars_num] at h; exact nomatch h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl (by simpa [push7, push7T, radix, Term.vars, term_vars_num] using h)))
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases blocks7_freeVars _ _ z h3 with h | h
      · rcases mem_consT_vars h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr h))
  have hFSub : ∀ n a b c v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n a b c).subst v s = F (n.subst v s) (a.subst v s) (b.subst v s) (c.subst v s) :=
    fun _ _ _ _ v hv _ => by
      simp only [F, Form.subst, blocks7_subst _ _ v (by omega), pushRun_subst _ _ _ _ v (by omega),
        term_subst_num, push7_subst, consT_subst]
  have hAll := nat_ind_fn3 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI ?_)
    have hEq : Prov [PushRun (.num dX) .zero (push7 dP (.var 711)) (.var 712), Blocks7 (.var 710) (.var 711)]
        (.eq (.var 712) (push7 dP (.var 711))) :=
      pushRun_elim_zero (termBelow_num 800 dX) (termBelow_push7 dP (tbv 711)) (tbv 712) assumeHead
    exact blocks7_congr (to900 (termBelow_consT tb0 (tbv 710))) (to900 (termBelow_push7 dP (tbv 711)))
      (to900 (termBelow_consT tb0 (tbv 710))) (to900v 712) (eqRefl _) (eqSymm hEq)
      (blocks7_cons_zero (tbv 710) (tbv 711) (weakHead assumeHead))) (by
    refine impI (impI ?_)
    let IH := Form.all 710 (.all 711 (.all 712 (F (.var 700) (.var 710) (.var 711) (.var 712))))
    let Δ := [PushRun (.num dX) (.succ (.var 700)) (push7 dP (.var 711)) (.var 712), Blocks7 (.var 710) (.var 711), IH]
    have hEx : Prov Δ _ := pushRun_elim_succ 600 (by decide) (termBelow_num 800 dX) (tbv 700)
      (termBelow_push7 dP (tbv 711)) (tbv 712)
      ⟨by rw [term_vars_num]; simp, by simp [Term.vars], not_mem_push7 (by simp [Term.vars]), by simp [Term.vars]⟩ assumeHead
    have hFr600 : FreshInCtx 600 Δ :=
      freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]))
        (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                               rcases hFFV _ _ _ _ 600 hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h) (freshInCtx_nil _)))
    refine exE 600 hFr600 (blocks7_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])) hEx ?_
    let Δ1 := Form.and (.eq (.var 712) (push7T (.num dX) (.var 600))) (PushRun (.num dX) (.var 700) (push7 dP (.var 711)) (.var 600)) :: Δ
    have hIH : Prov Δ1 (F (.var 700) (.var 710) (.var 711) (.var 600)) :=
      inst_all_fn3 (fun a b c => F (.var 700) a b c)
        (fun _ _ _ => hFB _ _ _ _) (fun z hz => by rcases hFFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ _ v hv s => by rw [hFSub _ _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
        (tbv 710) (tbv 711) (tbv 600) (weakHead (weakHead (weakHead assumeHead)))
    have hB0 : Prov Δ1 (Blocks7 (consT (.var 700) (.var 710)) (.var 600)) :=
      impE (impE hIH (weakHead (weakHead assumeHead))) (andER assumeHead)
    exact blocks7_congr (to900 (termBelow_consT (termBelow_succ (tbv 700)) (tbv 710))) (to900 (termBelow_push7 dX (tbv 600)))
      (to900 (termBelow_consT (termBelow_succ (tbv 700)) (tbv 710))) (to900v 712)
      (eqRefl _) (eqSymm (andEL assumeHead)) (blocks7_cons_succ (tbv 700) (tbv 710) (tbv 600) hB0)) hd hds hr ho
  exact impE (impE hAll hb) hp

theorem blocks7_elim_cons {Γ : List Form} (rV : Nat) {d ds out : Term}
    (hrV : rV < 800) (hd : TermBelow 800 d) (hds : TermBelow 800 ds) (ho : TermBelow 800 out)
    (hr_nf : rV ∉ d.vars ∧ rV ∉ ds.vars ∧ rV ∉ out.vars) (h : Prov Γ (Blocks7 (consT d ds) out)) :
    Prov Γ (.ex rV (.and (Blocks7 ds (.var rV)) (PushRun (.num dX) d (push7 dP (.var rV)) out))) := by
  let F (n a c : Term) : Form :=
    .imp (Blocks7 (consT n a) c) (.ex hv0 (.and (Blocks7 a (.var hv0)) (PushRun (.num dX) n (push7 dP (.var hv0)) c)))
  have hFB : ∀ n a c, AllBoundIn 800 906 (F n a c) := fun _ _ _ =>
    allBoundIn_imp (blocks7_boundIn _ _) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (blocks7_boundIn _ _) (pushRun_boundIn _ _ _ _)))
  have hFFV : ∀ n a c z, z ∈ (F n a c).freeVars → z ∈ n.vars ∨ z ∈ a.vars ∨ z ∈ c.vars := fun _ _ _ z hz => by
    simp only [F, Form.ex, Form.and, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h1 | ⟨h2, hne⟩
    · rcases blocks7_freeVars _ _ z h1 with h | h
      · rcases mem_consT_vars h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h)
    · rcases h2 with h2a | h2b
      · rcases blocks7_freeVars _ _ z h2a with h | h
        · exact Or.inr (Or.inl h)
        · simp [Term.vars] at h; omega
      · rcases pushRun_freeVars _ _ _ _ z h2b with h | h | h | h
        · rw [term_vars_num] at h; exact nomatch h
        · exact Or.inl h
        · simp [push7, radix, Term.vars, term_vars_num] at h; omega
        · exact Or.inr (Or.inr h)
  have hFSub : ∀ n a c v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n a c).subst v s = F (n.subst v s) (a.subst v s) (c.subst v s) :=
    fun _ _ _ v hv _ => by
      simp only [F, Form.ex, Form.and, Form.subst, show hv0 ≠ v by omega, ↓reduceIte,
        blocks7_subst _ _ v (by omega), pushRun_subst _ _ _ _ v (by omega),
        consT_subst, push7_subst, term_subst_num, Term.subst]
  have hEx800 := impE (nat_ind_fn2 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI ?_
    let Δ0 := [Blocks7 (consT .zero (.var 710)) (.var 711)]
    have hE : Prov Δ0 _ := blocks7_elim_cons_zero 600 (by decide) (tbv 710) (tbv 711) ⟨by simp [Term.vars], by simp [Term.vars]⟩ assumeHead
    refine exE 600 (freshInCtx_cons (blocks7_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])) (freshInCtx_nil _))
      (by intro hm; rcases hFFV .zero (.var 710) (.var 711) 600 (by simp only [F, Form.freeVars, List.mem_append]; exact Or.inr hm) with h | h | h <;> simp [Term.vars] at h) hE ?_
    let Δ1 := [Form.and (.eq (.var 711) (push7 dP (.var 600))) (Blocks7 (.var 710) (.var 600)), Blocks7 (consT .zero (.var 710)) (.var 711)]
    refine exI_below hv0 (.var 600) _ (allBoundIn_and (blocks7_boundIn _ _) (pushRun_boundIn _ _ _ _)) (tbv 600) ?_
    simp only [Form.and, Form.subst, blocks7_subst _ _ hv0 (Or.inl (by decide)), pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)),
      term_subst_num, push7_subst, Term.subst, show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide, ↓reduceIte]
    exact andI (andER (assumeHead (Γ := Δ1.tail)))
      (pushRun_congr (to900 (termBelow_num 800 dX)) (to900 tb0) (to900 (termBelow_push7 dP (tbv 600))) (to900 (termBelow_push7 dP (tbv 600)))
        (to900 (termBelow_num 800 dX)) (to900 tb0) (to900 (termBelow_push7 dP (tbv 600))) (to900v 711)
        (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm (andEL (assumeHead (Γ := Δ1.tail)))) (pushRun_zero (termBelow_num 800 dX) (termBelow_push7 dP (tbv 600))))) (by
    refine impI ?_
    let IH := Form.all 710 (.all 711 (F (.var 700) (.var 710) (.var 711)))
    let Δ := [Blocks7 (consT (.succ (.var 700)) (.var 710)) (.var 711), IH]
    have hE : Prov Δ _ := blocks7_elim_cons_succ 600 (by decide) (tbv 700) (tbv 710) (tbv 711)
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead
    have hFr600 : FreshInCtx 600 Δ :=
      freshInCtx_cons (blocks7_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
        (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                             rcases hFFV _ _ _ 600 hm.1.1 with h | h | h <;> simp [Term.vars] at h) (freshInCtx_nil _))
    have hGNF : ∀ u, u < 700 → u ∉ (Form.ex hv0 (.and (Blocks7 (.var 710) (.var hv0)) (PushRun (.num dX) (.succ (.var 700)) (push7 dP (.var hv0)) (.var 711)))).freeVars :=
      fun u hu hm => by
        rcases hFFV (.succ (.var 700)) (.var 710) (.var 711) u (by simp only [F, Form.freeVars, List.mem_append]; exact Or.inr hm) with h | h | h <;> simp [Term.vars] at h <;> omega
    refine exE 600 hFr600 (hGNF 600 (by omega)) hE ?_
    let Δ1 := Form.and (.eq (.var 711) (push7 dX (.var 600))) (Blocks7 (consT (.var 700) (.var 710)) (.var 600)) :: Δ
    have hIH : Prov Δ1 (F (.var 700) (.var 710) (.var 600)) :=
      inst_all_fn2 (fun a c => F (.var 700) a c)
        (fun _ _ => hFB _ _ _) (fun z hz => by rcases hFFV _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ v hv s => by rw [hFSub _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
        (tbv 710) (tbv 600) (weakHead (weakHead assumeHead))
    have hEx1 : Prov Δ1 _ := impE hIH (andER assumeHead)
    have hFr800 : FreshInCtx hv0 Δ1 :=
      freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])))
        (blocks7_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))
        (freshInCtx_cons (blocks7_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
          (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                               rcases hFFV _ _ _ hv0 hm.1.1 with h | h | h <;> simp [Term.vars] at h) (freshInCtx_nil _)))
    refine exE hv0 hFr800 (not_mem_freeVars_ex_self hv0 _) hEx1 ?_
    let Δ2 := Form.and (Blocks7 (.var 710) (.var hv0)) (PushRun (.num dX) (.var 700) (push7 dP (.var hv0)) (.var 600)) :: Δ1
    have hFr601 : FreshInCtx 601 Δ2 :=
      freshInCtx_cons (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars])))
        (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])))
          (blocks7_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))
          (freshInCtx_cons (blocks7_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
            (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                 rcases hFFV _ _ _ 601 hm.1.1 with h | h | h <;> simp [Term.vars] at h) (freshInCtx_nil _))))
    refine exE 601 hFr601 (hGNF 601 (by omega)) (ex_eq_var 601 (.var hv0) (by simp [Term.vars])) ?_
    let Δ3 := Form.eq (.var 601) (.var hv0) :: Δ2
    have hB601 : Prov Δ3 (Blocks7 (.var 710) (.var 601)) :=
      blocks7_congr (to900v 710) (to900v hv0) (to900v 710) (to900v 601) (eqRefl _) (eqSymm assumeHead) (andEL (weakHead assumeHead))
    have hP601 : Prov Δ3 (PushRun (.num dX) (.var 700) (push7 dP (.var 601)) (.var 600)) :=
      pushRun_congr (to900 (termBelow_num 800 dX)) (to900v 700) (termOutside_push7 dP (to900v hv0)) (to900v 600)
        (to900 (termBelow_num 800 dX)) (to900v 700) (to900 (termBelow_push7 dP (tbv 601))) (to900v 600)
        (eqRefl _) (eqRefl _) (push7_congr dP (eqSymm assumeHead)) (eqRefl _) (andER (weakHead assumeHead))
    have hPS : Prov Δ3 (PushRun (.num dX) (.succ (.var 700)) (push7 dP (.var 601)) (.var 711)) :=
      pushRun_congr (to900 (termBelow_num 800 dX)) (to900 (termBelow_succ (tbv 700))) (to900 (termBelow_push7 dP (tbv 601))) (to900 (termBelow_push7 dX (tbv 600)))
        (to900 (termBelow_num 800 dX)) (to900 (termBelow_succ (tbv 700))) (to900 (termBelow_push7 dP (tbv 601))) (to900v 711)
        (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm (andEL (weakHead (weakHead assumeHead))))
        (pushRun_succ (termBelow_num 800 dX) (tbv 700) (termBelow_push7 dP (tbv 601)) (tbv 600) hP601)
    refine exI_below hv0 (.var 601) _ (allBoundIn_and (blocks7_boundIn _ _) (pushRun_boundIn _ _ _ _)) (tbv 601) ?_
    simp only [Form.and, Form.subst, blocks7_subst _ _ hv0 (Or.inl (by decide)), pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)),
      term_subst_num, push7_subst, Term.subst, show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide,
      show (711 : Nat) ≠ hv0 by decide, ↓reduceIte]
    exact andI hB601 hPS) hd hds ho) h
  -- Rename `hv0` to `rV`
  let Q := Form.ex rV (.and (Blocks7 ds (.var rV)) (PushRun (.num dX) d (push7 dP (.var rV)) out))
  have hRen : Prov [] (.imp (.ex hv0 (.and (Blocks7 ds (.var hv0)) (PushRun (.num dX) d (push7 dP (.var hv0)) out))) Q) := by
    refine impI ?_
    refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (blocks7_not_free (termBelow_not_mem hds (by omega)) (by simp [Term.vars]; omega))
        (pushRun_not_free (by rw [term_vars_num]; simp) (termBelow_not_mem hd (by omega)) (not_mem_push7 (by simp [Term.vars]; omega)) (termBelow_not_mem ho (by omega))))))
      assumeHead ?_
    refine exE rV (freshInCtx_cons (not_mem_freeVars_and (blocks7_not_free hr_nf.2.1 (by simp [Term.vars]; omega))
        (pushRun_not_free (by rw [term_vars_num]; simp) hr_nf.1 (not_mem_push7 (by simp [Term.vars]; omega)) hr_nf.2.2))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (blocks7_not_free hr_nf.2.1 (by simp [Term.vars]; omega))
        (pushRun_not_free (by rw [term_vars_num]; simp) hr_nf.1 (not_mem_push7 (by simp [Term.vars]; omega)) hr_nf.2.2)))) (freshInCtx_nil _)))
      (not_mem_freeVars_ex_self rV _) (ex_eq_var rV (.var hv0) (by simp [Term.vars]; omega)) ?_
    exact exI_self rV _ (andI
      (blocks7_congr (to900 hds) (to900v hv0) (to900 hds) (to900 (termBelow_var hrV)) (eqRefl _) (eqSymm assumeHead) (andEL (weakHead assumeHead)))
      (pushRun_congr (to900 (termBelow_num 800 dX)) (to900 hd) (termOutside_push7 dP (to900v hv0)) (to900 ho)
        (to900 (termBelow_num 800 dX)) (to900 hd) (to900 (termBelow_push7 dP (termBelow_var hrV))) (to900 ho)
        (eqRefl _) (eqRefl _) (push7_congr dP (eqSymm assumeHead)) (eqRefl _) (andER (weakHead assumeHead))))
  exact impE (ofDerives hRen) hEx800

theorem blocks7_total {Γ : List Form} (outV : Nat) {w : Term}
    (ho : outV < 800) (hw : TermBelow 800 w) (ho_nf : outV ∉ w.vars)
    (hW : Prov Γ (IsWord w)) : Prov Γ (.ex outV (Blocks7 w (.var outV))) := by
  let F (a : Term) : Form := .ex hv0 (Blocks7 a (.var hv0))
  have hFB : ∀ a, AllBoundIn 800 906 (F a) := fun _ => allBoundIn_ex (by omega) (by omega) (blocks7_boundIn _ _)
  have hFFV : ∀ a z, z ∈ (F a).freeVars → z ∈ a.vars := fun _ z hz => by
    simp only [F, Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases blocks7_freeVars _ _ z hz.1 with h | h
    · exact h
    · simp [Term.vars] at h; omega
  have hFSub : ∀ a v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F a).subst v s = F (a.subst v s) := fun _ v hv _ => by
    simp only [F, Form.ex, Form.subst, show hv0 ≠ v by omega, ↓reduceIte, blocks7_subst _ _ v (by omega), Term.subst]
  have hEx800 := word_ind_fn0 (Γ := Γ) F hFB hFFV hFSub (by
    refine exI_below hv0 .zero _ (blocks7_boundIn _ _) tb0 ?_
    simp only [blocks7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte]; exact blocks7_nil) (by
    let Δ := [F (.var 703), IsWord (.var 703)]
    refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))
      (not_mem_freeVars_ex_self hv0 _) assumeHead ?_
    let Δ1 := Blocks7 (.var 703) (.var hv0) :: Δ
    have hFr600 : FreshInCtx 600 Δ1 :=
      freshInCtx_cons (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (by intro hm; have := hFFV _ 600 hm; simp [Term.vars] at this)
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))
    have hGNF : ∀ u, u < 700 → u ∉ (F (consT (.var 702) (.var 703))).freeVars := fun u hu hm => by
      have := hFFV _ u hm; rcases mem_consT_vars this with h | h <;> simp [Term.vars] at h <;> omega
    refine exE 600 hFr600 (hGNF 600 (by omega)) (ex_eq_var 600 (.var hv0) (by simp [Term.vars])) ?_
    let Δ2 := Form.eq (.var 600) (.var hv0) :: Δ1
    have hB600 : Prov Δ2 (Blocks7 (.var 703) (.var 600)) :=
      blocks7_congr (to900v 703) (to900v hv0) (to900v 703) (to900v 600) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
    have hPR : Prov Δ2 _ := pushRun_total 601 (by decide) (termBelow_num 800 dX) (tbv 702) (termBelow_push7 dP (tbv 600))
      ⟨by rw [term_vars_num]; simp, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩
    have hFr601 : FreshInCtx 601 Δ2 :=
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (by intro hm; have := hFFV _ 601 hm; simp [Term.vars] at this)
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))))
    refine exE 601 hFr601 (hGNF 601 (by omega)) hPR ?_
    have hB : Prov (PushRun (.num dX) (.var 702) (push7 dP (.var 600)) (.var 601) :: Δ2)
        (Blocks7 (consT (.var 702) (.var 703)) (.var 601)) :=
      blocks7_cons (tbv 702) (tbv 703) (tbv 600) (tbv 601) (weakHead hB600) assumeHead
    refine exI_below hv0 (.var 601) _ (blocks7_boundIn _ _) (tbv 601) ?_
    simp only [blocks7_subst _ _ hv0 (Or.inl (by decide)), consT_subst, Term.subst,
      show (702 : Nat) ≠ hv0 by decide, show (703 : Nat) ≠ hv0 by decide, ↓reduceIte]
    exact hB) hw hW
  have hRen : Prov [] (.imp (F w) (.ex outV (Blocks7 w (.var outV)))) := by
    refine impI ?_
    refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (blocks7_not_free (termBelow_not_mem hw (by omega)) (by simp [Term.vars]; omega)))) assumeHead ?_
    refine exE outV (freshInCtx_cons (blocks7_not_free ho_nf (by simp [Term.vars]; omega))
      (freshInCtx_cons (by intro hm; exact ho_nf (hFFV w outV hm)) (freshInCtx_nil _)))
      (not_mem_freeVars_ex_self outV _) (ex_eq_var outV (.var hv0) (by simp [Term.vars]; omega)) ?_
    exact exI_self outV _ (blocks7_congr (to900 hw) (to900v hv0) (to900 hw) (to900 (termBelow_var ho)) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead))
  exact impE (ofDerives hRen) hEx800

theorem blocks7_unique {Γ : List Form} {w o1 o2 : Term}
    (hw : TermBelow 800 w) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (hW : Prov Γ (IsWord w)) (h1 : Prov Γ (Blocks7 w o1)) (h2 : Prov Γ (Blocks7 w o2)) :
    Prov Γ (.eq o1 o2) := by
  let F (a x y : Term) : Form := .imp (Blocks7 a x) (.imp (Blocks7 a y) (.eq x y))
  have hFB : ∀ a x y, AllBoundIn 800 906 (F a x y) := fun _ _ _ =>
    allBoundIn_imp (blocks7_boundIn _ _) (allBoundIn_imp (blocks7_boundIn _ _) (allBoundIn_eq _ _ _ _))
  have hFFV : ∀ a x y z, z ∈ (F a x y).freeVars → z ∈ a.vars ∨ z ∈ x.vars ∨ z ∈ y.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3 | h4
    · rcases blocks7_freeVars _ _ z h1 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    · rcases blocks7_freeVars _ _ z h2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr h4)
  have hFSub : ∀ a x y v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F a x y).subst v s = F (a.subst v s) (x.subst v s) (y.subst v s) :=
    fun _ _ _ v hv _ => by simp only [F, Form.subst, blocks7_subst _ _ v (by omega)]
  have hAll := word_ind_fn2 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI ?_)
    exact eqTrans (blocks7_elim_nil (tbv 710) (weakHead assumeHead)) (eqSymm (blocks7_elim_nil (tbv 711) assumeHead))) (by
    refine impI (impI ?_)
    let IH := Form.all 710 (.all 711 (F (.var 703) (.var 710) (.var 711)))
    let Δ := [Blocks7 (consT (.var 702) (.var 703)) (.var 711), Blocks7 (consT (.var 702) (.var 703)) (.var 710), IH, IsWord (.var 703)]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ := fun u hu =>
      freshInCtx_cons (blocks7_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
        (freshInCtx_cons (blocks7_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
          (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                               rcases hFFV _ _ _ u hm.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega)
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
    have hE1 : Prov Δ _ := blocks7_elim_cons 600 (by decide) (tbv 702) (tbv 703) (tbv 710)
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
    refine exE 600 (hFr 600 (by omega)) (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) hE1 ?_
    let Δ1 := Form.and (Blocks7 (.var 703) (.var 600)) (PushRun (.num dX) (.var 702) (push7 dP (.var 600)) (.var 710)) :: Δ
    have hE2 : Prov Δ1 _ := blocks7_elim_cons 601 (by decide) (tbv 702) (tbv 703) (tbv 711)
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
    refine exE 601 (freshInCtx_cons (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]))) (hFr 601 (by omega)))
      (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) hE2 ?_
    let Δ2 := Form.and (Blocks7 (.var 703) (.var 601)) (PushRun (.num dX) (.var 702) (push7 dP (.var 601)) (.var 711)) :: Δ1
    have hIH : Prov Δ2 (F (.var 703) (.var 600) (.var 601)) :=
      inst_all_fn2 (fun x y => F (.var 703) x y)
        (fun _ _ => hFB _ _ _) (fun z hz => by rcases hFFV _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ v hv s => by rw [hFSub _ _ _ v (by omega)]; simp [Term.subst, show (703 : Nat) ≠ v by omega])
        (tbv 600) (tbv 601) (weakHead (weakHead (weakHead (weakHead assumeHead))))
    have hEqR : Prov Δ2 (.eq (.var 600) (.var 601)) := impE (impE hIH (andEL (weakHead assumeHead))) (andEL assumeHead)
    have hP2' : Prov Δ2 (PushRun (.num dX) (.var 702) (push7 dP (.var 600)) (.var 711)) :=
      pushRun_congr (to900 (termBelow_num 800 dX)) (to900v 702) (to900 (termBelow_push7 dP (tbv 601))) (to900v 711)
        (to900 (termBelow_num 800 dX)) (to900v 702) (to900 (termBelow_push7 dP (tbv 600))) (to900v 711)
        (eqRefl _) (eqRefl _) (push7_congr dP (eqSymm hEqR)) (eqRefl _) (andER assumeHead)
    exact pushRun_unique (termBelow_num 800 dX) (tbv 702) (termBelow_push7 dP (tbv 600)) (tbv 710) (tbv 711)
      (andER (weakHead assumeHead)) hP2') hw ho1 ho2 hW
  exact impE (impE hAll h1) h2

theorem blocks7_data7 {Γ : List Form} {w out : Term}
    (hw : TermBelow 800 w) (ho : TermBelow 800 out)
    (hW : Prov Γ (IsWord w)) (hB : Prov Γ (Blocks7 w out)) : Prov Γ (Data7 out) := by
  let F (a o : Term) : Form := .imp (Blocks7 a o) (Data7 o)
  have hFB : ∀ a o, AllBoundIn 800 906 (F a o) := fun _ _ => allBoundIn_imp (blocks7_boundIn _ _) (data7_boundIn _)
  have hFFV : ∀ a o z, z ∈ (F a o).freeVars → z ∈ a.vars ∨ z ∈ o.vars := fun _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2
    · exact blocks7_freeVars _ _ z h1
    · exact Or.inr (data7_freeVars _ z h2)
  have hFSub : ∀ a o v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F a o).subst v s = F (a.subst v s) (o.subst v s) :=
    fun _ _ v hv _ => by simp only [F, Form.subst, blocks7_subst _ _ v (by omega), data7_subst _ v (by omega)]
  have hAll := word_ind_fn1 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI ?_
    exact data7_congr (to900 tb0) (to900v 710) (eqSymm (blocks7_elim_nil (tbv 710) assumeHead)) data7_nil) (by
    refine impI ?_
    let IH := Form.all 710 (F (.var 703) (.var 710))
    let Δ := [Blocks7 (consT (.var 702) (.var 703)) (.var 710), IH, IsWord (.var 703)]
    have hE : Prov Δ _ := blocks7_elim_cons 600 (by decide) (tbv 702) (tbv 703) (tbv 710)
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead
    have hFr600 : FreshInCtx 600 Δ :=
      freshInCtx_cons (blocks7_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
        (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                             rcases hFFV _ _ 600 hm.1 with h | h <;> simp [Term.vars] at h)
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))
    refine exE 600 hFr600 (data7_not_free (by simp [Term.vars])) hE ?_
    let Δ1 := Form.and (Blocks7 (.var 703) (.var 600)) (PushRun (.num dX) (.var 702) (push7 dP (.var 600)) (.var 710)) :: Δ
    have hIH : Prov Δ1 (F (.var 703) (.var 600)) :=
      inst_all_fn1 (fun o => F (.var 703) o)
        (fun _ => hFB _ _) (fun _ v hv s => by rw [hFSub _ _ v (by omega)]; simp [Term.subst, show (703 : Nat) ≠ v by omega])
        (tbv 600) (weakHead (weakHead assumeHead))
    have hD600 : Prov Δ1 (Data7 (.var 600)) := impE hIH (andEL assumeHead)
    exact pushRun_dX_data7 (tbv 702) (termBelow_push7 dP (tbv 600)) (tbv 710) (data7_cons_P (tbv 600) hD600) (andER assumeHead)) hw ho hW
  exact impE hAll hB

theorem blocks7_ne_zero {Γ : List Form} {w out : Term}
    (hw : TermBelow 800 w) (ho : TermBelow 800 out)
    (hW : Prov Γ (IsWord w)) (hne : Prov Γ (.neg (.eq w .zero))) (hB : Prov Γ (Blocks7 w out)) :
    Prov Γ (.neg (.eq out .zero)) := by
  have hClosed : Prov Γ (.imp (IsWord w) (.imp (.neg (.eq w .zero)) (.imp (Blocks7 w out) (.neg (.eq out .zero))))) := by
    refine inst_closed_fn2 (Γ := Γ)
      (fun w' o' => .imp (IsWord w') (.imp (.neg (.eq w' .zero)) (.imp (Blocks7 w' o') (.neg (.eq o' .zero)))))
      (fun _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
        (allBoundIn_imp (blocks7_boundIn _ _) (allBoundIn_neg (allBoundIn_eq _ _ _ _)))))
      (fun _ _ v hv s => by simp only [Form.subst, isWord_subst _ v (by omega), blocks7_subst _ _ v (by omega), Term.subst])
      hw ho ?_
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (impI (impI (impI ?_))))
    let Δ := [Blocks7 (.var 700) (.var 710), .neg (.eq (.var 700) .zero), IsWord (.var 700)]
    have hFr : ∀ u, 600 ≤ u → u ≤ 603 → FreshInCtx u Δ := fun u _ _ =>
      freshInCtx_cons (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))
    have hG : ∀ u, 600 ≤ u → u ≤ 603 → u ∉ (Form.neg (.eq (.var 710) .zero)).freeVars := fun u _ _ =>
      not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]))
    refine isWord_cases 600 601 (by decide) (by decide) (by decide) (tbv 700)
      (by simp [Term.vars]) (by simp [Term.vars])
      (hFr 600 (by omega) (by omega)) (hFr 601 (by omega) (by omega))
      (hG 600 (by omega) (by omega)) (hG 601 (by omega) (by omega))
      (weakHead (weakHead assumeHead)) ?_ ?_
    · exact botE (negE (weakHead (weakHead assumeHead)) assumeHead)
    · let Δ1 := Form.and (.eq (.var 700) (consT (.var 600) (.var 601))) (IsWord (.var 601)) :: Δ
      have hBc : Prov Δ1 (Blocks7 (consT (.var 600) (.var 601)) (.var 710)) :=
        blocks7_congr (to900v 700) (to900v 710) (to900 (termBelow_consT (tbv 600) (tbv 601))) (to900v 710)
          (andEL assumeHead) (eqRefl _) (weakHead assumeHead)
      have hFr602 : FreshInCtx 602 Δ1 :=
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars])
            (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars])))
          (hFr 602 (by omega) (by omega))
      have hFr603 : FreshInCtx 603 Δ1 :=
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars])
            (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars])))
          (hFr 603 (by omega) (by omega))
      refine casesNat 603 (.var 600) (by simp [Term.vars]) hFr603 (hG 603 (by omega) (by omega)) ?_ ?_
      · have hB0 : Prov (Form.eq (.var 600) .zero :: Δ1) (Blocks7 (consT .zero (.var 601)) (.var 710)) :=
          blocks7_congr (to900 (termBelow_consT (tbv 600) (tbv 601))) (to900v 710)
            (to900 (termBelow_consT tb0 (tbv 601))) (to900v 710)
            (cons_congr assumeHead (eqRefl _)) (eqRefl _) (weakHead hBc)
        have hE0 : Prov (Form.eq (.var 600) .zero :: Δ1) _ := blocks7_elim_cons_zero 602 (by decide) (tbv 601) (tbv 710)
          ⟨by simp [Term.vars], by simp [Term.vars]⟩ hB0
        refine exE 602 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) hFr602)
          (hG 602 (by omega) (by omega)) hE0 ?_
        exact negI (negE (push7T_ne_zero (zero_lt_num (d := dP) (by decide))) (eqTrans (eqSymm (andEL (weakHead assumeHead))) assumeHead))
      · have hBs : Prov (Form.eq (.var 600) (.succ (.var 603)) :: Δ1)
            (Blocks7 (consT (.succ (.var 603)) (.var 601)) (.var 710)) :=
          blocks7_congr (to900 (termBelow_consT (tbv 600) (tbv 601))) (to900v 710)
            (to900 (termBelow_consT (termBelow_succ (tbv 603)) (tbv 601))) (to900v 710)
            (cons_congr assumeHead (eqRefl _)) (eqRefl _) (weakHead hBc)
        have hEs : Prov (Form.eq (.var 600) (.succ (.var 603)) :: Δ1) _ := blocks7_elim_cons_succ 602 (by decide) (tbv 603) (tbv 601) (tbv 710)
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ hBs
        refine exE 602 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) hFr602)
          (hG 602 (by omega) (by omega)) hEs ?_
        exact negI (negE (push7T_ne_zero (zero_lt_num (d := dX) (by decide))) (eqTrans (eqSymm (andEL (weakHead assumeHead))) assumeHead))
  exact impE (impE (impE hClosed hW) hne) hB

theorem blocks7_app {Γ : List Form} {a b ab ba bb out : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hab : TermBelow 800 ab)
    (hba : TermBelow 800 ba) (hbb : TermBelow 800 bb) (ho : TermBelow 800 out)
    (hWa : Prov Γ (IsWord a)) (hWb : Prov Γ (IsWord b)) (hApp : Prov Γ (App a b ab))
    (hBa : Prov Γ (Blocks7 a ba)) (hBb : Prov Γ (Blocks7 b bb)) (hBab : Prov Γ (Blocks7 ab out)) :
    Prov Γ (Push7 ba bb out) := by
  let F (x y by_ : Term) : Form :=
    .imp (Blocks7 y by_) (.ex hv0 (.ex hv1 (.ex hv2
      (.and (App x y (.var hv0)) (.and (Blocks7 x (.var hv1)) (.and (Blocks7 (.var hv0) (.var hv2)) (Push7 (.var hv1) by_ (.var hv2))))))))
  have hFB : ∀ x y by_, AllBoundIn 800 906 (F x y by_) := fun _ _ _ =>
    allBoundIn_imp (blocks7_boundIn _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (app_boundIn _ _ _)
        (allBoundIn_and (blocks7_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _) (push7_boundIn _ _ _)))))))
  have hFFV : ∀ x y by_ z, z ∈ (F x y by_).freeVars → z ∈ x.vars ∨ z ∈ y.vars ∨ z ∈ by_.vars := fun _ _ _ z hz => by
    simp only [F, Form.ex, Form.and, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h1 | ⟨⟨⟨h2, hn2⟩, hn1⟩, hn0⟩
    · rcases blocks7_freeVars _ _ z h1 with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
    · rcases h2 with h2a | h2b | h2c | h2d
      · rcases app_freeVars _ _ _ z h2a with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · simp [Term.vars] at h; omega
      · rcases blocks7_freeVars _ _ z h2b with h | h
        · exact Or.inl h
        · simp [Term.vars] at h; omega
      · rcases blocks7_freeVars _ _ z h2c with h | h <;> (simp [Term.vars] at h; omega)
      · rcases push7_freeVars _ _ _ z h2d with h | h | h
        · simp [Term.vars] at h; omega
        · exact Or.inr (Or.inr h)
        · simp [Term.vars] at h; omega
  have hFSub : ∀ x y by_ v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x y by_).subst v s = F (x.subst v s) (y.subst v s) (by_.subst v s) :=
    fun _ _ _ v hv _ => by
      simp only [F, Form.ex, Form.and, Form.subst, show hv0 ≠ v by omega, show hv1 ≠ v by omega, show hv2 ≠ v by omega, ↓reduceIte,
        blocks7_subst _ _ v (by omega), app_subst _ _ _ v (by omega), push7_subst_form _ _ _ v (by omega), Term.subst]
  -- Finish via `close_inst6` on `a=700, b=701, ab=702, ba=703, bb=704, out=705`
  have hClosed : Prov Γ (.imp (IsWord a) (.imp (IsWord b) (.imp (App a b ab) (.imp (Blocks7 a ba) (.imp (Blocks7 b bb) (.imp (Blocks7 ab out) (Push7 ba bb out))))))) := by
    refine close_inst6 (Γ := Γ)
      (fun a' b' ab' ba' bb' out' => .imp (IsWord a') (.imp (IsWord b') (.imp (App a' b' ab')
        (.imp (Blocks7 a' ba') (.imp (Blocks7 b' bb') (.imp (Blocks7 ab' out') (Push7 ba' bb' out')))))))
      (fun _ _ _ _ _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (app_boundIn _ _ _)
        (allBoundIn_imp (blocks7_boundIn _ _) (allBoundIn_imp (blocks7_boundIn _ _) (allBoundIn_imp (blocks7_boundIn _ _) (push7_boundIn _ _ _)))))))
      (fun _ _ _ _ _ _ v hv s => by
        simp only [Form.subst, isWord_subst _ v (by omega), app_subst _ _ _ v (by omega),
          blocks7_subst _ _ v (by omega), push7_subst_form _ _ _ v (by omega)])
      ha hb hab hba hbb ho ?_
    refine impI (impI (impI (impI (impI (impI ?_)))))
    let Δ := [Blocks7 (.var 702) (.var 705), Blocks7 (.var 701) (.var 704), Blocks7 (.var 700) (.var 703),
      App (.var 700) (.var 701) (.var 702), IsWord (.var 701), IsWord (.var 700)]
    have hW700 : Prov Δ (IsWord (.var 700)) := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
    have hW701 : Prov Δ (IsWord (.var 701)) := weakHead (weakHead (weakHead (weakHead assumeHead)))
    have hBb704 : Prov Δ (Blocks7 (.var 701) (.var 704)) := weakHead assumeHead
    have hEx0 : Prov Δ _ := impE (word_ind_fn2 (Γ := Δ) F hFB hFFV hFSub (by
      refine impI ?_
      refine exI_below hv0 (.var 710) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (app_boundIn _ _ _) (allBoundIn_and (blocks7_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _) (push7_boundIn _ _ _)))))) (tbv 710) ?_
      simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
        app_subst _ _ _ hv0 (Or.inl (by decide)), blocks7_subst _ _ hv0 (Or.inl (by decide)), push7_subst_form _ _ _ hv0 (Or.inl (by decide)),
        Term.subst, show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide]
      refine exI_below hv1 .zero _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (app_boundIn _ _ _)
        (allBoundIn_and (blocks7_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _) (push7_boundIn _ _ _))))) tb0 ?_
      simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte,
        app_subst _ _ _ hv1 (Or.inl (by decide)), blocks7_subst _ _ hv1 (Or.inl (by decide)), push7_subst_form _ _ _ hv1 (Or.inl (by decide)),
        Term.subst, show (710 : Nat) ≠ hv1 by decide, show (711 : Nat) ≠ hv1 by decide]
      refine exI_below hv2 (.var 711) _ (allBoundIn_and (app_boundIn _ _ _)
        (allBoundIn_and (blocks7_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _) (push7_boundIn _ _ _)))) (tbv 711) ?_
      simp only [Form.subst, app_subst _ _ _ hv2 (Or.inl (by decide)), blocks7_subst _ _ hv2 (Or.inl (by decide)),
        push7_subst_form _ _ _ hv2 (Or.inl (by decide)), Term.subst, show (710 : Nat) ≠ hv2 by decide, show (711 : Nat) ≠ hv2 by decide, ↓reduceIte]
      exact andI (app_nil (tbv 710)) (andI blocks7_nil (andI assumeHead (push7_nil (tbv 711))))) (by
      refine impI ?_
      let IH := Form.all 710 (.all 711 (F (.var 703) (.var 710) (.var 711)))
      let Δi := [Blocks7 (.var 710) (.var 711), IH, IsWord (.var 703)]
      have hIH : Prov Δi (F (.var 703) (.var 710) (.var 711)) :=
        inst_all_fn2 (fun y by_ => F (.var 703) y by_)
          (fun _ _ => hFB _ _ _) (fun z hz => by rcases hFFV _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ v hv s => by rw [hFSub _ _ _ v (by omega)]; simp [Term.subst, show (703 : Nat) ≠ v by omega])
          (tbv 710) (tbv 711) (weakHead assumeHead)
      have hExi : Prov Δi _ := impE hIH assumeHead
      have hFr8 : ∀ u, 800 ≤ u → u ≤ 802 → FreshInCtx u Δi := fun u _ _ =>
        freshInCtx_cons (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                               rcases hFFV _ _ _ u hm.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega)
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))
      have hGNF : ∀ u, (u < 700 ∨ (800 ≤ u ∧ u ≤ 802)) →
          u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.and (App (consT (.var 702) (.var 703)) (.var 710) (.var hv0))
            (.and (Blocks7 (consT (.var 702) (.var 703)) (.var hv1)) (.and (Blocks7 (.var hv0) (.var hv2)) (Push7 (.var hv1) (.var 711) (.var hv2)))))))).freeVars :=
        fun u hu hm => by
          rcases hFFV (consT (.var 702) (.var 703)) (.var 710) (.var 711) u (by simp only [F, Form.freeVars, List.mem_append]; exact Or.inr hm) with h | h | h
          · rcases mem_consT_vars h with h' | h' <;> simp [Term.vars] at h' <;> omega
          · simp [Term.vars] at h; omega
          · simp [Term.vars] at h; omega
      refine exE3 hv0 hv1 hv2 (hFr8 hv0 (by omega) (by omega)) (hFr8 hv1 (by omega) (by omega)) (hFr8 hv2 (by omega) (by omega))
        (hGNF hv0 (Or.inr ⟨by omega, by omega⟩)) (hGNF hv1 (Or.inr ⟨by omega, by omega⟩)) (hGNF hv2 (Or.inr ⟨by omega, by omega⟩)) hExi ?_
      let bIH := Form.and (App (.var 703) (.var 710) (.var hv0))
        (.and (Blocks7 (.var 703) (.var hv1)) (.and (Blocks7 (.var hv0) (.var hv2)) (Push7 (.var hv1) (.var 711) (.var hv2))))
      let Δ1 := bIH :: Δi
      have hFr6 : ∀ u, 600 ≤ u → u ≤ 605 → FreshInCtx u Δ1 := fun u _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))
          (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                 rcases hFFV _ _ _ u hm.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega)
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
      refine exE 600 (hFr6 600 (by omega) (by omega)) (hGNF 600 (Or.inl (by omega))) (ex_eq_var 600 (.var hv0) (by simp [Term.vars])) ?_
      refine exE 601 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr6 601 (by omega) (by omega)))
        (hGNF 601 (Or.inl (by omega))) (ex_eq_var 601 (.var hv1) (by simp [Term.vars])) ?_
      refine exE 602 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr6 602 (by omega) (by omega))))
        (hGNF 602 (Or.inl (by omega))) (ex_eq_var 602 (.var hv2) (by simp [Term.vars])) ?_
      let Δ2 := Form.eq (.var 602) (.var hv2) :: Form.eq (.var 601) (.var hv1) :: Form.eq (.var 600) (.var hv0) :: Δ1
      have hApp0 : Prov Δ2 (App (.var 703) (.var 710) (.var 600)) :=
        app_congr (to900v 703) (to900v 710) (to900v hv0) (to900v 703) (to900v 710) (to900v 600)
          (eqRefl _) (eqRefl _) (eqSymm (weakHead (weakHead assumeHead))) (andEL (weakHead (weakHead (weakHead assumeHead))))
      have hB0 : Prov Δ2 (Blocks7 (.var 703) (.var 601)) :=
        blocks7_congr (to900v 703) (to900v hv1) (to900v 703) (to900v 601) (eqRefl _) (eqSymm (weakHead assumeHead))
          (andEL (andER (weakHead (weakHead (weakHead assumeHead)))))
      have hBab0 : Prov Δ2 (Blocks7 (.var 600) (.var 602)) :=
        blocks7_congr (to900v hv0) (to900v hv2) (to900v 600) (to900v 602) (eqSymm (weakHead (weakHead assumeHead))) (eqSymm assumeHead)
          (andEL (andER (andER (weakHead (weakHead (weakHead assumeHead))))))
      have hPush0 : Prov Δ2 (Push7 (.var 601) (.var 711) (.var 602)) :=
        push7_form_congr (to900v hv1) (to900v 711) (to900v hv2) (to900v 601) (to900v 711) (to900v 602)
          (eqSymm (weakHead assumeHead)) (eqRefl _) (eqSymm assumeHead)
          (andER (andER (andER (weakHead (weakHead (weakHead assumeHead))))))
      have hPR1 : Prov Δ2 _ := pushRun_total 603 (by decide) (termBelow_num 800 dX) (tbv 702) (termBelow_push7 dP (tbv 601))
        ⟨by rw [term_vars_num]; simp, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩
      have hFrΔ2 : ∀ u, 603 ≤ u → u ≤ 605 → FreshInCtx u Δ2 := fun u _ _ =>
        freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr6 u (by omega) (by omega))))
      refine exE 603 (hFrΔ2 603 (by omega) (by omega)) (hGNF 603 (Or.inl (by omega))) hPR1 ?_
      let Δ3 := PushRun (.num dX) (.var 702) (push7 dP (.var 601)) (.var 603) :: Δ2
      have hPR2 : Prov Δ3 _ := pushRun_total 604 (by decide) (termBelow_num 800 dX) (tbv 702) (termBelow_push7 dP (tbv 602))
        ⟨by rw [term_vars_num]; simp, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩
      refine exE 604 (freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]))
        (hFrΔ2 604 (by omega) (by omega))) (hGNF 604 (Or.inl (by omega))) hPR2 ?_
      let Δ4 := PushRun (.num dX) (.var 702) (push7 dP (.var 602)) (.var 604) :: Δ3
      have hPR0 : Prov Δ4 _ := pushRun_total 605 (by decide) (termBelow_num 800 dX) (tbv 702) tb0
        ⟨by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars]⟩
      refine exE 605 (freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]))
        (freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]))
          (hFrΔ2 605 (by omega) (by omega)))) (hGNF 605 (Or.inl (by omega))) hPR0 ?_
      let Δ5 := PushRun (.num dX) (.var 702) .zero (.var 605) :: Δ4
      have hAppC : Prov Δ5 (App (consT (.var 702) (.var 703)) (.var 710) (consT (.var 702) (.var 600))) :=
        app_cons (tbv 702) (tbv 703) (tbv 710) (tbv 600) (weakHead (weakHead (weakHead hApp0)))
      have hBaC : Prov Δ5 (Blocks7 (consT (.var 702) (.var 703)) (.var 603)) :=
        blocks7_cons (tbv 702) (tbv 703) (tbv 601) (tbv 603) (weakHead (weakHead (weakHead hB0))) (weakHead (weakHead assumeHead))
      have hBabC : Prov Δ5 (Blocks7 (consT (.var 702) (.var 600)) (.var 604)) :=
        blocks7_cons (tbv 702) (tbv 600) (tbv 602) (tbv 604) (weakHead (weakHead (weakHead hBab0))) (weakHead assumeHead)
      have hPushP : Prov Δ5 (Push7 (push7 dP (.var 601)) (.var 711) (push7 dP (.var 602))) :=
        push7_cons_num (d := dP) (by decide) (by decide) (tbv 601) (tbv 711) (tbv 602) (weakHead (weakHead (weakHead hPush0)))
      have hNz605 : Prov Δ5 (Nz7 (.var 605)) :=
        pushRun_nz7 (termBelow_num 800 dX) (tbv 702) tb0 (tbv 605) (zero_lt_num (by decide)) (num_lt_radix (by decide)) nz7_nil assumeHead
      have hPush605_1 : Prov Δ5 (Push7 (.var 605) (push7 dP (.var 601)) (.var 603)) :=
        push7_pushRun (termBelow_num 800 dX) (tbv 702) (tbv 605) (termBelow_push7 dP (tbv 601)) (tbv 603)
          (zero_lt_num (by decide)) (num_lt_radix (by decide)) assumeHead (weakHead (weakHead assumeHead))
      have hPush605_2 : Prov Δ5 (Push7 (.var 605) (push7 dP (.var 602)) (.var 604)) :=
        push7_pushRun (termBelow_num 800 dX) (tbv 702) (tbv 605) (termBelow_push7 dP (tbv 602)) (tbv 604)
          (zero_lt_num (by decide)) (num_lt_radix (by decide)) assumeHead (weakHead assumeHead)
      have hPushC : Prov Δ5 (Push7 (.var 603) (.var 711) (.var 604)) :=
        push7_assoc (tbv 605) (termBelow_push7 dP (tbv 601)) (tbv 711) (tbv 603) (termBelow_push7 dP (tbv 602)) (tbv 604)
          hNz605 hPush605_1 hPushP hPush605_2
      refine exI_below hv0 (consT (.var 702) (.var 600)) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (app_boundIn _ _ _) (allBoundIn_and (blocks7_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _) (push7_boundIn _ _ _))))))
        (termBelow_consT (tbv 702) (tbv 600)) ?_
      simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
        app_subst _ _ _ hv0 (Or.inl (by decide)), blocks7_subst _ _ hv0 (Or.inl (by decide)), push7_subst_form _ _ _ hv0 (Or.inl (by decide)),
        consT_subst, Term.subst, show (702 : Nat) ≠ hv0 by decide, show (703 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide]
      refine exI_below hv1 (.var 603) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (app_boundIn _ _ _)
        (allBoundIn_and (blocks7_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _) (push7_boundIn _ _ _))))) (tbv 603) ?_
      simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte,
        app_subst _ _ _ hv1 (Or.inl (by decide)), blocks7_subst _ _ hv1 (Or.inl (by decide)), push7_subst_form _ _ _ hv1 (Or.inl (by decide)),
        consT_subst, Term.subst, show (702 : Nat) ≠ hv1 by decide, show (703 : Nat) ≠ hv1 by decide, show (710 : Nat) ≠ hv1 by decide, show (711 : Nat) ≠ hv1 by decide, show (600 : Nat) ≠ hv1 by decide]
      refine exI_below hv2 (.var 604) _ (allBoundIn_and (app_boundIn _ _ _)
        (allBoundIn_and (blocks7_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _) (push7_boundIn _ _ _)))) (tbv 604) ?_
      simp only [Form.subst, app_subst _ _ _ hv2 (Or.inl (by decide)), blocks7_subst _ _ hv2 (Or.inl (by decide)),
        push7_subst_form _ _ _ hv2 (Or.inl (by decide)), consT_subst, Term.subst, show (702 : Nat) ≠ hv2 by decide, show (703 : Nat) ≠ hv2 by decide,
        show (710 : Nat) ≠ hv2 by decide, show (711 : Nat) ≠ hv2 by decide, show (600 : Nat) ≠ hv2 by decide, show (603 : Nat) ≠ hv2 by decide, ↓reduceIte]
      exact andI hAppC (andI hBaC (andI hBabC hPushC))) (tbv 700) (tbv 701) (tbv 704) hW700) hBb704
    have hFr : ∀ u, (600 ≤ u ∧ u ≤ 605) ∨ (800 ≤ u ∧ u ≤ 802) → FreshInCtx u Δ := fun u hu =>
      freshInCtx_cons (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))))
    have hG : ∀ u, (600 ≤ u ∧ u ≤ 605) ∨ (800 ≤ u ∧ u ≤ 802) → u ∉ (Push7 (.var 703) (.var 704) (.var 705)).freeVars := fun u hu =>
      push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE3 hv0 hv1 hv2 (hFr hv0 (Or.inr ⟨by omega, by omega⟩)) (hFr hv1 (Or.inr ⟨by omega, by omega⟩)) (hFr hv2 (Or.inr ⟨by omega, by omega⟩))
      (hG hv0 (Or.inr ⟨by omega, by omega⟩)) (hG hv1 (Or.inr ⟨by omega, by omega⟩)) (hG hv2 (Or.inr ⟨by omega, by omega⟩)) hEx0 ?_
    let bW := Form.and (App (.var 700) (.var 701) (.var hv0))
      (.and (Blocks7 (.var 700) (.var hv1)) (.and (Blocks7 (.var hv0) (.var hv2)) (Push7 (.var hv1) (.var 704) (.var hv2))))
    let Δ1 := bW :: Δ
    have hFr1 : ∀ u, 600 ≤ u → u ≤ 602 → FreshInCtx u Δ1 := fun u _ _ =>
      freshInCtx_cons (not_mem_freeVars_and (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))
        (hFr u (Or.inl ⟨by omega, by omega⟩))
    refine exE 600 (hFr1 600 (by omega) (by omega)) (hG 600 (Or.inl ⟨by omega, by omega⟩)) (ex_eq_var 600 (.var hv0) (by simp [Term.vars])) ?_
    refine exE 601 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr1 601 (by omega) (by omega)))
      (hG 601 (Or.inl ⟨by omega, by omega⟩)) (ex_eq_var 601 (.var hv1) (by simp [Term.vars])) ?_
    refine exE 602 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr1 602 (by omega) (by omega))))
      (hG 602 (Or.inl ⟨by omega, by omega⟩)) (ex_eq_var 602 (.var hv2) (by simp [Term.vars])) ?_
    let Δ2 := Form.eq (.var 602) (.var hv2) :: Form.eq (.var 601) (.var hv1) :: Form.eq (.var 600) (.var hv0) :: Δ1
    have hApp6 : Prov Δ2 (App (.var 700) (.var 701) (.var 600)) :=
      app_congr (to900v 700) (to900v 701) (to900v hv0) (to900v 700) (to900v 701) (to900v 600)
        (eqRefl _) (eqRefl _) (eqSymm (weakHead (weakHead assumeHead))) (andEL (weakHead (weakHead (weakHead assumeHead))))
    have hBa6 : Prov Δ2 (Blocks7 (.var 700) (.var 601)) :=
      blocks7_congr (to900v 700) (to900v hv1) (to900v 700) (to900v 601) (eqRefl _) (eqSymm (weakHead assumeHead))
        (andEL (andER (weakHead (weakHead (weakHead assumeHead)))))
    have hBab6 : Prov Δ2 (Blocks7 (.var 600) (.var 602)) :=
      blocks7_congr (to900v hv0) (to900v hv2) (to900v 600) (to900v 602) (eqSymm (weakHead (weakHead assumeHead))) (eqSymm assumeHead)
        (andEL (andER (andER (weakHead (weakHead (weakHead assumeHead))))))
    have hP6 : Prov Δ2 (Push7 (.var 601) (.var 704) (.var 602)) :=
      push7_form_congr (to900v hv1) (to900v 704) (to900v hv2) (to900v 601) (to900v 704) (to900v 602)
        (eqSymm (weakHead assumeHead)) (eqRefl _) (eqSymm assumeHead)
        (andER (andER (andER (weakHead (weakHead (weakHead assumeHead))))))
    have hW2a : Prov Δ2 (IsWord (.var 700)) := weakHead (weakHead (weakHead (weakHead hW700)))
    have hW2b : Prov Δ2 (IsWord (.var 701)) := weakHead (weakHead (weakHead (weakHead hW701)))
    have hAppOrig : Prov Δ2 (App (.var 700) (.var 701) (.var 702)) :=
      weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    have hBaOrig : Prov Δ2 (Blocks7 (.var 700) (.var 703)) :=
      weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    have hBabOrig : Prov Δ2 (Blocks7 (.var 702) (.var 705)) :=
      weakHead (weakHead (weakHead (weakHead assumeHead)))
    have hEqAb : Prov Δ2 (.eq (.var 600) (.var 702)) :=
      app_unique (tbv 700) (tbv 701) (tbv 600) (tbv 702) hW2a hApp6 hAppOrig
    have hWab : Prov Δ2 (IsWord (.var 702)) :=
      app_isWord (tbv 700) (tbv 701) (tbv 702) hW2a hW2b hAppOrig
    have hEqBa : Prov Δ2 (.eq (.var 601) (.var 703)) :=
      blocks7_unique (tbv 700) (tbv 601) (tbv 703) hW2a hBa6 hBaOrig
    have hBab6' : Prov Δ2 (Blocks7 (.var 702) (.var 602)) :=
      blocks7_congr (to900v 600) (to900v 602) (to900v 702) (to900v 602) hEqAb (eqRefl _) hBab6
    have hEqOut : Prov Δ2 (.eq (.var 602) (.var 705)) :=
      blocks7_unique (tbv 702) (tbv 602) (tbv 705) hWab hBab6' hBabOrig
    exact push7_form_congr (to900v 601) (to900v 704) (to900v 602) (to900v 703) (to900v 704) (to900v 705)
      hEqBa (eqRefl _) hEqOut hP6
  exact impE (impE (impE (impE (impE (impE hClosed hWa) hWb) hApp) hBa) hBb) hBab

theorem blocks7_app_out {Γ : List Form} {a b ab ba bb out : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hab : TermBelow 800 ab)
    (hba : TermBelow 800 ba) (hbb : TermBelow 800 bb) (ho : TermBelow 800 out)
    (hWa : Prov Γ (IsWord a)) (hWb : Prov Γ (IsWord b)) (hApp : Prov Γ (App a b ab))
    (hBa : Prov Γ (Blocks7 a ba)) (hBb : Prov Γ (Blocks7 b bb)) (hPush : Prov Γ (Push7 ba bb out)) :
    Prov Γ (Blocks7 ab out) := by
  have hClosed : Prov Γ (.imp (IsWord a) (.imp (IsWord b) (.imp (App a b ab) (.imp (Blocks7 a ba) (.imp (Blocks7 b bb) (.imp (Push7 ba bb out) (Blocks7 ab out))))))) := by
    refine close_inst6 (Γ := Γ)
      (fun a' b' ab' ba' bb' out' => .imp (IsWord a') (.imp (IsWord b') (.imp (App a' b' ab')
        (.imp (Blocks7 a' ba') (.imp (Blocks7 b' bb') (.imp (Push7 ba' bb' out') (Blocks7 ab' out')))))))
      (fun _ _ _ _ _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (app_boundIn _ _ _)
        (allBoundIn_imp (blocks7_boundIn _ _) (allBoundIn_imp (blocks7_boundIn _ _) (allBoundIn_imp (push7_boundIn _ _ _) (blocks7_boundIn _ _)))))))
      (fun _ _ _ _ _ _ v hv s => by
        simp only [Form.subst, isWord_subst _ v (by omega), app_subst _ _ _ v (by omega),
          blocks7_subst _ _ v (by omega), push7_subst_form _ _ _ v (by omega)])
      ha hb hab hba hbb ho ?_
    refine impI (impI (impI (impI (impI (impI ?_)))))
    let Δ := [Push7 (.var 703) (.var 704) (.var 705), Blocks7 (.var 701) (.var 704), Blocks7 (.var 700) (.var 703),
      App (.var 700) (.var 701) (.var 702), IsWord (.var 701), IsWord (.var 700)]
    have hWab : Prov Δ (IsWord (.var 702)) :=
      app_isWord (tbv 700) (tbv 701) (tbv 702) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead (weakHead assumeHead)))
    have hEx : Prov Δ _ := blocks7_total 600 (by decide) (tbv 702) (by simp [Term.vars]) hWab
    have hFr600 : FreshInCtx 600 Δ :=
      freshInCtx_cons (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))))))
    refine exE 600 hFr600 (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars])) hEx ?_
    let Δ1 := Blocks7 (.var 702) (.var 600) :: Δ
    have hWa1 : Prov Δ1 (IsWord (.var 700)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    have hWb1 : Prov Δ1 (IsWord (.var 701)) := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
    have hBa1 : Prov Δ1 (Blocks7 (.var 700) (.var 703)) := weakHead (weakHead (weakHead assumeHead))
    have hPush600 : Prov Δ1 (Push7 (.var 703) (.var 704) (.var 600)) :=
      blocks7_app (tbv 700) (tbv 701) (tbv 702) (tbv 703) (tbv 704) (tbv 600)
        hWa1 hWb1 (weakHead (weakHead (weakHead (weakHead assumeHead)))) hBa1 (weakHead (weakHead assumeHead)) assumeHead
    have hNzBa : Prov Δ1 (Nz7 (.var 703)) := data7_to_nz7 (tbv 703) (blocks7_data7 (tbv 700) (tbv 703) hWa1 hBa1)
    have hEq : Prov Δ1 (.eq (.var 600) (.var 705)) :=
      push7_unique (tbv 703) (tbv 704) (tbv 600) (tbv 705) hNzBa hPush600 (weakHead assumeHead)
    exact blocks7_congr (to900v 702) (to900v 600) (to900v 702) (to900v 705) (eqRefl _) hEq assumeHead
  exact impE (impE (impE (impE (impE (impE hClosed hWa) hWb) hApp) hBa) hBb) hPush

theorem blocks7_repZero {Γ : List Form} {n rz out : Term}
    (hn : TermBelow 800 n) (hrz : TermBelow 800 rz) (ho : TermBelow 800 out)
    (hRz : Prov Γ (RepZero n rz)) (hB : Prov Γ (Blocks7 rz out)) :
    Prov Γ (PushRun (.num dP) n .zero out) := by
  let F (k r o : Term) : Form := .imp (RepZero k r) (.imp (Blocks7 r o) (PushRun (.num dP) k .zero o))
  have hFB : ∀ k r o, AllBoundIn 800 906 (F k r o) := fun _ _ _ =>
    allBoundIn_imp (repZero_boundIn _ _) (allBoundIn_imp (blocks7_boundIn _ _) (pushRun_boundIn _ _ _ _))
  have hFFV : ∀ k r o z, z ∈ (F k r o).freeVars → z ∈ k.vars ∨ z ∈ r.vars ∨ z ∈ o.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3
    · rcases repZero_freeVars _ _ z h1 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    · rcases blocks7_freeVars _ _ z h2 with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
    · rcases pushRun_freeVars _ _ _ _ z h3 with h | h | h | h
      · rw [term_vars_num] at h; exact nomatch h
      · exact Or.inl h
      · simp [Term.vars] at h
      · exact Or.inr (Or.inr h)
  have hFSub : ∀ k r o v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F k r o).subst v s = F (k.subst v s) (r.subst v s) (o.subst v s) :=
    fun _ _ _ v hv _ => by
      simp only [F, Form.subst, repZero_subst _ _ v (by omega), blocks7_subst _ _ v (by omega),
        pushRun_subst _ _ _ _ v (by omega), term_subst_num, Term.subst]
  have hAll := nat_ind_fn2 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI ?_)
    let Δ := [Blocks7 (.var 710) (.var 711), RepZero .zero (.var 710)]
    have hRz0 : Prov Δ (.eq (.var 710) .zero) := repZero_elim_zero (tbv 710) (weakHead assumeHead)
    have hB0 : Prov Δ (Blocks7 .zero (.var 711)) :=
      blocks7_congr (to900v 710) (to900v 711) (to900 tb0) (to900v 711) hRz0 (eqRefl _) assumeHead
    exact pushRun_congr (to900 (termBelow_num 800 dP)) (to900 tb0) (to900 tb0) (to900 tb0)
      (to900 (termBelow_num 800 dP)) (to900 tb0) (to900 tb0) (to900v 711)
      (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm (blocks7_elim_nil (tbv 711) hB0))
      (pushRun_zero (termBelow_num 800 dP) tb0)) (by
    refine impI (impI ?_)
    let IH := Form.all 710 (.all 711 (F (.var 700) (.var 710) (.var 711)))
    let Δ := [Blocks7 (.var 710) (.var 711), RepZero (.succ (.var 700)) (.var 710), IH]
    have hErz : Prov Δ _ := repZero_elim_succ 600 (by decide) (tbv 700) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead)
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ := fun u hu =>
      freshInCtx_cons (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (repZero_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                               rcases hFFV _ _ _ u hm.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)))
    have hG : ∀ u, u < 700 → u ∉ (PushRun (.num dP) (.succ (.var 700)) .zero (.var 711)).freeVars := fun u hu =>
      pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega)
    refine exE 600 (hFr 600 (by omega)) (hG 600 (by omega)) hErz ?_
    let Δ1 := Form.and (.eq (.var 710) (consT .zero (.var 600))) (RepZero (.var 700) (.var 600)) :: Δ
    have hBc : Prov Δ1 (Blocks7 (consT .zero (.var 600)) (.var 711)) :=
      blocks7_congr (to900v 710) (to900v 711) (to900 (termBelow_consT tb0 (tbv 600))) (to900v 711)
        (andEL assumeHead) (eqRefl _) (weakHead assumeHead)
    have hEb := blocks7_elim_cons_zero 601 (by decide) (tbv 600) (tbv 711) ⟨by simp [Term.vars], by simp [Term.vars]⟩ hBc
    refine exE 601 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
      (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars]))) (hFr 601 (by omega))) (hG 601 (by omega)) hEb ?_
    let Δ2 := Form.and (.eq (.var 711) (push7 dP (.var 601))) (Blocks7 (.var 600) (.var 601)) :: Δ1
    have hIH : Prov Δ2 (F (.var 700) (.var 600) (.var 601)) :=
      inst_all_fn2 (fun r o => F (.var 700) r o)
        (fun _ _ => hFB _ _ _) (fun z hz => by rcases hFFV _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ v hv s => by rw [hFSub _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
        (tbv 600) (tbv 601) (weakHead (weakHead (weakHead (weakHead assumeHead))))
    have hPR0 : Prov Δ2 (PushRun (.num dP) (.var 700) .zero (.var 601)) :=
      impE (impE hIH (andER (weakHead assumeHead))) (andER assumeHead)
    exact pushRun_congr (to900 (termBelow_num 800 dP)) (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900 (termBelow_push7 dP (tbv 601)))
      (to900 (termBelow_num 800 dP)) (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v 711)
      (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm (andEL assumeHead))
      (pushRun_succ (termBelow_num 800 dP) (tbv 700) tb0 (tbv 601) hPR0)) hn hrz ho
  exact impE (impE hAll hRz) hB

theorem blocks7_xcount7 {Γ : List Form} {w s sz b : Term}
    (hw : TermBelow 800 w) (hs : TermBelow 800 s) (hsz : TermBelow 800 sz) (hb : TermBelow 800 b)
    (hW : Prov Γ (IsWord w)) (hSS : Prov Γ (SumSize w s sz)) (hB : Prov Γ (Blocks7 w b)) :
    Prov Γ (XCount7 b s) := by
  let F (a s' sz' b' : Term) : Form := .imp (SumSize a s' sz') (.imp (Blocks7 a b') (XCount7 b' s'))
  have hFB : ∀ a s' sz' b', AllBoundIn 800 906 (F a s' sz' b') := fun _ _ _ _ =>
    allBoundIn_imp (sumSize_boundIn _ _ _) (allBoundIn_imp (blocks7_boundIn _ _) (xCount7_boundIn _ _))
  have hFFV : ∀ a s' sz' b' z, z ∈ (F a s' sz' b').freeVars → z ∈ a.vars ∨ z ∈ s'.vars ∨ z ∈ sz'.vars ∨ z ∈ b'.vars := fun _ _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3
    · rcases sumSize_freeVars _ _ _ z h1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases blocks7_freeVars _ _ z h2 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases xCount7_freeVars _ _ z h3 with h | h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
  have hFSub : ∀ a s' sz' b' v, (v < 800 ∨ 906 ≤ v) → ∀ t,
      (F a s' sz' b').subst v t = F (a.subst v t) (s'.subst v t) (sz'.subst v t) (b'.subst v t) := fun _ _ _ _ v hv _ => by
    simp only [F, Form.subst, sumSize_subst _ _ _ v (by omega), blocks7_subst _ _ v (by omega), xCount7_subst _ _ v (by omega)]
  have hAll := word_ind_fn3 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI ?_)
    let Δ := [Blocks7 .zero (.var 712), SumSize .zero (.var 710) (.var 711)]
    have hS0 : Prov Δ (.eq (.var 710) .zero) := andEL (sumSize_elim_nil (tbv 710) (tbv 711) (weakHead assumeHead))
    have hB0 : Prov Δ (.eq (.var 712) .zero) := blocks7_elim_nil (tbv 712) assumeHead
    exact xCount7_congr (to900 tb0) (to900 tb0) (to900v 712) (to900v 710) (eqSymm hB0) (eqSymm hS0) xCount7_nil) (by
    refine impI (impI ?_)
    let IH := Form.all 710 (.all 711 (.all 712 (F (.var 703) (.var 710) (.var 711) (.var 712))))
    let Δ := [Blocks7 (consT (.var 702) (.var 703)) (.var 712), SumSize (consT (.var 702) (.var 703)) (.var 710) (.var 711), IH, IsWord (.var 703)]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ := fun u hu =>
      freshInCtx_cons (blocks7_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
        (freshInCtx_cons (sumSize_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                               rcases hFFV _ _ _ _ u hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega)
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
    have hG : ∀ u, u < 700 → u ∉ (XCount7 (.var 712) (.var 710)).freeVars := fun u hu =>
      xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    have hEss : Prov Δ _ := sumSize_elim_cons 600 601 (by decide) (by decide) (by decide) (tbv 702) (tbv 703) (tbv 710) (tbv 711)
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead)
    refine exE2 600 601 (hFr 600 (by omega)) (hFr 601 (by omega)) (hG 600 (by omega)) (hG 601 (by omega)) hEss ?_
    let bSS := Form.and (.and (.eq (.var 710) (.add (.var 702) (.var 600)))
      (.eq (.var 711) (.add (.succ (.var 702)) (.var 601)))) (SumSize (.var 703) (.var 600) (.var 601))
    let Δ1 := bSS :: Δ
    have hEb : Prov Δ1 _ := blocks7_elim_cons 602 (by decide) (tbv 702) (tbv 703) (tbv 712)
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
    refine exE 602 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
      (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])))
      (sumSize_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr 602 (by omega)))
      (hG 602 (by omega)) hEb ?_
    let Δ2 := Form.and (Blocks7 (.var 703) (.var 602)) (PushRun (.num dX) (.var 702) (push7 dP (.var 602)) (.var 712)) :: Δ1
    have hIH : Prov Δ2 (F (.var 703) (.var 600) (.var 601) (.var 602)) :=
      inst_all_fn3 (fun s' sz' b' => F (.var 703) s' sz' b')
        (fun _ _ _ => hFB _ _ _ _) (fun z hz => by rcases hFFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ _ v hv t => by rw [hFSub _ _ _ _ v (by omega)]; simp [Term.subst, show (703 : Nat) ≠ v by omega])
        (tbv 600) (tbv 601) (tbv 602) (weakHead (weakHead (weakHead (weakHead assumeHead))))
    have hXC602 : Prov Δ2 (XCount7 (.var 602) (.var 600)) :=
      impE (impE hIH (andER (weakHead assumeHead))) (andEL assumeHead)
    have hXC_P : Prov Δ2 (XCount7 (push7 dP (.var 602)) (.var 600)) :=
      xCount7_cons_P (tbv 602) (tbv 600) hXC602
    have hPR0 : Prov Δ2 _ := pushRun_total 603 (by decide) (termBelow_num 800 dX) (tbv 702) tb0
      ⟨by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars]⟩
    have hFr603 : FreshInCtx 603 Δ2 :=
      freshInCtx_cons (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars])))
        (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
          (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])))
          (sumSize_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr 603 (by omega)))
    refine exE 603 hFr603 (hG 603 (by omega)) hPR0 ?_
    let Δ3 := PushRun (.num dX) (.var 702) .zero (.var 603) :: Δ2
    have hD603 : Prov Δ3 (Data7 (.var 603)) := pushRun_dX_data7 (tbv 702) tb0 (tbv 603) data7_nil assumeHead
    have hPush : Prov Δ3 (Push7 (.var 603) (push7 dP (.var 602)) (.var 712)) :=
      push7_pushRun (termBelow_num 800 dX) (tbv 702) (tbv 603) (termBelow_push7 dP (tbv 602)) (tbv 712)
        (zero_lt_num (by decide)) (num_lt_radix (by decide)) assumeHead (andER (weakHead assumeHead))
    have hXC603 : Prov Δ3 (XCount7 (.var 603) (.var 702)) :=
      xCount7_pushRun_dX (tbv 702) (tbv 603) assumeHead
    have hXC_add : Prov Δ3 (XCount7 (.var 712) (.add (.var 702) (.var 600))) :=
      xCount7_push7 (tbv 603) (termBelow_push7 dP (tbv 602)) (tbv 712) (tbv 702) (tbv 600)
        hD603 hPush hXC603 (weakHead hXC_P)
    exact xCount7_congr (to900v 712) (to900 (termBelow_add (tbv 702) (tbv 600))) (to900v 712) (to900v 710)
      (eqRefl _) (eqSymm (andEL (andEL (weakHead (weakHead assumeHead))))) hXC_add) hw hs hsz hb hW
  exact impE (impE hAll hSS) hB

/-- Reversal law for `Blocks7`: `Push7 (Rev7 (Blocks7 w)) [P] = P :: Blocks7 (Rev w)`. -/
theorem blocks7_rev {Γ : List Form} {w rw bw brw rbw : Term}
    (hw : TermBelow 800 w) (hrw : TermBelow 800 rw) (hbw : TermBelow 800 bw)
    (hbrw : TermBelow 800 brw) (hrbw : TermBelow 800 rbw)
    (hW : Prov Γ (IsWord w)) (hRev : Prov Γ (Rev w rw))
    (hBw : Prov Γ (Blocks7 w bw)) (hBrw : Prov Γ (Blocks7 rw brw)) (hRbw : Prov Γ (Rev7 bw rbw)) :
    Prov Γ (Push7 rbw (push7 dP .zero) (push7 dP brw)) := by
  let F (a : Term) : Form :=
    .ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
      (.and (Rev a (.var hv0)) (.and (Blocks7 a (.var hv1))
        (.and (Blocks7 (.var hv0) (.var hv2)) (.and (Rev7 (.var hv1) (.var hv3))
          (Push7 (.var hv3) (push7 dP .zero) (push7 dP (.var hv2))))))))))
  have hFB : ∀ a, AllBoundIn 800 906 (F a) := fun _ =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (rev_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _)
        (allBoundIn_and (blocks7_boundIn _ _) (allBoundIn_and (rev7_boundIn _ _) (push7_boundIn _ _ _))))))))
  have hFFV : ∀ a z, z ∈ (F a).freeVars → z ∈ a.vars := fun _ z hz => by
    simp only [F, Form.ex, Form.and, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨⟨⟨h1, hn3⟩, hn2⟩, hn1⟩, hn0⟩
    rcases h1 with ha | hb | hc | hd | he
    · rcases rev_freeVars _ _ z ha with h | h; exact h; simp [Term.vars] at h; omega
    · rcases blocks7_freeVars _ _ z hb with h | h; exact h; simp [Term.vars] at h; omega
    · rcases blocks7_freeVars _ _ z hc with h | h <;> (simp [Term.vars] at h; omega)
    · rcases rev7_freeVars _ _ z hd with h | h <;> (simp [Term.vars] at h; omega)
    · rcases push7_freeVars _ _ _ z he with h | h | h
      · simp [Term.vars] at h; omega
      · simp [push7, radix, Term.vars, term_vars_num] at h
      · simp [push7, radix, Term.vars, term_vars_num] at h; omega
  have hFSub : ∀ a v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F a).subst v s = F (a.subst v s) := fun _ v hv _ => by
    simp only [F, Form.ex, Form.and, Form.subst, show hv0 ≠ v by omega, show hv1 ≠ v by omega, show hv2 ≠ v by omega, show hv3 ≠ v by omega, ↓reduceIte,
      rev_subst _ _ v (by omega), blocks7_subst _ _ v (by omega), rev7_subst _ _ v (by omega), push7_subst_form _ _ _ v (by omega),
      push7_subst, Term.subst]
  have hClosed : Prov Γ (.imp (IsWord w) (.imp (Rev w rw) (.imp (Blocks7 w bw) (.imp (Blocks7 rw brw) (.imp (Rev7 bw rbw)
      (Push7 rbw (push7 dP .zero) (push7 dP brw))))))) := by
    refine inst_closed_fn5 (Γ := Γ)
      (fun a' rw' bw' brw' rbw' => .imp (IsWord a') (.imp (Rev a' rw') (.imp (Blocks7 a' bw') (.imp (Blocks7 rw' brw') (.imp (Rev7 bw' rbw')
        (Push7 rbw' (push7 dP .zero) (push7 dP brw')))))))
      (fun _ _ _ _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (rev_boundIn _ _) (allBoundIn_imp (blocks7_boundIn _ _)
        (allBoundIn_imp (blocks7_boundIn _ _) (allBoundIn_imp (rev7_boundIn _ _) (push7_boundIn _ _ _))))))
      (fun _ _ _ _ _ v hv s => by
        simp only [Form.subst, isWord_subst _ v (by omega), rev_subst _ _ v (by omega),
          blocks7_subst _ _ v (by omega), rev7_subst _ _ v (by omega), push7_subst_form _ _ _ v (by omega), push7_subst, Term.subst])
      hw hrw hbw hbrw hrbw ?_
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _)
      (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _) (impI (impI (impI (impI (impI ?_)))))))))
    let Δ := [Rev7 (.var 711) (.var 713), Blocks7 (.var 710) (.var 712), Blocks7 (.var 700) (.var 711),
      Rev (.var 700) (.var 710), IsWord (.var 700)]
    have hW700 : Prov Δ (IsWord (.var 700)) := weakHead (weakHead (weakHead (weakHead assumeHead)))
    have hEx0 : Prov Δ (F (.var 700)) := word_ind_fn0 (Γ := Δ) F hFB hFFV hFSub (by
      refine exI_below hv0 .zero _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (rev_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _)
          (allBoundIn_and (rev7_boundIn _ _) (push7_boundIn _ _ _)))))))) tb0 ?_
      simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, show hv3 ≠ hv0 by decide, ↓reduceIte,
        rev_subst _ _ hv0 (Or.inl (by decide)), blocks7_subst _ _ hv0 (Or.inl (by decide)), rev7_subst _ _ hv0 (Or.inl (by decide)),
        push7_subst_form _ _ _ hv0 (Or.inl (by decide)), push7_subst, Term.subst]
      refine exI_below hv1 .zero _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (rev_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _)
          (allBoundIn_and (rev7_boundIn _ _) (push7_boundIn _ _ _))))))) tb0 ?_
      simp only [Form.subst, show hv2 ≠ hv1 by decide, show hv3 ≠ hv1 by decide, ↓reduceIte,
        rev_subst _ _ hv1 (Or.inl (by decide)), blocks7_subst _ _ hv1 (Or.inl (by decide)), rev7_subst _ _ hv1 (Or.inl (by decide)),
        push7_subst_form _ _ _ hv1 (Or.inl (by decide)), push7_subst, Term.subst]
      refine exI_below hv2 .zero _ (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (rev_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _)
          (allBoundIn_and (rev7_boundIn _ _) (push7_boundIn _ _ _)))))) tb0 ?_
      simp only [Form.subst, show hv3 ≠ hv2 by decide, ↓reduceIte,
        rev_subst _ _ hv2 (Or.inl (by decide)), blocks7_subst _ _ hv2 (Or.inl (by decide)), rev7_subst _ _ hv2 (Or.inl (by decide)),
        push7_subst_form _ _ _ hv2 (Or.inl (by decide)), push7_subst, Term.subst]
      refine exI_below hv3 .zero _
        (allBoundIn_and (rev_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _)
          (allBoundIn_and (rev7_boundIn _ _) (push7_boundIn _ _ _))))) tb0 ?_
      simp only [Form.subst, rev_subst _ _ hv3 (Or.inl (by decide)), blocks7_subst _ _ hv3 (Or.inl (by decide)),
        rev7_subst _ _ hv3 (Or.inl (by decide)), push7_subst_form _ _ _ hv3 (Or.inl (by decide)), push7_subst, Term.subst, ↓reduceIte]
      exact andI rev_nil (andI blocks7_nil (andI blocks7_nil (andI rev7_nil (push7_nil (termBelow_push7 dP tb0)))))) (by
      let Δi := [F (.var 703), IsWord (.var 703)]
      have hFr8 : ∀ u, 800 ≤ u → u ≤ 803 → FreshInCtx u Δi := fun u _ _ =>
        freshInCtx_cons (by intro hm; have := hFFV _ u hm; simp [Term.vars] at this; omega)
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))
      have hGNF : ∀ u, (u < 700 ∨ (800 ≤ u ∧ u ≤ 803)) → u ∉ (F (consT (.var 702) (.var 703))).freeVars := fun u hu hm => by
        have := hFFV _ u hm; rcases mem_consT_vars this with h | h <;> simp [Term.vars] at h <;> omega
      refine exE4 hv0 hv1 hv2 hv3 (hFr8 hv0 (by omega) (by omega)) (hFr8 hv1 (by omega) (by omega))
        (hFr8 hv2 (by omega) (by omega)) (hFr8 hv3 (by omega) (by omega))
        (hGNF hv0 (Or.inr ⟨by omega, by omega⟩)) (hGNF hv1 (Or.inr ⟨by omega, by omega⟩))
        (hGNF hv2 (Or.inr ⟨by omega, by omega⟩)) (hGNF hv3 (Or.inr ⟨by omega, by omega⟩)) assumeHead ?_
      let bIH := Form.and (Rev (.var 703) (.var hv0)) (.and (Blocks7 (.var 703) (.var hv1))
        (.and (Blocks7 (.var hv0) (.var hv2)) (.and (Rev7 (.var hv1) (.var hv3))
          (Push7 (.var hv3) (push7 dP .zero) (push7 dP (.var hv2))))))
      let Δ1 := bIH :: Δi
      have hFr6 : ∀ u, 600 ≤ u → u ≤ 610 → FreshInCtx u Δ1 := fun u _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (not_mem_freeVars_and (rev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars])) (not_mem_push7 (by simp [Term.vars]; omega)))))))
          (freshInCtx_cons (by intro hm; have := hFFV _ u hm; simp [Term.vars] at this; omega)
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))
      refine exE 600 (hFr6 600 (by omega) (by omega)) (hGNF 600 (Or.inl (by omega))) (ex_eq_var 600 (.var hv0) (by simp [Term.vars])) ?_
      refine exE 601 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr6 601 (by omega) (by omega)))
        (hGNF 601 (Or.inl (by omega))) (ex_eq_var 601 (.var hv1) (by simp [Term.vars])) ?_
      refine exE 602 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr6 602 (by omega) (by omega))))
        (hGNF 602 (Or.inl (by omega))) (ex_eq_var 602 (.var hv2) (by simp [Term.vars])) ?_
      refine exE 603 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr6 603 (by omega) (by omega)))))
        (hGNF 603 (Or.inl (by omega))) (ex_eq_var 603 (.var hv3) (by simp [Term.vars])) ?_
      let Δ2 := Form.eq (.var 603) (.var hv3) :: Form.eq (.var 602) (.var hv2) :: Form.eq (.var 601) (.var hv1) :: Form.eq (.var 600) (.var hv0) :: Δ1
      have hFrΔ2 : ∀ u, 604 ≤ u → u ≤ 610 → FreshInCtx u Δ2 := fun u _ _ =>
        freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr6 u (by omega) (by omega)))))
      -- 600 = rw', 601 = bw', 602 = brw', 603 = rbw'
      have hIHb : Prov Δ2 bIH := weakHead (weakHead (weakHead (weakHead assumeHead)))
      have hW703 : Prov Δ2 (IsWord (.var 703)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      have hRev' : Prov Δ2 (Rev (.var 703) (.var 600)) :=
        rev_congr (to900v 703) (to900v hv0) (to900v 703) (to900v 600) (eqRefl _) (eqSymm (weakHead (weakHead (weakHead assumeHead)))) (andEL hIHb)
      have hWrw' : Prov Δ2 (IsWord (.var 600)) := rev_isWord (tbv 703) (tbv 600) hW703 hRev'
      have hBw' : Prov Δ2 (Blocks7 (.var 703) (.var 601)) :=
        blocks7_congr (to900v 703) (to900v hv1) (to900v 703) (to900v 601) (eqRefl _) (eqSymm (weakHead (weakHead assumeHead))) (andEL (andER hIHb))
      have hBrw' : Prov Δ2 (Blocks7 (.var 600) (.var 602)) :=
        blocks7_congr (to900v hv0) (to900v hv2) (to900v 600) (to900v 602)
          (eqSymm (weakHead (weakHead (weakHead assumeHead)))) (eqSymm (weakHead assumeHead)) (andEL (andER (andER hIHb)))
      have hRbw' : Prov Δ2 (Rev7 (.var 601) (.var 603)) :=
        rev7_congr (to900v hv1) (to900v hv3) (to900v 601) (to900v 603)
          (eqSymm (weakHead (weakHead assumeHead))) (eqSymm assumeHead) (andEL (andER (andER (andER hIHb))))
      have hPushIH : Prov Δ2 (Push7 (.var 603) (push7 dP .zero) (push7 dP (.var 602))) :=
        push7_form_congr (to900v hv3) (to900 (termBelow_push7 dP tb0)) (termOutside_push7 dP (to900v hv2))
          (to900v 603) (to900 (termBelow_push7 dP tb0)) (to900 (termBelow_push7 dP (tbv 602)))
          (eqSymm assumeHead) (eqRefl _) (push7_congr dP (eqSymm (weakHead assumeHead))) (andER (andER (andER (andER hIHb))))
      -- Witnesses: 604 = rw = App 600 [702], 605 = xd = PushRun dX 702 0,
      -- 606 = bw = PushRun dX 702 (P::601), 607 = bd = PushRun dX 702 [P],
      -- 608 = brw = Push7 602 607, 609 = mid = Push7 602 605 (so rbw = P::609!)
      have hExRw : Prov Δ2 _ := app_total 604 (by decide) (tbv 600) (termBelow_consT (tbv 702) tb0)
        (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) hWrw'
      refine exE 604 (hFrΔ2 604 (by omega) (by omega)) (hGNF 604 (Or.inl (by omega))) hExRw ?_
      let Δ3 := App (.var 600) (consT (.var 702) .zero) (.var 604) :: Δ2
      have hFrΔ3 : ∀ u, 605 ≤ u → u ≤ 610 → FreshInCtx u Δ3 := fun u _ _ =>
        freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
          (hFrΔ2 u (by omega) (by omega))
      refine exE 605 (hFrΔ3 605 (by omega) (by omega)) (hGNF 605 (Or.inl (by omega)))
        (pushRun_total 605 (by decide) (termBelow_num 800 dX) (tbv 702) tb0 ⟨by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars]⟩) ?_
      let Δ4 := PushRun (.num dX) (.var 702) .zero (.var 605) :: Δ3
      have hFrΔ4 : ∀ u, 606 ≤ u → u ≤ 610 → FreshInCtx u Δ4 := fun u _ _ =>
        freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
          (hFrΔ3 u (by omega) (by omega))
      refine exE 606 (hFrΔ4 606 (by omega) (by omega)) (hGNF 606 (Or.inl (by omega)))
        (pushRun_total 606 (by decide) (termBelow_num 800 dX) (tbv 702) (termBelow_push7 dP (tbv 601))
          ⟨by rw [term_vars_num]; simp, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩) ?_
      let Δ5 := PushRun (.num dX) (.var 702) (push7 dP (.var 601)) (.var 606) :: Δ4
      have hFrΔ5 : ∀ u, 607 ≤ u → u ≤ 610 → FreshInCtx u Δ5 := fun u _ _ =>
        freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
          (hFrΔ4 u (by omega) (by omega))
      refine exE 607 (hFrΔ5 607 (by omega) (by omega)) (hGNF 607 (Or.inl (by omega)))
        (pushRun_total 607 (by decide) (termBelow_num 800 dX) (tbv 702) (termBelow_push7 dP tb0)
          ⟨by rw [term_vars_num]; simp, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩) ?_
      let Δ6 := PushRun (.num dX) (.var 702) (push7 dP .zero) (.var 607) :: Δ5
      have hFrΔ6 : ∀ u, 608 ≤ u → u ≤ 610 → FreshInCtx u Δ6 := fun u _ _ =>
        freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]; omega))
          (hFrΔ5 u (by omega) (by omega))
      have hNz602 : Prov Δ6 (Nz7 (.var 602)) :=
        data7_to_nz7 (tbv 602) (blocks7_data7 (tbv 600) (tbv 602) (weakHead (weakHead (weakHead (weakHead hWrw')))) (weakHead (weakHead (weakHead (weakHead hBrw')))))
      refine exE 608 (hFrΔ6 608 (by omega) (by omega)) (hGNF 608 (Or.inl (by omega)))
        (push7_total 608 (by decide) (tbv 602) (tbv 607) ⟨by simp [Term.vars], by simp [Term.vars]⟩ hNz602) ?_
      let Δ7 := Push7 (.var 602) (.var 607) (.var 608) :: Δ6
      have hFrΔ7 : FreshInCtx 609 Δ7 :=
        freshInCtx_cons (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (hFrΔ6 609 (by omega) (by omega))
      refine exE 609 hFrΔ7 (hGNF 609 (Or.inl (by omega)))
        (push7_total 609 (by decide) (tbv 602) (tbv 605) ⟨by simp [Term.vars], by simp [Term.vars]⟩ (weakHead hNz602)) ?_
      let Δ8 := Push7 (.var 602) (.var 605) (.var 609) :: Δ7
      have hRevC : Prov Δ8 (Rev (consT (.var 702) (.var 703)) (.var 604)) :=
        rev_cons (tbv 702) (tbv 703) (tbv 600) (tbv 604)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hW703))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hRev'))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      have hBwC : Prov Δ8 (Blocks7 (consT (.var 702) (.var 703)) (.var 606)) :=
        blocks7_cons (tbv 702) (tbv 703) (tbv 601) (tbv 606)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hBw'))))))
          (weakHead (weakHead (weakHead assumeHead)))
      have hBd : Prov Δ8 (Blocks7 (consT (.var 702) .zero) (.var 607)) :=
        blocks7_cons (tbv 702) tb0 tb0 (tbv 607) blocks7_nil (weakHead (weakHead assumeHead))
      have hBrwC : Prov Δ8 (Blocks7 (.var 604) (.var 608)) :=
        blocks7_app_out (tbv 600) (termBelow_consT (tbv 702) tb0) (tbv 604) (tbv 602) (tbv 607) (tbv 608)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWrw'))))))
          (isWord_cons (tbv 702) tb0 isWord_nil)
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hBrw')))))) hBd (weakHead assumeHead)
      -- Now `Rev7 606 (P::609)`!
      have hPushXdBw : Prov Δ8 (Push7 (.var 605) (push7 dP (.var 601)) (.var 606)) :=
        push7_pushRun (termBelow_num 800 dX) (tbv 702) (tbv 605) (termBelow_push7 dP (tbv 601)) (tbv 606)
          (zero_lt_num (by decide)) (num_lt_radix (by decide))
          (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead (weakHead assumeHead)))
      have hNz605 : Prov Δ8 (Nz7 (.var 605)) :=
        pushRun_nz7 (termBelow_num 800 dX) (tbv 702) tb0 (tbv 605) (zero_lt_num (by decide)) (num_lt_radix (by decide))
          nz7_nil (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hNz601 : Prov Δ8 (Nz7 (.var 601)) :=
        data7_to_nz7 (tbv 601) (blocks7_data7 (tbv 703) (tbv 601)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hW703))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hBw')))))))
      have hRevP601 : Prov Δ8 (Rev7 (push7 dP (.var 601)) (push7 dP (.var 602))) :=
        rev7_cons_push7 (termBelow_num 800 dP) (tbv 601) (tbv 603) (termBelow_push7 dP (tbv 602))
          (zero_lt_num (by decide)) (num_lt_radix (by decide)) hNz601
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hRbw'))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hPushIH))))))
      have hRevXd : Prov Δ8 (Rev7 (.var 605) (.var 605)) :=
        rev7_pushRun (termBelow_num 800 dX) (tbv 702) (tbv 605) (zero_lt_num (by decide)) (num_lt_radix (by decide))
          (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hPushP609 : Prov Δ8 (Push7 (push7 dP (.var 602)) (.var 605) (push7 dP (.var 609))) :=
        push7_cons_num (d := dP) (by decide) (by decide) (tbv 602) (tbv 605) (tbv 609) assumeHead
      have hRevBwC : Prov Δ8 (Rev7 (.var 606) (push7 dP (.var 609))) :=
        rev7_push7 (tbv 605) (termBelow_push7 dP (tbv 601)) (tbv 606) (tbv 605) (termBelow_push7 dP (tbv 602))
          (termBelow_push7 dP (tbv 609)) hNz605 (nz7_cons_num (by decide) (by decide) (tbv 601) hNz601)
          hPushXdBw hRevXd hRevP601 hPushP609
      -- Finally `Push7 (P::609) [P] (P::608)`: since `Push7 605 [P] 607` and `Push7 602 605 609` and `Push7 602 607 608`, `push7_assoc` gives `Push7 609 [P] 608`!
      have hPushXdP : Prov Δ8 (Push7 (.var 605) (push7 dP .zero) (.var 607)) :=
        push7_pushRun (termBelow_num 800 dX) (tbv 702) (tbv 605) (termBelow_push7 dP tb0) (tbv 607)
          (zero_lt_num (by decide)) (num_lt_radix (by decide))
          (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead assumeHead))
      have hPush609P : Prov Δ8 (Push7 (.var 609) (push7 dP .zero) (.var 608)) :=
        push7_assoc (tbv 602) (tbv 605) (termBelow_push7 dP tb0) (tbv 609) (tbv 607) (tbv 608)
          (weakHead (weakHead hNz602)) assumeHead hPushXdP (weakHead assumeHead)
      have hPushEnd : Prov Δ8 (Push7 (push7 dP (.var 609)) (push7 dP .zero) (push7 dP (.var 608))) :=
        push7_cons_num (d := dP) (by decide) (by decide) (tbv 609) (termBelow_push7 dP tb0) (tbv 608) hPush609P
      refine exI_below hv0 (.var 604) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (rev_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _)
          (allBoundIn_and (rev7_boundIn _ _) (push7_boundIn _ _ _)))))))) (tbv 604) ?_
      simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, show hv3 ≠ hv0 by decide, ↓reduceIte,
        rev_subst _ _ hv0 (Or.inl (by decide)), blocks7_subst _ _ hv0 (Or.inl (by decide)), rev7_subst _ _ hv0 (Or.inl (by decide)),
        push7_subst_form _ _ _ hv0 (Or.inl (by decide)), consT_subst, push7_subst, Term.subst, show (702 : Nat) ≠ hv0 by decide, show (703 : Nat) ≠ hv0 by decide]
      refine exI_below hv1 (.var 606) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (rev_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _)
          (allBoundIn_and (rev7_boundIn _ _) (push7_boundIn _ _ _))))))) (tbv 606) ?_
      simp only [Form.subst, show hv2 ≠ hv1 by decide, show hv3 ≠ hv1 by decide, ↓reduceIte,
        rev_subst _ _ hv1 (Or.inl (by decide)), blocks7_subst _ _ hv1 (Or.inl (by decide)), rev7_subst _ _ hv1 (Or.inl (by decide)),
        push7_subst_form _ _ _ hv1 (Or.inl (by decide)), consT_subst, push7_subst, Term.subst, show (702 : Nat) ≠ hv1 by decide, show (703 : Nat) ≠ hv1 by decide, show (604 : Nat) ≠ hv1 by decide]
      refine exI_below hv2 (.var 608) _ (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (rev_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _)
          (allBoundIn_and (rev7_boundIn _ _) (push7_boundIn _ _ _)))))) (tbv 608) ?_
      simp only [Form.subst, show hv3 ≠ hv2 by decide, ↓reduceIte,
        rev_subst _ _ hv2 (Or.inl (by decide)), blocks7_subst _ _ hv2 (Or.inl (by decide)), rev7_subst _ _ hv2 (Or.inl (by decide)),
        push7_subst_form _ _ _ hv2 (Or.inl (by decide)), consT_subst, push7_subst, Term.subst, show (702 : Nat) ≠ hv2 by decide, show (703 : Nat) ≠ hv2 by decide, show (604 : Nat) ≠ hv2 by decide, show (606 : Nat) ≠ hv2 by decide]
      refine exI_below hv3 (push7 dP (.var 609)) _
        (allBoundIn_and (rev_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _)
          (allBoundIn_and (rev7_boundIn _ _) (push7_boundIn _ _ _))))) (termBelow_push7 dP (tbv 609)) ?_
      simp only [Form.subst, rev_subst _ _ hv3 (Or.inl (by decide)), blocks7_subst _ _ hv3 (Or.inl (by decide)),
        rev7_subst _ _ hv3 (Or.inl (by decide)), push7_subst_form _ _ _ hv3 (Or.inl (by decide)), consT_subst, push7_subst, Term.subst,
        show (702 : Nat) ≠ hv3 by decide, show (703 : Nat) ≠ hv3 by decide, show (604 : Nat) ≠ hv3 by decide, show (606 : Nat) ≠ hv3 by decide, show (608 : Nat) ≠ hv3 by decide, ↓reduceIte]
      exact andI hRevC (andI hBwC (andI hBrwC (andI hRevBwC hPushEnd)))) (tbv 700) hW700
    -- Unpack `F (.var 700)` and equate with `710, 711, 712, 713`!
    have hFr : ∀ u, (600 ≤ u ∧ u ≤ 605) ∨ (800 ≤ u ∧ u ≤ 803) → FreshInCtx u Δ := fun u hu =>
      freshInCtx_cons (rev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))
    have hG : ∀ u, (600 ≤ u ∧ u ≤ 605) ∨ (800 ≤ u ∧ u ≤ 803) → u ∉ (Push7 (.var 713) (push7 dP .zero) (push7 dP (.var 712))).freeVars := fun u hu =>
      push7_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars])) (not_mem_push7 (by simp [Term.vars]; omega))
    refine exE4 hv0 hv1 hv2 hv3 (hFr hv0 (Or.inr ⟨by omega, by omega⟩)) (hFr hv1 (Or.inr ⟨by omega, by omega⟩))
      (hFr hv2 (Or.inr ⟨by omega, by omega⟩)) (hFr hv3 (Or.inr ⟨by omega, by omega⟩))
      (hG hv0 (Or.inr ⟨by omega, by omega⟩)) (hG hv1 (Or.inr ⟨by omega, by omega⟩))
      (hG hv2 (Or.inr ⟨by omega, by omega⟩)) (hG hv3 (Or.inr ⟨by omega, by omega⟩)) hEx0 ?_
    let bW := Form.and (Rev (.var 700) (.var hv0)) (.and (Blocks7 (.var 700) (.var hv1))
      (.and (Blocks7 (.var hv0) (.var hv2)) (.and (Rev7 (.var hv1) (.var hv3))
        (Push7 (.var hv3) (push7 dP .zero) (push7 dP (.var hv2))))))
    let Δ1 := bW :: Δ
    have hFr1 : ∀ u, 600 ≤ u → u ≤ 603 → FreshInCtx u Δ1 := fun u _ _ =>
      freshInCtx_cons (not_mem_freeVars_and (rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (not_mem_freeVars_and (rev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars])) (not_mem_push7 (by simp [Term.vars]; omega)))))))
        (hFr u (Or.inl ⟨by omega, by omega⟩))
    refine exE 600 (hFr1 600 (by omega) (by omega)) (hG 600 (Or.inl ⟨by omega, by omega⟩)) (ex_eq_var 600 (.var hv0) (by simp [Term.vars])) ?_
    refine exE 601 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr1 601 (by omega) (by omega)))
      (hG 601 (Or.inl ⟨by omega, by omega⟩)) (ex_eq_var 601 (.var hv1) (by simp [Term.vars])) ?_
    refine exE 602 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr1 602 (by omega) (by omega))))
      (hG 602 (Or.inl ⟨by omega, by omega⟩)) (ex_eq_var 602 (.var hv2) (by simp [Term.vars])) ?_
    refine exE 603 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr1 603 (by omega) (by omega)))))
      (hG 603 (Or.inl ⟨by omega, by omega⟩)) (ex_eq_var 603 (.var hv3) (by simp [Term.vars])) ?_
    let Δ2 := Form.eq (.var 603) (.var hv3) :: Form.eq (.var 602) (.var hv2) :: Form.eq (.var 601) (.var hv1) :: Form.eq (.var 600) (.var hv0) :: Δ1
    have hWb : Prov Δ2 bW := weakHead (weakHead (weakHead (weakHead assumeHead)))
    have hW2 : Prov Δ2 (IsWord (.var 700)) := weakHead (weakHead (weakHead (weakHead (weakHead hW700))))
    have hRev0 : Prov Δ2 (Rev (.var 700) (.var 600)) :=
      rev_congr (to900v 700) (to900v hv0) (to900v 700) (to900v 600) (eqRefl _) (eqSymm (weakHead (weakHead (weakHead assumeHead)))) (andEL hWb)
    have hBw0 : Prov Δ2 (Blocks7 (.var 700) (.var 601)) :=
      blocks7_congr (to900v 700) (to900v hv1) (to900v 700) (to900v 601) (eqRefl _) (eqSymm (weakHead (weakHead assumeHead))) (andEL (andER hWb))
    have hBrw0 : Prov Δ2 (Blocks7 (.var 600) (.var 602)) :=
      blocks7_congr (to900v hv0) (to900v hv2) (to900v 600) (to900v 602)
        (eqSymm (weakHead (weakHead (weakHead assumeHead)))) (eqSymm (weakHead assumeHead)) (andEL (andER (andER hWb)))
    have hRbw0 : Prov Δ2 (Rev7 (.var 601) (.var 603)) :=
      rev7_congr (to900v hv1) (to900v hv3) (to900v 601) (to900v 603)
        (eqSymm (weakHead (weakHead assumeHead))) (eqSymm assumeHead) (andEL (andER (andER (andER hWb))))
    have hPush0 : Prov Δ2 (Push7 (.var 603) (push7 dP .zero) (push7 dP (.var 602))) :=
      push7_form_congr (to900v hv3) (to900 (termBelow_push7 dP tb0)) (termOutside_push7 dP (to900v hv2))
        (to900v 603) (to900 (termBelow_push7 dP tb0)) (to900 (termBelow_push7 dP (tbv 602)))
        (eqSymm assumeHead) (eqRefl _) (push7_congr dP (eqSymm (weakHead assumeHead))) (andER (andER (andER (andER hWb))))
    have hRevOrig : Prov Δ2 (Rev (.var 700) (.var 710)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
    have hBwOrig : Prov Δ2 (Blocks7 (.var 700) (.var 711)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    have hBrwOrig : Prov Δ2 (Blocks7 (.var 710) (.var 712)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    have hRbwOrig : Prov Δ2 (Rev7 (.var 711) (.var 713)) := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
    have hEqRw : Prov Δ2 (.eq (.var 600) (.var 710)) := rev_unique (tbv 700) (tbv 600) (tbv 710) hW2 hRev0 hRevOrig
    have hEqBw : Prov Δ2 (.eq (.var 601) (.var 711)) := blocks7_unique (tbv 700) (tbv 601) (tbv 711) hW2 hBw0 hBwOrig
    have hWrw : Prov Δ2 (IsWord (.var 710)) := rev_isWord (tbv 700) (tbv 710) hW2 hRevOrig
    have hEqBrw : Prov Δ2 (.eq (.var 602) (.var 712)) :=
      blocks7_unique (tbv 710) (tbv 602) (tbv 712) hWrw
        (blocks7_congr (to900v 600) (to900v 602) (to900v 710) (to900v 602) hEqRw (eqRefl _) hBrw0) hBrwOrig
    have hNzBw : Prov Δ2 (Nz7 (.var 711)) := data7_to_nz7 (tbv 711) (blocks7_data7 (tbv 700) (tbv 711) hW2 hBwOrig)
    have hEqRbw : Prov Δ2 (.eq (.var 603) (.var 713)) :=
      rev7_unique (tbv 711) (tbv 603) (tbv 713) hNzBw
        (rev7_congr (to900v 601) (to900v 603) (to900v 711) (to900v 603) hEqBw (eqRefl _) hRbw0) hRbwOrig
    exact push7_form_congr (to900v 603) (to900 (termBelow_push7 dP tb0)) (to900 (termBelow_push7 dP (tbv 602)))
      (to900v 713) (to900 (termBelow_push7 dP tb0)) (to900 (termBelow_push7 dP (tbv 712)))
      hEqRbw (eqRefl _) (push7_congr dP hEqBrw) hPush0
  exact impE (impE (impE (impE (impE hClosed hW) hRev) hBw) hBrw) hRbw

/-! ## 2. `Len7 (xs n)`: Digit Length of `Nz7` Radix-7 Tapes -/

def len7Body : HornBody :=
  .or (.pure (.eq (.var hornV) (tup2 .zero .zero)))
      (.ex hv0 (.ex hv1 (.ex hv2
        (.and (.pure (.and (.eq (.var hornV) (tup2 (push7T (.var hv0) (.var hv1)) (.succ (.var hv2))))
                           (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix))))
              (.req (tup2 (.var hv1) (.var hv2)))))))

theorem len7Body_valid : len7Body.Valid [] :=
  ⟨valid_pure_qf rfl (by decide),
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide,
   valid_pure_qf rfl (by decide), valid_req (by decide)⟩

def Len7 (xs n : Term) : Form := hornDerivable len7Body (tup2 xs n)

theorem len7_boundIn (xs n : Term) : AllBoundIn 800 906 (Len7 xs n) :=
  hornDerivable_boundIn len7Body_valid _

theorem len7_freeVars (xs n : Term) (u : Nat) (h : u ∈ (Len7 xs n).freeVars) :
    u ∈ xs.vars ∨ u ∈ n.vars :=
  mem_tup2_vars (hornDerivable_freeVars len7Body_valid (tup2 xs n) u h)

theorem len7_not_free {xs n : Term} {u : Nat} (h1 : u ∉ xs.vars) (h2 : u ∉ n.vars) :
    u ∉ (Len7 xs n).freeVars := fun hm =>
  (len7_freeVars xs n u hm).elim h1 h2

theorem len7_subst (xs n : Term) (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (Len7 xs n).subst v s = Len7 (xs.subst v s) (n.subst v s) := by
  unfold Len7; rw [hornDerivable_subst len7Body_valid (tup2 xs n) hv s, tup2_subst]

private theorem len7_eval_subst (t : Term) :
    (len7Body.eval (hornDerivable len7Body)).subst hornV t =
    .or (.eq t (tup2 .zero .zero))
        (.ex hv0 (.ex hv1 (.ex hv2
          (.and (.and (.eq t (tup2 (push7T (.var hv0) (.var hv1)) (.succ (.var hv2))))
                      (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix)))
                (Len7 (.var hv1) (.var hv2)))))) := by
  change (Form.or (.eq (.var hornV) (tup2 .zero .zero))
    (.ex hv0 (.ex hv1 (.ex hv2
      (.and (.and (.eq (.var hornV) (tup2 (push7T (.var hv0) (.var hv1)) (.succ (.var hv2))))
                  (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix)))
            (hornDerivable len7Body (tup2 (.var hv1) (.var hv2)))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst, tup2_subst, push7T_subst, radix, term_subst_num, Term.subst,
    show hv0 ≠ hornV by decide, show hv1 ≠ hornV by decide, show hv2 ≠ hornV by decide, ↓reduceIte,
    hornDerivable_subst len7Body_valid (tup2 (.var hv1) (.var hv2)) (x := hornV) (Or.inl (by decide))]
  rfl

theorem len7_congr {Γ : List Form} {x1 n1 x2 n2 : Term}
    (hx1 : TermOutside 900 906 x1) (hn1 : TermOutside 900 906 n1)
    (hx2 : TermOutside 900 906 x2) (hn2 : TermOutside 900 906 n2)
    (ex : Prov Γ (.eq x1 x2)) (en : Prov Γ (.eq n1 n2))
    (h : Prov Γ (Len7 x1 n1)) : Prov Γ (Len7 x2 n2) :=
  hornDerivable_congr_any len7Body_valid (termOutside_tup2 hx1 hn1) (termOutside_tup2 hx2 hn2)
    (tup2_congr ex en) h

theorem len7_nil {Γ : List Form} : Prov Γ (Len7 .zero .zero) := by
  apply horn_intro len7Body_valid (termBelow_tup2 tb0 tb0)
  rw [len7_eval_subst]; exact orIL (eqRefl _)

theorem len7_cons {Γ : List Form} {d t m : Term}
    (hd : TermBelow 800 d) (ht : TermBelow 800 t) (hm : TermBelow 800 m)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (h : Prov Γ (Len7 t m)) : Prov Γ (Len7 (push7T d t) (.succ m)) := by
  apply horn_intro len7Body_valid (termBelow_tup2 (termBelow_push7T hd ht) (termBelow_succ hm))
  rw [len7_eval_subst]; apply orIR
  refine exI_below hv0 d _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))
      (len7_boundIn _ _)))) hd ?_
  simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
    tup2_subst, push7T_subst, radix, term_subst_num, len7_subst _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free d hv0 d (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv0 d (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free m hv0 d (termBelow_not_mem hm (by omega))]
  refine exI_below hv1 t _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))
      (len7_boundIn _ _))) ht ?_
  simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte,
    tup2_subst, push7T_subst, len7_subst _ _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free d hv1 t (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv1 t (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free m hv1 t (termBelow_not_mem hm (by omega))]
  refine exI_below hv2 m _
    (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))
      (len7_boundIn _ _)) hm ?_
  simp only [Form.subst, tup2_subst, push7T_subst, len7_subst _ _ hv2 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free d hv2 m (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv2 m (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free m hv2 m (termBelow_not_mem hm (by omega))]
  exact andI (andI (eqRefl _) (andI hpos hlt)) h

theorem len7_cons_num {Γ : List Form} {d : Nat} (h1 : 0 < d) (h2 : d < 7) {t m : Term}
    (ht : TermBelow 800 t) (hm : TermBelow 800 m) (h : Prov Γ (Len7 t m)) :
    Prov Γ (Len7 (push7 d t) (.succ m)) :=
  len7_cons (termBelow_num 800 d) ht hm (zero_lt_num h1) (num_lt_radix h2) h

theorem len7_elim_nil {Γ : List Form} {n : Term} (hn : TermBelow 800 n)
    (h : Prov Γ (Len7 .zero n)) : Prov Γ (.eq n .zero) := by
  have hClosed : Prov [] (.imp (Len7 .zero n) (.eq n .zero)) := by
    refine impI ?_
    have he : Prov [Len7 .zero n] _ := horn_elim len7Body_valid (termBelow_tup2 tb0 hn) assumeHead
    rw [len7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 802 → FreshInCtx u [Len7 .zero n] := fun u _ _ =>
      freshInCtx_cons (len7_not_free (by simp [Term.vars]) (termBelow_not_mem hn (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 802 → u ∉ (Form.eq n .zero).freeVars := fun u _ _ =>
      not_mem_freeVars_eq_pair (termBelow_not_mem hn (by omega)) (by simp [Term.vars])
    refine orE he (andER (pair_inj assumeHead)) ?_
    refine exE3 hv0 hv1 hv2
      (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hFr hv1 (by omega) (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (hFr hv2 (by omega) (by omega)))
      (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) assumeHead ?_
    exact botE (negE (push7T_ne_zero (andEL (andER (andEL assumeHead)))) (eqSymm (andEL (pair_inj (andEL (andEL assumeHead))))))
  exact impE (ofDerives hClosed) h

theorem len7_elim_cons {Γ : List Form} (mV : Nat) {d t n : Term}
    (hmV : mV < 800) (hd : TermBelow 800 d) (ht : TermBelow 800 t) (hn : TermBelow 800 n)
    (hm_nf : mV ∉ d.vars ∧ mV ∉ t.vars ∧ mV ∉ n.vars)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (h : Prov Γ (Len7 (push7T d t) n)) :
    Prov Γ (.ex mV (.and (.eq n (.succ (.var mV))) (Len7 t (.var mV)))) := by
  let Q := Form.ex mV (.and (.eq n (.succ (.var mV))) (Len7 t (.var mV)))
  have hClosed : Prov [] (.imp (.lt .zero d) (.imp (.lt d radix) (.imp (Len7 (push7T d t) n) Q))) := by
    refine impI (impI (impI ?_))
    let Δ0 := [Len7 (push7T d t) n, .lt d radix, .lt .zero d]
    have he : Prov Δ0 _ := horn_elim len7Body_valid (termBelow_tup2 (termBelow_push7T hd ht) hn) assumeHead
    rw [len7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 802 → FreshInCtx u Δ0 := fun u _ _ =>
      freshInCtx_cons (len7_not_free (not_mem_push7T (termBelow_not_mem hd (by omega)) (termBelow_not_mem ht (by omega))) (termBelow_not_mem hn (by omega)))
        (freshInCtx_cons (not_mem_freeVars_lt (termBelow_not_mem hd (by omega)) (by rw [radix, term_vars_num]; simp))
          (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (termBelow_not_mem hd (by omega))) (freshInCtx_nil _)))
    have hG : ∀ u, 800 ≤ u → u ≤ 802 → u ∉ Q.freeVars := fun u _ _ =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (termBelow_not_mem hn (by omega)) (by simp [Term.vars]; omega))
        (len7_not_free (termBelow_not_mem ht (by omega)) (by simp [Term.vars]; omega))))
    refine orE he (botE (negE (push7T_ne_zero (weakHead (weakHead (weakHead assumeHead)))) (andEL (pair_inj assumeHead)))) ?_
    refine exE3 hv0 hv1 hv2
      (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hFr hv1 (by omega) (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (hFr hv2 (by omega) (by omega)))
      (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) assumeHead ?_
    let bC := Form.and (.and (.eq (tup2 (push7T d t) n) (tup2 (push7T (.var hv0) (.var hv1)) (.succ (.var hv2))))
      (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix))) (Len7 (.var hv1) (.var hv2))
    have hbC : mV ∉ bC.freeVars := not_mem_freeVars_and (not_mem_freeVars_and
      (not_mem_freeVars_eq_pair (not_mem_tup2_vars (not_mem_push7T hm_nf.1 hm_nf.2.1) hm_nf.2.2)
        (not_mem_tup2_vars (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)))
      (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
        (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp))))
      (len7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    have hFrM : FreshInCtx mV (bC :: .ex hv0 (.ex hv1 (.ex hv2 bC)) :: Δ0) :=
      freshInCtx_cons hbC (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hbC))))))
        (freshInCtx_cons (len7_not_free (not_mem_push7T hm_nf.1 hm_nf.2.1) hm_nf.2.2)
          (freshInCtx_cons (not_mem_freeVars_lt hm_nf.1 (by rw [radix, term_vars_num]; simp))
            (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) hm_nf.1) (freshInCtx_nil _)))))
    refine exE mV hFrM (not_mem_freeVars_ex_self mV _) (ex_eq_var mV (.var hv2) (by simp [Term.vars]; omega)) ?_
    let Δ1 := Form.eq (.var mV) (.var hv2) :: bC :: .ex hv0 (.ex hv1 (.ex hv2 bC)) :: Δ0
    have hP : Prov Δ1 _ := pair_inj (andEL (andEL (weakHead assumeHead)))
    have hT : Prov Δ1 (.eq (.var hv1) t) :=
      eqSymm (andER (push7T_inj (weakHead (weakHead (weakHead (weakHead assumeHead)))) (andER (andER (andEL (weakHead assumeHead)))) (andEL hP)))
    exact exI_self mV _ (andI (eqTrans (andER hP) (congrSucc (eqSymm assumeHead)))
      (len7_congr (to900v hv1) (to900v hv2) (to900 ht) (to900 (termBelow_var hmV)) hT (eqSymm assumeHead) (andER (weakHead assumeHead))))
  exact impE (impE (impE (ofDerives hClosed) hpos) hlt) h

theorem len7_total {Γ : List Form} (nV : Nat) {xs : Term}
    (hnV : nV < 800) (hxs : TermBelow 800 xs) (hn_nf : nV ∉ xs.vars)
    (hNz : Prov Γ (Nz7 xs)) : Prov Γ (.ex nV (Len7 xs (.var nV))) := by
  let F (a : Term) : Form := .imp (Nz7 a) (.ex hv0 (Len7 a (.var hv0)))
  have hFB : ∀ a, AllBoundIn 800 906 (F a) := fun _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_ex (by omega) (by omega) (len7_boundIn _ _))
  have hFSub : ∀ a v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F a).subst v s = F (a.subst v s) := fun _ v hv _ => by
    simp only [F, Form.ex, Form.subst, show hv0 ≠ v by omega, ↓reduceIte, nz7_subst _ v (by omega), len7_subst _ _ v (by omega), Term.subst]
  have hEx800 := impE (strong_ind_fn0 (Γ := Γ) F hFB hFSub (by
    refine impI ?_
    let IH := Form.bAll 709 (.var 700) (F (.var 709))
    let Δ0 := [Nz7 (.var 700), IH]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega,
          not_mem_freeVars_imp (nz7_not_free (by simp [Term.vars]; omega))
            (not_mem_freeVars_ex (Or.inr (len7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))⟩)) (freshInCtx_nil _))
    have hG : ∀ u, u < 700 → u ∉ (Form.ex hv0 (Len7 (.var 700) (.var hv0))).freeVars := fun u hu =>
      not_mem_freeVars_ex (Or.inr (len7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
    refine nz7_cases 600 601 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr 600 (by omega)) (hFr 601 (by omega)) (hG 600 (by omega)) (hG 601 (by omega)) assumeHead ?_ ?_
    · refine exI_below hv0 .zero _ (len7_boundIn _ _) tb0 ?_
      simp only [len7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ hv0 by decide, ↓reduceIte]
      exact len7_congr (to900 tb0) (to900 tb0) (to900v 700) (to900 tb0) (eqSymm assumeHead) (eqRefl _) len7_nil
    · let bC := Form.and (.and (.eq (.var 700) (push7T (.var 600) (.var 601))) (.and (.lt .zero (.var 600)) (.lt (.var 600) radix))) (Nz7 (.var 601))
      let Δ1 := bC :: Δ0
      have hlt : Prov Δ1 (.lt (.var 601) (.var 700)) :=
        ltRwR (.var 601) (eqSymm (andEL (andEL assumeHead))) (tail_lt_push7T (andEL (andER (andEL assumeHead))))
      have hIH : Prov Δ1 (F (.var 601)) :=
        inst_ball_fn0 F hFB (fun _ v hv s => hFSub _ v (by omega) s) (tbv 601) (weakHead (weakHead assumeHead)) hlt
      have hExT : Prov Δ1 (.ex hv0 (Len7 (.var 601) (.var hv0))) := impE hIH (andER assumeHead)
      have hFr800 : FreshInCtx hv0 Δ1 :=
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
          (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]))
            (not_mem_freeVars_lt (by simp [Term.vars]) (by rw [radix, term_vars_num]; simp)))) (nz7_not_free (by simp [Term.vars])))
          (freshInCtx_cons (nz7_not_free (by simp [Term.vars]))
            (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars],
              not_mem_freeVars_imp (nz7_not_free (by simp [Term.vars])) (not_mem_freeVars_ex_self hv0 _)⟩)) (freshInCtx_nil _)))
      refine exE hv0 hFr800 (not_mem_freeVars_ex_self hv0 _) hExT ?_
      let Δ2 := Len7 (.var 601) (.var hv0) :: Δ1
      have hFr602 : FreshInCtx 602 Δ2 :=
        freshInCtx_cons (len7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
            (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
            (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]))
              (not_mem_freeVars_lt (by simp [Term.vars]) (by rw [radix, term_vars_num]; simp)))) (nz7_not_free (by simp [Term.vars])))
            (hFr 602 (by omega)))
      refine exE 602 hFr602 (hG 602 (by omega)) (ex_eq_var 602 (.var hv0) (by simp [Term.vars])) ?_
      let Δ3 := Form.eq (.var 602) (.var hv0) :: Δ2
      have hL602 : Prov Δ3 (Len7 (.var 601) (.var 602)) :=
        len7_congr (to900v 601) (to900v hv0) (to900v 601) (to900v 602) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
      have hLC : Prov Δ3 (Len7 (.var 700) (.succ (.var 602))) :=
        len7_congr (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900 (termBelow_succ (tbv 602)))
          (to900v 700) (to900 (termBelow_succ (tbv 602))) (eqSymm (andEL (andEL (weakHead (weakHead assumeHead))))) (eqRefl _)
          (len7_cons (tbv 600) (tbv 601) (tbv 602) (andEL (andER (andEL (weakHead (weakHead assumeHead)))))
            (andER (andER (andEL (weakHead (weakHead assumeHead))))) hL602)
      refine exI_below hv0 (.succ (.var 602)) _ (len7_boundIn _ _) (termBelow_succ (tbv 602)) ?_
      simp only [len7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ hv0 by decide, ↓reduceIte]
      exact hLC) hxs) hNz
  have hRen : Prov [] (.imp (.ex hv0 (Len7 xs (.var hv0))) (.ex nV (Len7 xs (.var nV)))) := by
    refine impI ?_
    refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (len7_not_free (termBelow_not_mem hxs (by omega)) (by simp [Term.vars]; omega)))) assumeHead ?_
    refine exE nV (freshInCtx_cons (len7_not_free hn_nf (by simp [Term.vars]; omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (len7_not_free hn_nf (by simp [Term.vars]; omega)))) (freshInCtx_nil _)))
      (not_mem_freeVars_ex_self nV _) (ex_eq_var nV (.var hv0) (by simp [Term.vars]; omega)) ?_
    exact exI_self nV _ (len7_congr (to900 hxs) (to900v hv0) (to900 hxs) (to900 (termBelow_var hnV)) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead))
  exact impE (ofDerives hRen) hEx800

theorem len7_unique {Γ : List Form} {xs n1 n2 : Term}
    (hxs : TermBelow 800 xs) (hn1 : TermBelow 800 n1) (hn2 : TermBelow 800 n2)
    (hNz : Prov Γ (Nz7 xs)) (h1 : Prov Γ (Len7 xs n1)) (h2 : Prov Γ (Len7 xs n2)) :
    Prov Γ (.eq n1 n2) := by
  let F (a x y : Term) : Form := .imp (Nz7 a) (.imp (Len7 a x) (.imp (Len7 a y) (.eq x y)))
  have hFB : ∀ a x y, AllBoundIn 800 906 (F a x y) := fun _ _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (len7_boundIn _ _) (allBoundIn_imp (len7_boundIn _ _) (allBoundIn_eq _ _ _ _)))
  have hFFV : ∀ a x y z, z ∈ (F a x y).freeVars → z ∈ a.vars ∨ z ∈ x.vars ∨ z ∈ y.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3 | h4 | h5
    · exact Or.inl (nz7_freeVars _ z h1)
    · rcases len7_freeVars _ _ z h2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    · rcases len7_freeVars _ _ z h3 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h4)
    · exact Or.inr (Or.inr h5)
  have hFSub : ∀ a x y v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F a x y).subst v s = F (a.subst v s) (x.subst v s) (y.subst v s) :=
    fun _ _ _ v hv _ => by simp only [F, Form.subst, nz7_subst _ v (by omega), len7_subst _ _ v (by omega)]
  have hAll := strong_ind_fn2 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI (impI ?_))
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (F (.var 709) (.var 710) (.var 711))))
    let Δ0 := [Len7 (.var 700) (.var 711), Len7 (.var 700) (.var 710), Nz7 (.var 700), IH]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (len7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (len7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
            (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, by
              intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
              rcases hFFV _ _ _ u hm.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega⟩)) (freshInCtx_nil _))))
    have hG : ∀ u, u < 700 → u ∉ (Form.eq (.var 710) (.var 711)).freeVars := fun u hu =>
      not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine nz7_cases 600 601 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr 600 (by omega)) (hFr 601 (by omega)) (hG 600 (by omega)) (hG 601 (by omega)) (weakHead (weakHead assumeHead)) ?_ ?_
    · have h1' : Prov (Form.eq (.var 700) .zero :: Δ0) (Len7 .zero (.var 710)) :=
        len7_congr (to900v 700) (to900v 710) (to900 tb0) (to900v 710) assumeHead (eqRefl _) (weakHead (weakHead assumeHead))
      have h2' : Prov (Form.eq (.var 700) .zero :: Δ0) (Len7 .zero (.var 711)) :=
        len7_congr (to900v 700) (to900v 711) (to900 tb0) (to900v 711) assumeHead (eqRefl _) (weakHead assumeHead)
      exact eqTrans (len7_elim_nil (tbv 710) h1') (eqSymm (len7_elim_nil (tbv 711) h2'))
    · let bC := Form.and (.and (.eq (.var 700) (push7T (.var 600) (.var 601))) (.and (.lt .zero (.var 600)) (.lt (.var 600) radix))) (Nz7 (.var 601))
      let Δ1 := bC :: Δ0
      have hFr1 : ∀ u, 602 ≤ u → u ≤ 603 → FreshInCtx u Δ1 := fun u _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
            (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp)))) (nz7_not_free (by simp [Term.vars]; omega)))
          (hFr u (by omega))
      have h1' : Prov Δ1 (Len7 (push7T (.var 600) (.var 601)) (.var 710)) :=
        len7_congr (to900v 700) (to900v 710) (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900v 710)
          (andEL (andEL assumeHead)) (eqRefl _) (weakHead (weakHead assumeHead))
      have h2' : Prov Δ1 (Len7 (push7T (.var 600) (.var 601)) (.var 711)) :=
        len7_congr (to900v 700) (to900v 711) (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900v 711)
          (andEL (andEL assumeHead)) (eqRefl _) (weakHead assumeHead)
      have hE1 : Prov Δ1 _ := len7_elim_cons 602 (by decide) (tbv 600) (tbv 601) (tbv 710)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead))) h1'
      refine exE 602 (hFr1 602 (by omega) (by omega)) (hG 602 (by omega)) hE1 ?_
      let Δ2 := Form.and (.eq (.var 710) (.succ (.var 602))) (Len7 (.var 601) (.var 602)) :: Δ1
      have hE2 : Prov Δ2 _ := len7_elim_cons 603 (by decide) (tbv 600) (tbv 601) (tbv 711)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (andEL (andER (andEL (weakHead assumeHead)))) (andER (andER (andEL (weakHead assumeHead)))) (weakHead h2')
      refine exE 603 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
        (len7_not_free (by simp [Term.vars]) (by simp [Term.vars]))) (hFr1 603 (by omega) (by omega))) (hG 603 (by omega)) hE2 ?_
      let Δ3 := Form.and (.eq (.var 711) (.succ (.var 603))) (Len7 (.var 601) (.var 603)) :: Δ2
      have hlt : Prov Δ3 (.lt (.var 601) (.var 700)) :=
        ltRwR (.var 601) (eqSymm (andEL (andEL (weakHead (weakHead assumeHead))))) (tail_lt_push7T (andEL (andER (andEL (weakHead (weakHead assumeHead))))))
      have hIH : Prov Δ3 (F (.var 601) (.var 602) (.var 603)) :=
        inst_ball_fn2 F hFB hFFV (fun _ _ _ v hv s => hFSub _ _ _ v (by omega) s) (tbv 601) (tbv 602) (tbv 603)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) hlt
      have hEq : Prov Δ3 (.eq (.var 602) (.var 603)) :=
        impE (impE (impE hIH (andER (weakHead (weakHead assumeHead)))) (andER (weakHead assumeHead))) (andER assumeHead)
      exact eqTrans (andEL (weakHead assumeHead)) (eqTrans (congrSucc hEq) (eqSymm (andEL assumeHead)))) hxs hn1 hn2
  exact impE (impE (impE hAll hNz) h1) h2

theorem len7_push7 {Γ : List Form} {xs ys xy lx ly : Term}
    (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys) (hxy : TermBelow 800 xy)
    (hlx : TermBelow 800 lx) (hly : TermBelow 800 ly)
    (hNz : Prov Γ (Nz7 xs)) (hP : Prov Γ (Push7 xs ys xy))
    (hLx : Prov Γ (Len7 xs lx)) (hLy : Prov Γ (Len7 ys ly)) :
    Prov Γ (Len7 xy (.add lx ly)) := by
  let F (x y xy' lx' : Term) : Form :=
    .imp (Nz7 x) (.imp (Push7 x y xy') (.imp (Len7 x lx') (.all hv0 (.imp (Len7 y (.var hv0)) (Len7 xy' (.add lx' (.var hv0)))))))
  have hFB : ∀ x y xy' lx', AllBoundIn 800 906 (F x y xy' lx') := fun _ _ _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (len7_boundIn _ _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (len7_boundIn _ _) (len7_boundIn _ _)))))
  have hFFV : ∀ x y xy' lx' z, z ∈ (F x y xy' lx').freeVars → z ∈ x.vars ∨ z ∈ y.vars ∨ z ∈ xy'.vars ∨ z ∈ lx'.vars :=
    fun _ _ _ _ z hz => by
      simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
      rcases hz with h1 | h2 | h3 | ⟨h4, hne⟩
      · exact Or.inl (nz7_freeVars _ z h1)
      · rcases push7_freeVars _ _ _ z h2 with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases len7_freeVars _ _ z h3 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
      · rcases h4 with h4a | h4b
        · rcases len7_freeVars _ _ z h4a with h | h
          · exact Or.inr (Or.inl h)
          · simp [Term.vars] at h; omega
        · rcases len7_freeVars _ _ z h4b with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · simp only [Term.vars, List.mem_append] at h
            rcases h with ha | hb
            · exact Or.inr (Or.inr (Or.inr ha))
            · simp at hb; omega
  have hFSub : ∀ x y xy' lx' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F x y xy' lx').subst v s = F (x.subst v s) (y.subst v s) (xy'.subst v s) (lx'.subst v s) :=
    fun _ _ _ _ v hv _ => by
      simp only [F, Form.subst, show hv0 ≠ v by omega, ↓reduceIte, nz7_subst _ v (by omega),
        push7_subst_form _ _ _ v (by omega), len7_subst _ _ v (by omega), Term.subst]
  have hAll := strong_ind_fn3 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI (impI (allI hv0 (freshInCtx_cons (len7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (nz7_not_free (by simp [Term.vars]))
          (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars], by
            intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
            rcases hFFV _ _ _ _ hv0 hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h⟩)) (freshInCtx_nil _))))) (impI ?_))))
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (.all 712 (F (.var 709) (.var 710) (.var 711) (.var 712)))))
    let Δ0 := [Len7 (.var 710) (.var hv0), Len7 (.var 700) (.var 712), Push7 (.var 700) (.var 710) (.var 711), Nz7 (.var 700), IH]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (len7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (len7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
              (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, by
                intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                rcases hFFV _ _ _ _ u hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega⟩)) (freshInCtx_nil _)))))
    have hG : ∀ u, u < 700 → u ∉ (Len7 (.var 711) (.add (.var 712) (.var hv0))).freeVars := fun u hu =>
      len7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine nz7_cases 600 601 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr 600 (by omega)) (hFr 601 (by omega)) (hG 600 (by omega)) (hG 601 (by omega)) (weakHead (weakHead (weakHead assumeHead))) ?_ ?_
    · let Δn := Form.eq (.var 700) .zero :: Δ0
      have hP0 : Prov Δn (Push7 .zero (.var 710) (.var 711)) :=
        push7_form_congr (to900v 700) (to900v 710) (to900v 711) (to900 tb0) (to900v 710) (to900v 711)
          assumeHead (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead)))
      have hL0 : Prov Δn (Len7 .zero (.var 712)) :=
        len7_congr (to900v 700) (to900v 712) (to900 tb0) (to900v 712) assumeHead (eqRefl _) (weakHead (weakHead assumeHead))
      have hEqXY : Prov Δn (.eq (.var 711) (.var 710)) := push7_elim_nil (tbv 710) (tbv 711) hP0
      have hEqLx : Prov Δn (.eq (.var 712) .zero) := len7_elim_nil (tbv 712) hL0
      have hEqAdd : Prov Δn (.eq (.var hv0) (.add (.var 712) (.var hv0))) :=
        eqTrans (eqSymm (zeroAdd (.var hv0))) (congrAdd (eqSymm hEqLx) (eqRefl _))
      exact len7_congr (to900v 710) (to900v hv0) (to900v 711) (termOutside_add (to900v 712) (to900v hv0))
        (eqSymm hEqXY) hEqAdd (weakHead assumeHead)
    · let bC := Form.and (.and (.eq (.var 700) (push7T (.var 600) (.var 601))) (.and (.lt .zero (.var 600)) (.lt (.var 600) radix))) (Nz7 (.var 601))
      let Δ1 := bC :: Δ0
      have hFr1 : ∀ u, 602 ≤ u → u ≤ 604 → FreshInCtx u Δ1 := fun u _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
            (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp)))) (nz7_not_free (by simp [Term.vars]; omega)))
          (hFr u (by omega))
      have hPc : Prov Δ1 (Push7 (push7T (.var 600) (.var 601)) (.var 710) (.var 711)) :=
        push7_form_congr (to900v 700) (to900v 710) (to900v 711) (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900v 710) (to900v 711)
          (andEL (andEL assumeHead)) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead)))
      have hLc : Prov Δ1 (Len7 (push7T (.var 600) (.var 601)) (.var 712)) :=
        len7_congr (to900v 700) (to900v 712) (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900v 712)
          (andEL (andEL assumeHead)) (eqRefl _) (weakHead (weakHead assumeHead))
      have hEP : Prov Δ1 _ := push7_elim_cons 602 (by decide) (tbv 600) (tbv 601) (tbv 710) (tbv 711)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead))) hPc
      refine exE 602 (hFr1 602 (by omega) (by omega)) (hG 602 (by omega)) hEP ?_
      let Δ2 := Form.and (.eq (.var 711) (push7T (.var 600) (.var 602))) (Push7 (.var 601) (.var 710) (.var 602)) :: Δ1
      have hEL : Prov Δ2 _ := len7_elim_cons 603 (by decide) (tbv 600) (tbv 601) (tbv 712)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (andEL (andER (andEL (weakHead assumeHead)))) (andER (andER (andEL (weakHead assumeHead)))) (weakHead hLc)
      refine exE 603 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
        (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr1 603 (by omega) (by omega)))
        (hG 603 (by omega)) hEL ?_
      let Δ3 := Form.and (.eq (.var 712) (.succ (.var 603))) (Len7 (.var 601) (.var 603)) :: Δ2
      refine exE 604 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
          (len7_not_free (by simp [Term.vars]) (by simp [Term.vars])))
        (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
          (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr1 604 (by omega) (by omega))))
        (hG 604 (by omega)) (ex_eq_var 604 (.var hv0) (by simp [Term.vars])) ?_
      let Δ4 := Form.eq (.var 604) (.var hv0) :: Δ3
      have hlt : Prov Δ4 (.lt (.var 601) (.var 700)) :=
        ltRwR (.var 601) (eqSymm (andEL (andEL (weakHead (weakHead (weakHead assumeHead))))))
          (tail_lt_push7T (andEL (andER (andEL (weakHead (weakHead (weakHead assumeHead)))))))
      have hIH : Prov Δ4 (F (.var 601) (.var 710) (.var 602) (.var 603)) :=
        inst_ball_fn3 F hFB hFFV (fun _ _ _ _ v hv s => hFSub _ _ _ _ v (by omega) s)
          (tbv 601) (tbv 710) (tbv 602) (tbv 603)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) hlt
      have hIHAll : Prov Δ4 (.all hv0 (.imp (Len7 (.var 710) (.var hv0)) (Len7 (.var 602) (.add (.var 603) (.var hv0))))) :=
        impE (impE (impE hIH (andER (weakHead (weakHead (weakHead assumeHead))))) (andER (weakHead (weakHead assumeHead)))) (andER (weakHead assumeHead))
      have hIH604 : Prov Δ4 (.imp (Len7 (.var 710) (.var 604)) (Len7 (.var 602) (.add (.var 603) (.var 604)))) := by
        have hS := allE_below (lo := 800) (hi := 906) hv0 (.var 604) _ (allBoundIn_imp (len7_boundIn _ _) (len7_boundIn _ _)) (tbv 604) hIHAll
        simp only [Form.subst, len7_subst _ _ hv0 (Or.inl (by decide)), Term.subst,
          show (710 : Nat) ≠ hv0 by decide, show (602 : Nat) ≠ hv0 by decide, show (603 : Nat) ≠ hv0 by decide, ↓reduceIte] at hS
        exact hS
      have hLy604 : Prov Δ4 (Len7 (.var 710) (.var 604)) :=
        len7_congr (to900v 710) (to900v hv0) (to900v 710) (to900v 604) (eqRefl _) (eqSymm assumeHead)
          (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hL602 : Prov Δ4 (Len7 (.var 602) (.add (.var 603) (.var 604))) := impE hIH604 hLy604
      have hLS : Prov Δ4 (Len7 (push7T (.var 600) (.var 602)) (.succ (.add (.var 603) (.var 604)))) :=
        len7_cons (tbv 600) (tbv 602) (termBelow_add (tbv 603) (tbv 604))
          (andEL (andER (andEL (weakHead (weakHead (weakHead assumeHead))))))
          (andER (andER (andEL (weakHead (weakHead (weakHead assumeHead)))))) hL602
      have hEqAdd : Prov Δ4 (.eq (.succ (.add (.var 603) (.var 604))) (.add (.var 712) (.var hv0))) :=
        eqTrans (eqSymm (succAdd (.var 603) (.var 604))) (congrAdd (eqSymm (andEL (weakHead assumeHead))) assumeHead)
      exact len7_congr (to900 (termBelow_push7T (tbv 600) (tbv 602))) (to900 (termBelow_succ (termBelow_add (tbv 603) (tbv 604))))
        (to900v 711) (termOutside_add (to900v 712) (to900v hv0))
        (eqSymm (andEL (weakHead (weakHead assumeHead)))) hEqAdd hLS) hxs hys hxy hlx
  have hStep : Prov Γ (.all hv0 (.imp (Len7 ys (.var hv0)) (Len7 xy (.add lx (.var hv0))))) :=
    impE (impE (impE hAll hNz) hP) hLx
  have hInst := allE_below (lo := 800) (hi := 906) hv0 ly _ (allBoundIn_imp (len7_boundIn _ _) (len7_boundIn _ _)) hly hStep
  simp only [Form.subst, len7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free ys hv0 ly (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free xy hv0 ly (termBelow_not_mem hxy (by omega)),
    term_subst_of_not_free lx hv0 ly (termBelow_not_mem hlx (by omega))] at hInst
  exact impE hInst hLy

theorem len7_pushRun {Γ : List Form} {d k base out lb : Term}
    (hd : TermBelow 800 d) (hk : TermBelow 800 k) (hb : TermBelow 800 base) (ho : TermBelow 800 out) (hlb : TermBelow 800 lb)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (hPR : Prov Γ (PushRun d k base out)) (hLb : Prov Γ (Len7 base lb)) :
    Prov Γ (Len7 out (.add k lb)) := by
  let F (k' d' b' o' : Term) : Form :=
    .imp (.lt .zero d') (.imp (.lt d' radix) (.imp (PushRun d' k' b' o') (.all hv0 (.imp (Len7 b' (.var hv0)) (Len7 o' (.add k' (.var hv0)))))))
  have hFB : ∀ k' d' b' o', AllBoundIn 800 906 (F k' d' b' o') := fun _ _ _ _ =>
    allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (len7_boundIn _ _) (len7_boundIn _ _)))))
  have hFFV : ∀ k' d' b' o' z, z ∈ (F k' d' b' o').freeVars → z ∈ k'.vars ∨ z ∈ d'.vars ∨ z ∈ b'.vars ∨ z ∈ o'.vars :=
    fun _ _ _ _ z hz => by
      simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
      rcases hz with h1 | h2 | h3 | ⟨h4, hne⟩
      · rcases h1 with h1a | h1b
        · simp [Term.vars] at h1a
        · exact Or.inr (Or.inl h1b)
      · rcases h2 with h2a | h2b
        · exact Or.inr (Or.inl h2a)
        · rw [radix, term_vars_num] at h2b; exact nomatch h2b
      · rcases pushRun_freeVars _ _ _ _ z h3 with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rcases h4 with h4a | h4b
        · rcases len7_freeVars _ _ z h4a with h | h; exact Or.inr (Or.inr (Or.inl h)); simp [Term.vars] at h; omega
        · rcases len7_freeVars _ _ z h4b with h | h
          · exact Or.inr (Or.inr (Or.inr h))
          · simp only [Term.vars, List.mem_append] at h
            rcases h with ha | hb; exact Or.inl ha; simp at hb; omega
  have hFSub : ∀ k' d' b' o' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F k' d' b' o').subst v s = F (k'.subst v s) (d'.subst v s) (b'.subst v s) (o'.subst v s) :=
    fun _ _ _ _ v hv _ => by
      simp only [F, Form.subst, show hv0 ≠ v by omega, ↓reduceIte, radix, term_subst_num,
        pushRun_subst _ _ _ _ v (by omega), len7_subst _ _ v (by omega), Term.subst]
  have hAll := nat_ind_fn3 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI (impI (allI hv0 (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by rw [radix, term_vars_num]; simp))
        (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _)))) (impI ?_))))
    have hEqO : Prov [Len7 (.var 711) (.var hv0), PushRun (.var 710) .zero (.var 711) (.var 712), .lt (.var 710) radix, .lt .zero (.var 710)]
        (.eq (.var 712) (.var 711)) := pushRun_elim_zero (tbv 710) (tbv 711) (tbv 712) (weakHead assumeHead)
    exact len7_congr (to900v 711) (to900v hv0) (to900v 712) (termOutside_add (to900 tb0) (to900v hv0))
      (eqSymm hEqO) (eqSymm (zeroAdd (.var hv0))) assumeHead) (by
    refine impI (impI (impI (allI hv0 (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by rw [radix, term_vars_num]; simp))
        (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                               rcases hFFV _ _ _ _ hv0 hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h) (freshInCtx_nil _))))) (impI ?_))))
    let IH := Form.all 710 (.all 711 (.all 712 (F (.var 700) (.var 710) (.var 711) (.var 712))))
    let Δ0 := [Len7 (.var 711) (.var hv0), PushRun (.var 710) (.succ (.var 700)) (.var 711) (.var 712), .lt (.var 710) radix, .lt .zero (.var 710), IH]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (len7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp))
            (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
              (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                   rcases hFFV _ _ _ _ u hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)))))
    have hG : ∀ u, u < 700 → u ∉ (Len7 (.var 712) (.add (.succ (.var 700)) (.var hv0))).freeVars := fun u hu =>
      len7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    have hEP : Prov Δ0 _ := pushRun_elim_succ 600 (by decide) (tbv 710) (tbv 700) (tbv 711) (tbv 712)
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
    refine exE 600 (hFr 600 (by omega)) (hG 600 (by omega)) hEP ?_
    let Δ1 := Form.and (.eq (.var 712) (push7T (.var 710) (.var 600))) (PushRun (.var 710) (.var 700) (.var 711) (.var 600)) :: Δ0
    refine exE 601 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
      (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr 601 (by omega)))
      (hG 601 (by omega)) (ex_eq_var 601 (.var hv0) (by simp [Term.vars])) ?_
    let Δ2 := Form.eq (.var 601) (.var hv0) :: Δ1
    have hIH : Prov Δ2 (F (.var 700) (.var 710) (.var 711) (.var 600)) :=
      inst_all_fn3 (fun d' b' o' => F (.var 700) d' b' o')
        (fun _ _ _ => hFB _ _ _ _) (fun z hz => by rcases hFFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ _ v hv s => by rw [hFSub _ _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
        (tbv 710) (tbv 711) (tbv 600) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    have hIHAll : Prov Δ2 (.all hv0 (.imp (Len7 (.var 711) (.var hv0)) (Len7 (.var 600) (.add (.var 700) (.var hv0))))) :=
      impE (impE (impE hIH (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andER (weakHead assumeHead))
    have hIH601 : Prov Δ2 (.imp (Len7 (.var 711) (.var 601)) (Len7 (.var 600) (.add (.var 700) (.var 601)))) := by
      have hS := allE_below (lo := 800) (hi := 906) hv0 (.var 601) _ (allBoundIn_imp (len7_boundIn _ _) (len7_boundIn _ _)) (tbv 601) hIHAll
      simp only [Form.subst, len7_subst _ _ hv0 (Or.inl (by decide)), Term.subst,
        show (711 : Nat) ≠ hv0 by decide, show (600 : Nat) ≠ hv0 by decide, show (700 : Nat) ≠ hv0 by decide, ↓reduceIte] at hS
      exact hS
    have hLb601 : Prov Δ2 (Len7 (.var 711) (.var 601)) :=
      len7_congr (to900v 711) (to900v hv0) (to900v 711) (to900v 601) (eqRefl _) (eqSymm assumeHead) (weakHead (weakHead assumeHead))
    have hL600 : Prov Δ2 (Len7 (.var 600) (.add (.var 700) (.var 601))) := impE hIH601 hLb601
    have hLS : Prov Δ2 (Len7 (push7T (.var 710) (.var 600)) (.succ (.add (.var 700) (.var 601)))) :=
      len7_cons (tbv 710) (tbv 600) (termBelow_add (tbv 700) (tbv 601))
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        (weakHead (weakHead (weakHead (weakHead assumeHead)))) hL600
    exact len7_congr (to900 (termBelow_push7T (tbv 710) (tbv 600))) (to900 (termBelow_succ (termBelow_add (tbv 700) (tbv 601))))
      (to900v 712) (termOutside_add (to900 (termBelow_succ (tbv 700))) (to900v hv0))
      (eqSymm (andEL (weakHead assumeHead))) (eqTrans (eqSymm (succAdd (.var 700) (.var 601))) (congrAdd (eqRefl _) assumeHead)) hLS) hk hd hb ho
  have hStep : Prov Γ (.all hv0 (.imp (Len7 base (.var hv0)) (Len7 out (.add k (.var hv0))))) :=
    impE (impE (impE hAll hpos) hlt) hPR
  have hInst := allE_below (lo := 800) (hi := 906) hv0 lb _ (allBoundIn_imp (len7_boundIn _ _) (len7_boundIn _ _)) hlb hStep
  simp only [Form.subst, len7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free base hv0 lb (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free out hv0 lb (termBelow_not_mem ho (by omega)),
    term_subst_of_not_free k hv0 lb (termBelow_not_mem hk (by omega))] at hInst
  exact impE hInst hLb

theorem len7_pos_of_ne_zero {Γ : List Form} {xs lx : Term}
    (hxs : TermBelow 800 xs) (hlx : TermBelow 800 lx)
    (hNz : Prov Γ (Nz7 xs)) (hne : Prov Γ (.neg (.eq xs .zero))) (hL : Prov Γ (Len7 xs lx)) :
    Prov Γ (.lt .zero lx) := by
  have hClosed : Prov Γ (.imp (Nz7 xs) (.imp (.neg (.eq xs .zero)) (.imp (Len7 xs lx) (.lt .zero lx)))) := by
    refine inst_closed_fn2 (Γ := Γ) (fun x l => .imp (Nz7 x) (.imp (.neg (.eq x .zero)) (.imp (Len7 x l) (.lt .zero l))))
      (fun _ _ => allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
        (allBoundIn_imp (len7_boundIn _ _) (allBoundIn_lt _ _ _ _))))
      (fun _ _ v hv s => by simp only [Form.subst, nz7_subst _ v (by omega), len7_subst _ _ v (by omega), Term.subst])
      hxs hlx ?_
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (impI (impI (impI ?_))))
    let Δ := [Len7 (.var 700) (.var 710), .neg (.eq (.var 700) .zero), Nz7 (.var 700)]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ := fun u hu =>
      freshInCtx_cons (len7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])))
          (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))
    have hG : ∀ u, u < 700 → u ∉ (Form.lt .zero (.var 710)).freeVars := fun u hu =>
      not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega)
    refine nz7_cases 600 601 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr 600 (by omega)) (hFr 601 (by omega)) (hG 600 (by omega)) (hG 601 (by omega)) (weakHead (weakHead assumeHead)) ?_ ?_
    · exact botE (negE (weakHead (weakHead assumeHead)) assumeHead)
    · let bC := Form.and (.and (.eq (.var 700) (push7T (.var 600) (.var 601))) (.and (.lt .zero (.var 600)) (.lt (.var 600) radix))) (Nz7 (.var 601))
      let Δ1 := bC :: Δ
      have hLc : Prov Δ1 (Len7 (push7T (.var 600) (.var 601)) (.var 710)) :=
        len7_congr (to900v 700) (to900v 710) (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900v 710)
          (andEL (andEL assumeHead)) (eqRefl _) (weakHead assumeHead)
      have hEL : Prov Δ1 _ := len7_elim_cons 602 (by decide) (tbv 600) (tbv 601) (tbv 710)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead))) hLc
      refine exE 602 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
        (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]))
          (not_mem_freeVars_lt (by simp [Term.vars]) (by rw [radix, term_vars_num]; simp)))) (nz7_not_free (by simp [Term.vars])))
        (hFr 602 (by omega))) (hG 602 (by omega)) hEL ?_
      exact ltRwR .zero (eqSymm (andEL assumeHead)) (zeroLtSucc (.var 602))
  exact impE (impE (impE hClosed hNz) hne) hL

theorem len7_blocks7 {Γ : List Form} {w s sz b : Term}
    (hw : TermBelow 800 w) (hs : TermBelow 800 s) (hsz : TermBelow 800 sz) (hb : TermBelow 800 b)
    (hW : Prov Γ (IsWord w)) (hSS : Prov Γ (SumSize w s sz)) (hB : Prov Γ (Blocks7 w b)) :
    Prov Γ (Len7 b sz) := by
  let F (a s' sz' b' : Term) : Form := .imp (SumSize a s' sz') (.imp (Blocks7 a b') (Len7 b' sz'))
  have hFB : ∀ a s' sz' b', AllBoundIn 800 906 (F a s' sz' b') := fun _ _ _ _ =>
    allBoundIn_imp (sumSize_boundIn _ _ _) (allBoundIn_imp (blocks7_boundIn _ _) (len7_boundIn _ _))
  have hFFV : ∀ a s' sz' b' z, z ∈ (F a s' sz' b').freeVars → z ∈ a.vars ∨ z ∈ s'.vars ∨ z ∈ sz'.vars ∨ z ∈ b'.vars :=
    fun _ _ _ _ z hz => by
      simp only [F, Form.freeVars, List.mem_append] at hz
      rcases hz with h1 | h2 | h3
      · rcases sumSize_freeVars _ _ _ z h1 with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases blocks7_freeVars _ _ z h2 with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr h))
      · rcases len7_freeVars _ _ z h3 with h | h; exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h))
  have hFSub : ∀ a s' sz' b' v, (v < 800 ∨ 906 ≤ v) → ∀ t,
      (F a s' sz' b').subst v t = F (a.subst v t) (s'.subst v t) (sz'.subst v t) (b'.subst v t) :=
    fun _ _ _ _ v hv _ => by
      simp only [F, Form.subst, sumSize_subst _ _ _ v (by omega), blocks7_subst _ _ v (by omega), len7_subst _ _ v (by omega)]
  have hAll := word_ind_fn3 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI ?_)
    let Δ := [Blocks7 .zero (.var 712), SumSize .zero (.var 710) (.var 711)]
    have hSz0 : Prov Δ (.eq (.var 711) .zero) := andER (sumSize_elim_nil (tbv 710) (tbv 711) (weakHead assumeHead))
    have hB0 : Prov Δ (.eq (.var 712) .zero) := blocks7_elim_nil (tbv 712) assumeHead
    exact len7_congr (to900 tb0) (to900 tb0) (to900v 712) (to900v 711) (eqSymm hB0) (eqSymm hSz0) len7_nil) (by
    refine impI (impI ?_)
    let IH := Form.all 710 (.all 711 (.all 712 (F (.var 703) (.var 710) (.var 711) (.var 712))))
    let Δ := [Blocks7 (consT (.var 702) (.var 703)) (.var 712), SumSize (consT (.var 702) (.var 703)) (.var 710) (.var 711), IH, IsWord (.var 703)]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ := fun u hu =>
      freshInCtx_cons (blocks7_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
        (freshInCtx_cons (sumSize_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                               rcases hFFV _ _ _ _ u hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega)
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
    have hG : ∀ u, u < 700 → u ∉ (Len7 (.var 712) (.var 711)).freeVars := fun u hu =>
      len7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    have hEss : Prov Δ _ := sumSize_elim_cons 600 601 (by decide) (by decide) (by decide) (tbv 702) (tbv 703) (tbv 710) (tbv 711)
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead)
    refine exE2 600 601 (hFr 600 (by omega)) (hFr 601 (by omega)) (hG 600 (by omega)) (hG 601 (by omega)) hEss ?_
    let bSS := Form.and (.and (.eq (.var 710) (.add (.var 702) (.var 600)))
      (.eq (.var 711) (.add (.succ (.var 702)) (.var 601)))) (SumSize (.var 703) (.var 600) (.var 601))
    let Δ1 := bSS :: Δ
    have hEb : Prov Δ1 _ := blocks7_elim_cons 602 (by decide) (tbv 702) (tbv 703) (tbv 712)
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
    refine exE 602 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
      (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])))
      (sumSize_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr 602 (by omega)))
      (hG 602 (by omega)) hEb ?_
    let Δ2 := Form.and (Blocks7 (.var 703) (.var 602)) (PushRun (.num dX) (.var 702) (push7 dP (.var 602)) (.var 712)) :: Δ1
    have hIH : Prov Δ2 (F (.var 703) (.var 600) (.var 601) (.var 602)) :=
      inst_all_fn3 (fun s' sz' b' => F (.var 703) s' sz' b')
        (fun _ _ _ => hFB _ _ _ _) (fun z hz => by rcases hFFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ _ v hv t => by rw [hFSub _ _ _ _ v (by omega)]; simp [Term.subst, show (703 : Nat) ≠ v by omega])
        (tbv 600) (tbv 601) (tbv 602) (weakHead (weakHead (weakHead (weakHead assumeHead))))
    have hL602 : Prov Δ2 (Len7 (.var 602) (.var 601)) :=
      impE (impE hIH (andER (weakHead assumeHead))) (andEL assumeHead)
    have hLP : Prov Δ2 (Len7 (push7 dP (.var 602)) (.succ (.var 601))) :=
      len7_cons_num (d := dP) (by decide) (by decide) (tbv 602) (tbv 601) hL602
    have hL712 : Prov Δ2 (Len7 (.var 712) (.add (.var 702) (.succ (.var 601)))) :=
      len7_pushRun (termBelow_num 800 dX) (tbv 702) (termBelow_push7 dP (tbv 602)) (tbv 712) (termBelow_succ (tbv 601))
        (zero_lt_num (by decide)) (num_lt_radix (by decide)) (andER assumeHead) hLP
    exact len7_congr (to900v 712) (to900 (termBelow_add (tbv 702) (termBelow_succ (tbv 601)))) (to900v 712) (to900v 711)
      (eqRefl _) (eqTrans (add_succ_eq_succ_add (.var 702) (.var 601)) (eqSymm (andER (andEL (weakHead assumeHead))))) hL712) hw hs hsz hb hW
  exact impE (impE hAll hSS) hB

/-! ## 3. `Tile7 (q n out)`: `n`-Fold Repetition `tile q n` -/

/-- Pure Horn definition of `Tile7Acc q cur n out` (= `Push7 cur (Tile7 q n) out`):
    - `Tile7Acc q 0 0 0`
    - `Tile7Acc q 0 (succ m) out ← Tile7Acc q q m out`
    - `Tile7Acc q (push7T d t) n (push7T d r) ← 0 < d < 7 ∧ Tile7Acc q t n r` -/
def tile7AccBody : HornBody :=
  .or (.ex hv0 (.pure (.eq (.var hornV) (tup4 (.var hv0) .zero .zero .zero))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2
          (.and (.pure (.eq (.var hornV) (tup4 (.var hv0) .zero (.succ (.var hv1)) (.var hv2))))
                (.req (tup4 (.var hv0) (.var hv0) (.var hv1) (.var hv2)))))))
       (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
          (.and (.pure (.and (.eq (.var hornV) (tup4 (.var hv0) (push7T (.var hv1) (.var hv2)) (.var hv3) (push7T (.var hv1) (.var hv4))))
                             (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix))))
                (.req (tup4 (.var hv0) (.var hv2) (.var hv3) (.var hv4))))))))))

theorem tile7AccBody_valid : tile7AccBody.Valid [] :=
  ⟨⟨by decide, by decide, by decide, valid_pure_qf rfl (by decide)⟩,
   ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide,
    valid_pure_qf rfl (by decide), valid_req (by decide)⟩,
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide,
   valid_pure_qf rfl (by decide), valid_req (by decide)⟩

def Tile7Acc (q cur n out : Term) : Form := hornDerivable tile7AccBody (tup4 q cur n out)
def Tile7 (q n out : Term) : Form := Tile7Acc q .zero n out

theorem tile7Acc_boundIn (q cur n out : Term) : AllBoundIn 800 906 (Tile7Acc q cur n out) :=
  hornDerivable_boundIn tile7AccBody_valid _
theorem tile7_boundIn (q n out : Term) : AllBoundIn 800 906 (Tile7 q n out) :=
  tile7Acc_boundIn q .zero n out

theorem tile7Acc_freeVars (q cur n out : Term) (u : Nat) (h : u ∈ (Tile7Acc q cur n out).freeVars) :
    u ∈ q.vars ∨ u ∈ cur.vars ∨ u ∈ n.vars ∨ u ∈ out.vars :=
  mem_tup4_vars (hornDerivable_freeVars tile7AccBody_valid (tup4 q cur n out) u h)
theorem tile7Acc_not_free {q cur n out : Term} {u : Nat}
    (h1 : u ∉ q.vars) (h2 : u ∉ cur.vars) (h3 : u ∉ n.vars) (h4 : u ∉ out.vars) :
    u ∉ (Tile7Acc q cur n out).freeVars := fun hm => by
  rcases tile7Acc_freeVars q cur n out u hm with h | h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h

theorem tile7_freeVars (q n out : Term) (u : Nat) (h : u ∈ (Tile7 q n out).freeVars) :
    u ∈ q.vars ∨ u ∈ n.vars ∨ u ∈ out.vars := by
  rcases tile7Acc_freeVars q .zero n out u h with h1 | h2 | h3 | h4
  · exact Or.inl h1
  · simp [Term.vars] at h2
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr h4)
theorem tile7_not_free {q n out : Term} {u : Nat} (h1 : u ∉ q.vars) (h2 : u ∉ n.vars) (h3 : u ∉ out.vars) :
    u ∉ (Tile7 q n out).freeVars :=
  tile7Acc_not_free h1 (by simp [Term.vars]) h2 h3

theorem tile7Acc_subst (q cur n out : Term) (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (Tile7Acc q cur n out).subst v s = Tile7Acc (q.subst v s) (cur.subst v s) (n.subst v s) (out.subst v s) := by
  unfold Tile7Acc; rw [hornDerivable_subst tile7AccBody_valid (tup4 q cur n out) hv s, tup4_subst]
theorem tile7_subst (q n out : Term) (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (Tile7 q n out).subst v s = Tile7 (q.subst v s) (n.subst v s) (out.subst v s) := by
  unfold Tile7; rw [tile7Acc_subst q .zero n out v hv s]; rfl

private theorem tile7Acc_eval_subst (t : Term) :
    (tile7AccBody.eval (hornDerivable tile7AccBody)).subst hornV t =
    .or (.ex hv0 (.eq t (tup4 (.var hv0) .zero .zero .zero)))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq t (tup4 (.var hv0) .zero (.succ (.var hv1)) (.var hv2)))
            (Tile7Acc (.var hv0) (.var hv0) (.var hv1) (.var hv2))))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
            (.and (.and (.eq t (tup4 (.var hv0) (push7T (.var hv1) (.var hv2)) (.var hv3) (push7T (.var hv1) (.var hv4))))
                        (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix)))
                  (Tile7Acc (.var hv0) (.var hv2) (.var hv3) (.var hv4))))))))) := by
  change (Form.or (.ex hv0 (.eq (.var hornV) (tup4 (.var hv0) .zero .zero .zero)))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var hornV) (tup4 (.var hv0) .zero (.succ (.var hv1)) (.var hv2)))
            (hornDerivable tile7AccBody (tup4 (.var hv0) (.var hv0) (.var hv1) (.var hv2)))))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
            (.and (.and (.eq (.var hornV) (tup4 (.var hv0) (push7T (.var hv1) (.var hv2)) (.var hv3) (push7T (.var hv1) (.var hv4))))
                        (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix)))
                  (hornDerivable tile7AccBody (tup4 (.var hv0) (.var hv2) (.var hv3) (.var hv4))))))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst, tup4_subst, push7T_subst, radix, term_subst_num, Term.subst,
    show hv0 ≠ hornV by decide, show hv1 ≠ hornV by decide, show hv2 ≠ hornV by decide,
    show hv3 ≠ hornV by decide, show hv4 ≠ hornV by decide, ↓reduceIte,
    hornDerivable_subst tile7AccBody_valid (tup4 (.var hv0) (.var hv0) (.var hv1) (.var hv2)) (x := hornV) (Or.inl (by decide)),
    hornDerivable_subst tile7AccBody_valid (tup4 (.var hv0) (.var hv2) (.var hv3) (.var hv4)) (x := hornV) (Or.inl (by decide))]
  rfl

theorem tile7Acc_congr {Γ : List Form} {q1 c1 n1 o1 q2 c2 n2 o2 : Term}
    (hq1 : TermOutside 900 906 q1) (hc1 : TermOutside 900 906 c1) (hn1 : TermOutside 900 906 n1) (ho1 : TermOutside 900 906 o1)
    (hq2 : TermOutside 900 906 q2) (hc2 : TermOutside 900 906 c2) (hn2 : TermOutside 900 906 n2) (ho2 : TermOutside 900 906 o2)
    (eq_ : Prov Γ (.eq q1 q2)) (ec : Prov Γ (.eq c1 c2)) (en : Prov Γ (.eq n1 n2)) (eo : Prov Γ (.eq o1 o2))
    (h : Prov Γ (Tile7Acc q1 c1 n1 o1)) : Prov Γ (Tile7Acc q2 c2 n2 o2) :=
  hornDerivable_congr_any tile7AccBody_valid (termOutside_tup4 hq1 hc1 hn1 ho1) (termOutside_tup4 hq2 hc2 hn2 ho2)
    (tup4_congr eq_ ec en eo) h

theorem tile7_congr {Γ : List Form} {q1 n1 o1 q2 n2 o2 : Term}
    (hq1 : TermOutside 900 906 q1) (hn1 : TermOutside 900 906 n1) (ho1 : TermOutside 900 906 o1)
    (hq2 : TermOutside 900 906 q2) (hn2 : TermOutside 900 906 n2) (ho2 : TermOutside 900 906 o2)
    (eq_ : Prov Γ (.eq q1 q2)) (en : Prov Γ (.eq n1 n2)) (eo : Prov Γ (.eq o1 o2))
    (h : Prov Γ (Tile7 q1 n1 o1)) : Prov Γ (Tile7 q2 n2 o2) :=
  tile7Acc_congr hq1 (to900 tb0) hn1 ho1 hq2 (to900 tb0) hn2 ho2 eq_ (eqRefl _) en eo h

theorem tile7_zero {Γ : List Form} {q : Term} (hq : TermBelow 800 q) : Prov Γ (Tile7 q .zero .zero) := by
  apply horn_intro tile7AccBody_valid (termBelow_tup4 hq tb0 tb0 tb0)
  rw [tile7Acc_eval_subst]; apply orIL
  refine exI_below hv0 q _ (allBoundIn_eq _ _ _ _) hq ?_
  simp only [Form.subst, tup4_subst, Term.subst, ↓reduceIte, term_subst_of_not_free q hv0 q (termBelow_not_mem hq (by omega))]
  exact eqRefl _

theorem tile7Acc_zero_succ {Γ : List Form} {q m out : Term}
    (hq : TermBelow 800 q) (hm : TermBelow 800 m) (ho : TermBelow 800 out)
    (h : Prov Γ (Tile7Acc q q m out)) : Prov Γ (Tile7 q (.succ m) out) := by
  apply horn_intro tile7AccBody_valid (termBelow_tup4 hq tb0 (termBelow_succ hm) ho)
  rw [tile7Acc_eval_subst]; apply orIR; apply orIL
  refine exI_below hv0 q _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (tile7Acc_boundIn _ _ _ _)))) hq ?_
  simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
    tup4_subst, tile7Acc_subst _ _ _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free q hv0 q (termBelow_not_mem hq (by omega)),
    term_subst_of_not_free m hv0 q (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free out hv0 q (termBelow_not_mem ho (by omega))]
  refine exI_below hv1 m _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (tile7Acc_boundIn _ _ _ _))) hm ?_
  simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte,
    tup4_subst, tile7Acc_subst _ _ _ _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free q hv1 m (termBelow_not_mem hq (by omega)),
    term_subst_of_not_free m hv1 m (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free out hv1 m (termBelow_not_mem ho (by omega))]
  refine exI_below hv2 out _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (tile7Acc_boundIn _ _ _ _)) ho ?_
  simp only [Form.subst, tup4_subst, tile7Acc_subst _ _ _ _ hv2 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free q hv2 out (termBelow_not_mem hq (by omega)),
    term_subst_of_not_free m hv2 out (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free out hv2 out (termBelow_not_mem ho (by omega))]
  exact andI (eqRefl _) h

theorem tile7Acc_cons {Γ : List Form} {q d t n r : Term}
    (hq : TermBelow 800 q) (hd : TermBelow 800 d) (ht : TermBelow 800 t) (hn : TermBelow 800 n) (hr : TermBelow 800 r)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (h : Prov Γ (Tile7Acc q t n r)) : Prov Γ (Tile7Acc q (push7T d t) n (push7T d r)) := by
  apply horn_intro tile7AccBody_valid (termBelow_tup4 hq (termBelow_push7T hd ht) hn (termBelow_push7T hd hr))
  rw [tile7Acc_eval_subst]; apply orIR; apply orIR
  refine exI_below hv0 q _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _)
      (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _))) (tile7Acc_boundIn _ _ _ _)))))) hq ?_
  simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide,
    show hv3 ≠ hv0 by decide, show hv4 ≠ hv0 by decide, ↓reduceIte, tup4_subst, push7T_subst, radix, term_subst_num,
    tile7Acc_subst _ _ _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free q hv0 q (termBelow_not_mem hq (by omega)),
    term_subst_of_not_free d hv0 q (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv0 q (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free n hv0 q (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free r hv0 q (termBelow_not_mem hr (by omega))]
  refine exI_below hv1 d _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _)
      (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _))) (tile7Acc_boundIn _ _ _ _))))) hd ?_
  simp only [Form.subst, show hv2 ≠ hv1 by decide, show hv3 ≠ hv1 by decide, show hv4 ≠ hv1 by decide, ↓reduceIte,
    tup4_subst, push7T_subst, tile7Acc_subst _ _ _ _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free q hv1 d (termBelow_not_mem hq (by omega)),
    term_subst_of_not_free d hv1 d (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv1 d (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free n hv1 d (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free r hv1 d (termBelow_not_mem hr (by omega))]
  refine exI_below hv2 t _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))
      (tile7Acc_boundIn _ _ _ _)))) ht ?_
  simp only [Form.subst, show hv3 ≠ hv2 by decide, show hv4 ≠ hv2 by decide, ↓reduceIte,
    tup4_subst, push7T_subst, tile7Acc_subst _ _ _ _ hv2 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free q hv2 t (termBelow_not_mem hq (by omega)),
    term_subst_of_not_free d hv2 t (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv2 t (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free n hv2 t (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free r hv2 t (termBelow_not_mem hr (by omega))]
  refine exI_below hv3 n _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))
      (tile7Acc_boundIn _ _ _ _))) hn ?_
  simp only [Form.subst, show hv4 ≠ hv3 by decide, ↓reduceIte,
    tup4_subst, push7T_subst, tile7Acc_subst _ _ _ _ hv3 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free q hv3 n (termBelow_not_mem hq (by omega)),
    term_subst_of_not_free d hv3 n (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv3 n (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free n hv3 n (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free r hv3 n (termBelow_not_mem hr (by omega))]
  refine exI_below hv4 r _
    (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))
      (tile7Acc_boundIn _ _ _ _)) hr ?_
  simp only [Form.subst, tup4_subst, push7T_subst, tile7Acc_subst _ _ _ _ hv4 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free q hv4 r (termBelow_not_mem hq (by omega)),
    term_subst_of_not_free d hv4 r (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv4 r (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free n hv4 r (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free r hv4 r (termBelow_not_mem hr (by omega))]
  exact andI (andI (eqRefl _) (andI hpos hlt)) h

theorem tile7_elim_zero {Γ : List Form} {q out : Term}
    (hq : TermBelow 800 q) (ho : TermBelow 800 out)
    (h : Prov Γ (Tile7 q .zero out)) : Prov Γ (.eq out .zero) := by
  have hClosed : Prov [] (.imp (Tile7 q .zero out) (.eq out .zero)) := by
    refine impI ?_
    have he : Prov [Tile7 q .zero out] _ := horn_elim tile7AccBody_valid (termBelow_tup4 hq tb0 tb0 ho) assumeHead
    rw [tile7Acc_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 804 → FreshInCtx u [Tile7 q .zero out] := fun u _ _ =>
      freshInCtx_cons (tile7_not_free (termBelow_not_mem hq (by omega)) (by simp [Term.vars]) (termBelow_not_mem ho (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 804 → u ∉ (Form.eq out .zero).freeVars := fun u _ _ =>
      not_mem_freeVars_eq_pair (termBelow_not_mem ho (by omega)) (by simp [Term.vars])
    have hNF3 : ∀ u, 800 ≤ u → u ≤ 804 →
        u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (tup4 q .zero .zero out) (tup4 (.var hv0) .zero (.succ (.var hv1)) (.var hv2)))
          (Tile7Acc (.var hv0) (.var hv0) (.var hv1) (.var hv2)))))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · by_cases h2 : u = hv2
          · subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
          · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
              (not_mem_freeVars_eq_pair (not_mem_tup4_vars (termBelow_not_mem hq (by omega)) (by simp [Term.vars]) (by simp [Term.vars]) (termBelow_not_mem ho (by omega)))
                (not_mem_tup4_vars (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
              (tile7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))
    have hNF5 : ∀ u, 800 ≤ u → u ≤ 804 →
        u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
          (.and (.and (.eq (tup4 q .zero .zero out) (tup4 (.var hv0) (push7T (.var hv1) (.var hv2)) (.var hv3) (push7T (.var hv1) (.var hv4))))
                      (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix)))
                (Tile7Acc (.var hv0) (.var hv2) (.var hv3) (.var hv4)))))))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · by_cases h2 : u = hv2
          · subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
          · by_cases h3 : u = hv3
            · subst h3; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))
            · have h4 : u = hv4 := by omega
              subst h4; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _))))))))
    refine orE he ?_ (orE assumeHead ?_ ?_)
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega))) (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact andER (andER (andER (tup4_inj assumeHead)))
    · refine exE3 hv0 hv1 hv2
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv0 (by omega) (by omega)) (hNF5 hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv1 (by omega) (by omega)) (hNF5 hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _)))))
          (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv2 (by omega) (by omega)) (hNF5 hv2 (by omega) (by omega))) (hFr hv2 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (succNeZero (.var hv1)) (eqSymm (andEL (andER (andER (tup4_inj (andEL assumeHead)))))))
    · refine exE5 hv0 hv1 hv2 hv3 hv4
        (freshInCtx_cons (hNF5 hv0 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv0 (by omega) (by omega)) (hNF5 hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (hNF5 hv1 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv1 (by omega) (by omega)) (hNF5 hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (freshInCtx_cons (hNF5 hv2 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv2 (by omega) (by omega)) (hNF5 hv2 (by omega) (by omega))) (hFr hv2 (by omega) (by omega))))
        (freshInCtx_cons (hNF5 hv3 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv3 (by omega) (by omega)) (hNF5 hv3 (by omega) (by omega))) (hFr hv3 (by omega) (by omega))))
        (freshInCtx_cons (hNF5 hv4 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv4 (by omega) (by omega)) (hNF5 hv4 (by omega) (by omega))) (hFr hv4 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) (hG hv3 (by omega) (by omega)) (hG hv4 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7T_ne_zero (andEL (andER (andEL assumeHead)))) (eqSymm (andEL (andER (tup4_inj (andEL (andEL assumeHead)))))))
  exact impE (ofDerives hClosed) h

theorem tile7_elim_succ_acc {Γ : List Form} {q m out : Term}
    (hq : TermBelow 800 q) (hm : TermBelow 800 m) (ho : TermBelow 800 out)
    (h : Prov Γ (Tile7 q (.succ m) out)) : Prov Γ (Tile7Acc q q m out) := by
  have hClosed : Prov [] (.imp (Tile7 q (.succ m) out) (Tile7Acc q q m out)) := by
    refine impI ?_
    have he : Prov [Tile7 q (.succ m) out] _ := horn_elim tile7AccBody_valid (termBelow_tup4 hq tb0 (termBelow_succ hm) ho) assumeHead
    rw [tile7Acc_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 804 → FreshInCtx u [Tile7 q (.succ m) out] := fun u _ _ =>
      freshInCtx_cons (tile7_not_free (termBelow_not_mem hq (by omega)) (termBelow_not_mem hm (by omega)) (termBelow_not_mem ho (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 804 → u ∉ (Tile7Acc q q m out).freeVars := fun u _ _ =>
      tile7Acc_not_free (termBelow_not_mem hq (by omega)) (termBelow_not_mem hq (by omega)) (termBelow_not_mem hm (by omega)) (termBelow_not_mem ho (by omega))
    have hNF3 : ∀ u, 800 ≤ u → u ≤ 804 →
        u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (tup4 q .zero (.succ m) out) (tup4 (.var hv0) .zero (.succ (.var hv1)) (.var hv2)))
          (Tile7Acc (.var hv0) (.var hv0) (.var hv1) (.var hv2)))))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · by_cases h2 : u = hv2
          · subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
          · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
              (not_mem_freeVars_eq_pair (not_mem_tup4_vars (termBelow_not_mem hq (by omega)) (by simp [Term.vars]) (termBelow_not_mem hm (by omega)) (termBelow_not_mem ho (by omega)))
                (not_mem_tup4_vars (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
              (tile7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))
    have hNF5 : ∀ u, 800 ≤ u → u ≤ 804 →
        u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
          (.and (.and (.eq (tup4 q .zero (.succ m) out) (tup4 (.var hv0) (push7T (.var hv1) (.var hv2)) (.var hv3) (push7T (.var hv1) (.var hv4))))
                      (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix)))
                (Tile7Acc (.var hv0) (.var hv2) (.var hv3) (.var hv4)))))))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · by_cases h2 : u = hv2
          · subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
          · by_cases h3 : u = hv3
            · subst h3; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))
            · have h4 : u = hv4 := by omega
              subst h4; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _))))))))
    refine orE he ?_ (orE assumeHead ?_ ?_)
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega))) (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (succNeZero m) (andEL (andER (andER (tup4_inj assumeHead)))))
    · refine exE3 hv0 hv1 hv2
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv0 (by omega) (by omega)) (hNF5 hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv1 (by omega) (by omega)) (hNF5 hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _)))))
          (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv2 (by omega) (by omega)) (hNF5 hv2 (by omega) (by omega))) (hFr hv2 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) assumeHead ?_
      let b1 := Form.and (.eq (tup4 q .zero (.succ m) out) (tup4 (.var hv0) .zero (.succ (.var hv1)) (.var hv2)))
        (Tile7Acc (.var hv0) (.var hv0) (.var hv1) (.var hv2))
      let b2 := Form.and (.and (.eq (tup4 q .zero (.succ m) out) (tup4 (.var hv0) (push7T (.var hv1) (.var hv2)) (.var hv3) (push7T (.var hv1) (.var hv4))))
        (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix))) (Tile7Acc (.var hv0) (.var hv2) (.var hv3) (.var hv4))
      let Δ1 := b1 :: .ex hv0 (.ex hv1 (.ex hv2 b1)) ::
        .or (.ex hv0 (.ex hv1 (.ex hv2 b1))) (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 b2))))) :: [Tile7 q (.succ m) out]
      have hT : Prov Δ1 _ := tup4_inj (andEL assumeHead)
      exact tile7Acc_congr (to900v hv0) (to900v hv0) (to900v hv1) (to900v hv2) (to900 hq) (to900 hq) (to900 hm) (to900 ho)
        (eqSymm (andEL hT)) (eqSymm (andEL hT)) (eqSymm (succInj (andEL (andER (andER hT))))) (eqSymm (andER (andER (andER hT)))) (andER assumeHead)
    · refine exE5 hv0 hv1 hv2 hv3 hv4
        (freshInCtx_cons (hNF5 hv0 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv0 (by omega) (by omega)) (hNF5 hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (hNF5 hv1 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv1 (by omega) (by omega)) (hNF5 hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (freshInCtx_cons (hNF5 hv2 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv2 (by omega) (by omega)) (hNF5 hv2 (by omega) (by omega))) (hFr hv2 (by omega) (by omega))))
        (freshInCtx_cons (hNF5 hv3 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv3 (by omega) (by omega)) (hNF5 hv3 (by omega) (by omega))) (hFr hv3 (by omega) (by omega))))
        (freshInCtx_cons (hNF5 hv4 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv4 (by omega) (by omega)) (hNF5 hv4 (by omega) (by omega))) (hFr hv4 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) (hG hv3 (by omega) (by omega)) (hG hv4 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7T_ne_zero (andEL (andER (andEL assumeHead)))) (eqSymm (andEL (andER (tup4_inj (andEL (andEL assumeHead)))))))
  exact impE (ofDerives hClosed) h

theorem tile7Acc_elim_cons {Γ : List Form} (rV : Nat) {q d t n out : Term}
    (hrV : rV < 800) (hq : TermBelow 800 q) (hd : TermBelow 800 d) (ht : TermBelow 800 t)
    (hn : TermBelow 800 n) (ho : TermBelow 800 out)
    (hr_nf : rV ∉ q.vars ∧ rV ∉ d.vars ∧ rV ∉ t.vars ∧ rV ∉ n.vars ∧ rV ∉ out.vars)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (h : Prov Γ (Tile7Acc q (push7T d t) n out)) :
    Prov Γ (.ex rV (.and (.eq out (push7T d (.var rV))) (Tile7Acc q t n (.var rV)))) := by
  let Q := Form.ex rV (.and (.eq out (push7T d (.var rV))) (Tile7Acc q t n (.var rV)))
  have hClosed : Prov [] (.imp (.lt .zero d) (.imp (.lt d radix) (.imp (Tile7Acc q (push7T d t) n out) Q))) := by
    refine impI (impI (impI ?_))
    let Δ0 := [Tile7Acc q (push7T d t) n out, .lt d radix, .lt .zero d]
    have he : Prov Δ0 _ := horn_elim tile7AccBody_valid (termBelow_tup4 hq (termBelow_push7T hd ht) hn ho) assumeHead
    rw [tile7Acc_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 804 → FreshInCtx u Δ0 := fun u _ _ =>
      freshInCtx_cons (tile7Acc_not_free (termBelow_not_mem hq (by omega)) (not_mem_push7T (termBelow_not_mem hd (by omega)) (termBelow_not_mem ht (by omega)))
        (termBelow_not_mem hn (by omega)) (termBelow_not_mem ho (by omega)))
        (freshInCtx_cons (not_mem_freeVars_lt (termBelow_not_mem hd (by omega)) (by rw [radix, term_vars_num]; simp))
          (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (termBelow_not_mem hd (by omega))) (freshInCtx_nil _)))
    have hG : ∀ u, 800 ≤ u → u ≤ 804 → u ∉ Q.freeVars := fun u _ _ =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (termBelow_not_mem ho (by omega)) (not_mem_push7T (termBelow_not_mem hd (by omega)) (by simp [Term.vars]; omega)))
        (tile7Acc_not_free (termBelow_not_mem hq (by omega)) (termBelow_not_mem ht (by omega)) (termBelow_not_mem hn (by omega)) (by simp [Term.vars]; omega))))
    have hNF3 : ∀ u, 800 ≤ u → u ≤ 804 →
        u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (tup4 q (push7T d t) n out) (tup4 (.var hv0) .zero (.succ (.var hv1)) (.var hv2)))
          (Tile7Acc (.var hv0) (.var hv0) (.var hv1) (.var hv2)))))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · by_cases h2 : u = hv2
          · subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
          · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
              (not_mem_freeVars_eq_pair (not_mem_tup4_vars (termBelow_not_mem hq (by omega)) (not_mem_push7T (termBelow_not_mem hd (by omega)) (termBelow_not_mem ht (by omega)))
                (termBelow_not_mem hn (by omega)) (termBelow_not_mem ho (by omega)))
                (not_mem_tup4_vars (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
              (tile7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))
    have hNF5 : ∀ u, 800 ≤ u → u ≤ 804 →
        u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
          (.and (.and (.eq (tup4 q (push7T d t) n out) (tup4 (.var hv0) (push7T (.var hv1) (.var hv2)) (.var hv3) (push7T (.var hv1) (.var hv4))))
                      (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix)))
                (Tile7Acc (.var hv0) (.var hv2) (.var hv3) (.var hv4)))))))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · by_cases h2 : u = hv2
          · subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
          · by_cases h3 : u = hv3
            · subst h3; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))
            · have h4 : u = hv4 := by omega
              subst h4; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _))))))))
    refine orE he ?_ (orE assumeHead ?_ ?_)
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega))) (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7T_ne_zero (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andEL (andER (tup4_inj assumeHead))))
    · refine exE3 hv0 hv1 hv2
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv0 (by omega) (by omega)) (hNF5 hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv1 (by omega) (by omega)) (hNF5 hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _)))))
          (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv2 (by omega) (by omega)) (hNF5 hv2 (by omega) (by omega))) (hFr hv2 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7T_ne_zero (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (andEL (andER (tup4_inj (andEL assumeHead)))))
    · refine exE5 hv0 hv1 hv2 hv3 hv4
        (freshInCtx_cons (hNF5 hv0 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv0 (by omega) (by omega)) (hNF5 hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (hNF5 hv1 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv1 (by omega) (by omega)) (hNF5 hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (freshInCtx_cons (hNF5 hv2 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv2 (by omega) (by omega)) (hNF5 hv2 (by omega) (by omega))) (hFr hv2 (by omega) (by omega))))
        (freshInCtx_cons (hNF5 hv3 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv3 (by omega) (by omega)) (hNF5 hv3 (by omega) (by omega))) (hFr hv3 (by omega) (by omega))))
        (freshInCtx_cons (hNF5 hv4 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF3 hv4 (by omega) (by omega)) (hNF5 hv4 (by omega) (by omega))) (hFr hv4 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) (hG hv3 (by omega) (by omega)) (hG hv4 (by omega) (by omega)) assumeHead ?_
      let b1 := Form.and (.eq (tup4 q (push7T d t) n out) (tup4 (.var hv0) .zero (.succ (.var hv1)) (.var hv2)))
        (Tile7Acc (.var hv0) (.var hv0) (.var hv1) (.var hv2))
      let b2 := Form.and (.and (.eq (tup4 q (push7T d t) n out) (tup4 (.var hv0) (push7T (.var hv1) (.var hv2)) (.var hv3) (push7T (.var hv1) (.var hv4))))
        (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix))) (Tile7Acc (.var hv0) (.var hv2) (.var hv3) (.var hv4))
      have hb1 : rV ∉ b1.freeVars := not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (not_mem_tup4_vars hr_nf.1 (not_mem_push7T hr_nf.2.1 hr_nf.2.2.1) hr_nf.2.2.2.1 hr_nf.2.2.2.2)
          (not_mem_tup4_vars (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
        (tile7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      have hb2 : rV ∉ b2.freeVars := not_mem_freeVars_and (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (not_mem_tup4_vars hr_nf.1 (not_mem_push7T hr_nf.2.1 hr_nf.2.2.1) hr_nf.2.2.2.1 hr_nf.2.2.2.2)
          (not_mem_tup4_vars (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
        (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
          (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp))))
        (tile7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      have hFrR : FreshInCtx rV (b2 :: .ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 b2)))) ::
          .or (.ex hv0 (.ex hv1 (.ex hv2 b1))) (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 b2))))) :: Δ0) :=
        freshInCtx_cons hb2 (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hb2))))))))))
          (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hb1))))))
              (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hb2)))))))))))
            (freshInCtx_cons (tile7Acc_not_free hr_nf.1 (not_mem_push7T hr_nf.2.1 hr_nf.2.2.1) hr_nf.2.2.2.1 hr_nf.2.2.2.2)
              (freshInCtx_cons (not_mem_freeVars_lt hr_nf.2.1 (by rw [radix, term_vars_num]; simp))
                (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) hr_nf.2.1) (freshInCtx_nil _))))))
      refine exE rV hFrR (not_mem_freeVars_ex_self rV _) (ex_eq_var rV (.var hv4) (by simp [Term.vars]; omega)) ?_
      let Δ1 := Form.eq (.var rV) (.var hv4) :: b2 :: .ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 b2)))) ::
        .or (.ex hv0 (.ex hv1 (.ex hv2 b1))) (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 b2))))) :: Δ0
      have hT : Prov Δ1 _ := tup4_inj (andEL (andEL (weakHead assumeHead)))
      have hInj : Prov Δ1 _ := push7T_inj (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        (andER (andER (andEL (weakHead assumeHead)))) (andEL (andER hT))
      exact exI_self rV _ (andI
        (eqTrans (andER (andER (andER hT))) (push7T_congr (eqSymm (andEL hInj)) (eqSymm assumeHead)))
        (tile7Acc_congr (to900v hv0) (to900v hv2) (to900v hv3) (to900v hv4)
          (to900 hq) (to900 ht) (to900 hn) (to900 (termBelow_var hrV))
          (eqSymm (andEL hT)) (eqSymm (andER hInj)) (eqSymm (andEL (andER (andER hT)))) (eqSymm assumeHead)
          (andER (weakHead assumeHead))))
  exact impE (impE (impE (ofDerives hClosed) hpos) hlt) h

theorem tile7Acc_of_push7 {Γ : List Form} {q cur n r out : Term}
    (hq : TermBelow 800 q) (hc : TermBelow 800 cur) (hn : TermBelow 800 n)
    (hr : TermBelow 800 r) (ho : TermBelow 800 out)
    (hNz : Prov Γ (Nz7 cur)) (hT : Prov Γ (Tile7 q n r)) (hP : Prov Γ (Push7 cur r out)) :
    Prov Γ (Tile7Acc q cur n out) := by
  let F (c' r' o' : Term) : Form :=
    .imp (Nz7 c') (.imp (Push7 c' r' o') (.all hv0 (.all hv1 (.imp (Tile7 (.var hv0) (.var hv1) r') (Tile7Acc (.var hv0) c' (.var hv1) o')))))
  have hFB : ∀ c' r' o', AllBoundIn 800 906 (F c' r' o') := fun _ _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (tile7_boundIn _ _ _) (tile7Acc_boundIn _ _ _ _)))))
  have hFFV : ∀ c' r' o' z, z ∈ (F c' r' o').freeVars → z ∈ c'.vars ∨ z ∈ r'.vars ∨ z ∈ o'.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h1 | h2 | ⟨⟨h3, hn1⟩, hn0⟩
    · exact Or.inl (nz7_freeVars _ z h1)
    · exact push7_freeVars _ _ _ z h2
    · rcases h3 with h3a | h3b
      · rcases tile7_freeVars _ _ _ z h3a with h | h | h
        · simp [Term.vars] at h; omega
        · simp [Term.vars] at h; omega
        · exact Or.inr (Or.inl h)
      · rcases tile7Acc_freeVars _ _ _ _ z h3b with h | h | h | h
        · simp [Term.vars] at h; omega
        · exact Or.inl h
        · simp [Term.vars] at h; omega
        · exact Or.inr (Or.inr h)
  have hFSub : ∀ c' r' o' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F c' r' o').subst v s = F (c'.subst v s) (r'.subst v s) (o'.subst v s) :=
    fun _ _ _ v hv _ => by
      simp only [F, Form.subst, show hv0 ≠ v by omega, show hv1 ≠ v by omega, ↓reduceIte,
        nz7_subst _ v (by omega), push7_subst_form _ _ _ v (by omega),
        tile7_subst _ _ _ v (by omega), tile7Acc_subst _ _ _ _ v (by omega), Term.subst]
  have hAll := strong_ind_fn2 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI (allI hv0 (freshInCtx_cons (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (nz7_not_free (by simp [Term.vars])) (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars], by
        intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
        rcases hFFV _ _ _ hv0 hm.1.1 with h | h | h <;> simp [Term.vars] at h⟩)) (freshInCtx_nil _))))
      (allI hv1 (freshInCtx_cons (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (nz7_not_free (by simp [Term.vars])) (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars], by
          intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
          rcases hFFV _ _ _ hv1 hm.1.1 with h | h | h <;> simp [Term.vars] at h⟩)) (freshInCtx_nil _)))) (impI ?_))))
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (F (.var 709) (.var 710) (.var 711))))
    let Δ0 := [Tile7 (.var hv0) (.var hv1) (.var 710), Push7 (.var 700) (.var 710) (.var 711), Nz7 (.var 700), IH]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (tile7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
            (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, by
              intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
              rcases hFFV _ _ _ u hm.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega⟩)) (freshInCtx_nil _))))
    have hG : ∀ u, u < 700 → u ∉ (Tile7Acc (.var hv0) (.var 700) (.var hv1) (.var 711)).freeVars := fun u hu =>
      tile7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine nz7_cases 600 601 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr 600 (by omega)) (hFr 601 (by omega)) (hG 600 (by omega)) (hG 601 (by omega)) (weakHead (weakHead assumeHead)) ?_ ?_
    · let Δn := Form.eq (.var 700) .zero :: Δ0
      have hP0 : Prov Δn (Push7 .zero (.var 710) (.var 711)) :=
        push7_form_congr (to900v 700) (to900v 710) (to900v 711) (to900 tb0) (to900v 710) (to900v 711)
          assumeHead (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead))
      have hEq : Prov Δn (.eq (.var 711) (.var 710)) := push7_elim_nil (tbv 710) (tbv 711) hP0
      exact tile7Acc_congr (to900v hv0) (to900 tb0) (to900v hv1) (to900v 710) (to900v hv0) (to900v 700) (to900v hv1) (to900v 711)
        (eqRefl _) (eqSymm assumeHead) (eqRefl _) (eqSymm hEq) (weakHead assumeHead)
    · let bC := Form.and (.and (.eq (.var 700) (push7T (.var 600) (.var 601))) (.and (.lt .zero (.var 600)) (.lt (.var 600) radix))) (Nz7 (.var 601))
      let Δ1 := bC :: Δ0
      have hFr1 : ∀ u, 602 ≤ u → u ≤ 604 → FreshInCtx u Δ1 := fun u _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
            (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp)))) (nz7_not_free (by simp [Term.vars]; omega)))
          (hFr u (by omega))
      have hPc : Prov Δ1 (Push7 (push7T (.var 600) (.var 601)) (.var 710) (.var 711)) :=
        push7_form_congr (to900v 700) (to900v 710) (to900v 711) (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900v 710) (to900v 711)
          (andEL (andEL assumeHead)) (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead))
      have hEP : Prov Δ1 _ := push7_elim_cons 602 (by decide) (tbv 600) (tbv 601) (tbv 710) (tbv 711)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead))) hPc
      refine exE 602 (hFr1 602 (by omega) (by omega)) (hG 602 (by omega)) hEP ?_
      let Δ2 := Form.and (.eq (.var 711) (push7T (.var 600) (.var 602))) (Push7 (.var 601) (.var 710) (.var 602)) :: Δ1
      have hFr2 : ∀ u, 603 ≤ u → u ≤ 604 → FreshInCtx u Δ2 := fun u _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (hFr1 u (by omega) (by omega))
      refine exE 603 (hFr2 603 (by omega) (by omega)) (hG 603 (by omega)) (ex_eq_var 603 (.var hv0) (by simp [Term.vars])) ?_
      refine exE 604 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr2 604 (by omega) (by omega)))
        (hG 604 (by omega)) (ex_eq_var 604 (.var hv1) (by simp [Term.vars])) ?_
      let Δ3 := Form.eq (.var 604) (.var hv1) :: Form.eq (.var 603) (.var hv0) :: Δ2
      have hlt : Prov Δ3 (.lt (.var 601) (.var 700)) :=
        ltRwR (.var 601) (eqSymm (andEL (andEL (weakHead (weakHead (weakHead assumeHead))))))
          (tail_lt_push7T (andEL (andER (andEL (weakHead (weakHead (weakHead assumeHead)))))))
      have hIH : Prov Δ3 (F (.var 601) (.var 710) (.var 602)) :=
        inst_ball_fn2 F hFB hFFV (fun _ _ _ v hv s => hFSub _ _ _ v (by omega) s)
          (tbv 601) (tbv 710) (tbv 602) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) hlt
      have hIHAll : Prov Δ3 (.all hv0 (.all hv1 (.imp (Tile7 (.var hv0) (.var hv1) (.var 710)) (Tile7Acc (.var hv0) (.var 601) (.var hv1) (.var 602))))) :=
        impE (impE hIH (andER (weakHead (weakHead (weakHead assumeHead))))) (andER (weakHead (weakHead assumeHead)))
      have hI1 := allE_below (lo := 800) (hi := 906) hv0 (.var 603) _
        (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (tile7_boundIn _ _ _) (tile7Acc_boundIn _ _ _ _))) (tbv 603) hIHAll
      simp only [Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte, tile7_subst _ _ _ hv0 (Or.inl (by decide)),
        tile7Acc_subst _ _ _ _ hv0 (Or.inl (by decide)), Term.subst, show (710 : Nat) ≠ hv0 by decide, show (601 : Nat) ≠ hv0 by decide, show (602 : Nat) ≠ hv0 by decide] at hI1
      have hI2 := allE_below (lo := 800) (hi := 906) hv1 (.var 604) _ (allBoundIn_imp (tile7_boundIn _ _ _) (tile7Acc_boundIn _ _ _ _)) (tbv 604) hI1
      simp only [Form.subst, ↓reduceIte, tile7_subst _ _ _ hv1 (Or.inl (by decide)), tile7Acc_subst _ _ _ _ hv1 (Or.inl (by decide)),
        Term.subst, show (603 : Nat) ≠ hv1 by decide, show (710 : Nat) ≠ hv1 by decide, show (601 : Nat) ≠ hv1 by decide, show (602 : Nat) ≠ hv1 by decide] at hI2
      have hT6 : Prov Δ3 (Tile7 (.var 603) (.var 604) (.var 710)) :=
        tile7_congr (to900v hv0) (to900v hv1) (to900v 710) (to900v 603) (to900v 604) (to900v 710)
          (eqSymm (weakHead assumeHead)) (eqSymm assumeHead) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hAcc6 : Prov Δ3 (Tile7Acc (.var 603) (.var 601) (.var 604) (.var 602)) := impE hI2 hT6
      have hAccC : Prov Δ3 (Tile7Acc (.var 603) (push7T (.var 600) (.var 601)) (.var 604) (push7T (.var 600) (.var 602))) :=
        tile7Acc_cons (tbv 603) (tbv 600) (tbv 601) (tbv 604) (tbv 602)
          (andEL (andER (andEL (weakHead (weakHead (weakHead assumeHead))))))
          (andER (andER (andEL (weakHead (weakHead (weakHead assumeHead)))))) hAcc6
      exact tile7Acc_congr (to900v 603) (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900v 604) (to900 (termBelow_push7T (tbv 600) (tbv 602)))
        (to900v hv0) (to900v 700) (to900v hv1) (to900v 711)
        (weakHead assumeHead) (eqSymm (andEL (andEL (weakHead (weakHead (weakHead assumeHead)))))) assumeHead
        (eqSymm (andEL (weakHead (weakHead assumeHead)))) hAccC) hc hr ho
  have hS := impE (impE hAll hNz) hP
  have h1 := allE_below (lo := 800) (hi := 906) hv0 q _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (tile7_boundIn _ _ _) (tile7Acc_boundIn _ _ _ _))) hq hS
  simp only [Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte, tile7_subst _ _ _ hv0 (Or.inl (by decide)),
    tile7Acc_subst _ _ _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free r hv0 q (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free cur hv0 q (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free out hv0 q (termBelow_not_mem ho (by omega))] at h1
  have h2 := allE_below (lo := 800) (hi := 906) hv1 n _ (allBoundIn_imp (tile7_boundIn _ _ _) (tile7Acc_boundIn _ _ _ _)) hn h1
  simp only [Form.subst, ↓reduceIte, tile7_subst _ _ _ hv1 (Or.inl (by decide)),
    tile7Acc_subst _ _ _ _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free q hv1 n (termBelow_not_mem hq (by omega)),
    term_subst_of_not_free r hv1 n (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free cur hv1 n (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free out hv1 n (termBelow_not_mem ho (by omega))] at h2
  exact impE h2 hT

theorem tile7Acc_to_push7 {Γ : List Form} (rV : Nat) {q cur n out : Term}
    (hrV : rV < 800) (hq : TermBelow 800 q) (hc : TermBelow 800 cur) (hn : TermBelow 800 n) (ho : TermBelow 800 out)
    (hr_nf : rV ∉ q.vars ∧ rV ∉ cur.vars ∧ rV ∉ n.vars ∧ rV ∉ out.vars)
    (hNz : Prov Γ (Nz7 cur)) (hA : Prov Γ (Tile7Acc q cur n out)) :
    Prov Γ (.ex rV (.and (Tile7 q n (.var rV)) (Push7 cur (.var rV) out))) := by
  let F (c' q' n' o' : Term) : Form :=
    .imp (Nz7 c') (.imp (Tile7Acc q' c' n' o') (.ex hv0 (.and (Tile7 q' n' (.var hv0)) (Push7 c' (.var hv0) o'))))
  have hFB : ∀ c' q' n' o', AllBoundIn 800 906 (F c' q' n' o') := fun _ _ _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (tile7Acc_boundIn _ _ _ _)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (tile7_boundIn _ _ _) (push7_boundIn _ _ _))))
  have hFFV : ∀ c' q' n' o' z, z ∈ (F c' q' n' o').freeVars → z ∈ c'.vars ∨ z ∈ q'.vars ∨ z ∈ n'.vars ∨ z ∈ o'.vars :=
    fun _ _ _ _ z hz => by
      simp only [F, Form.ex, Form.and, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
      rcases hz with h1 | h2 | ⟨h3, hne⟩
      · exact Or.inl (nz7_freeVars _ z h1)
      · rcases tile7Acc_freeVars _ _ _ _ z h2 with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rcases h3 with h3a | h3b
        · rcases tile7_freeVars _ _ _ z h3a with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · simp [Term.vars] at h; omega
        · rcases push7_freeVars _ _ _ z h3b with h | h | h
          · exact Or.inl h
          · simp [Term.vars] at h; omega
          · exact Or.inr (Or.inr (Or.inr h))
  have hFSub : ∀ c' q' n' o' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F c' q' n' o').subst v s = F (c'.subst v s) (q'.subst v s) (n'.subst v s) (o'.subst v s) :=
    fun _ _ _ _ v hv _ => by
      simp only [F, Form.ex, Form.and, Form.subst, show hv0 ≠ v by omega, ↓reduceIte,
        nz7_subst _ v (by omega), tile7Acc_subst _ _ _ _ v (by omega),
        tile7_subst _ _ _ v (by omega), push7_subst_form _ _ _ v (by omega), Term.subst]
  have hEx800 := impE (impE (strong_ind_fn3 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI ?_)
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (.all 712 (F (.var 709) (.var 710) (.var 711) (.var 712)))))
    let Δ0 := [Tile7Acc (.var 710) (.var 700) (.var 711) (.var 712), Nz7 (.var 700), IH]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (tile7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, by
            intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
            rcases hFFV _ _ _ _ u hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega⟩)) (freshInCtx_nil _)))
    have hG : ∀ u, u < 700 → u ∉ (Form.ex hv0 (.and (Tile7 (.var 710) (.var 711) (.var hv0)) (Push7 (.var 700) (.var hv0) (.var 712)))).freeVars :=
      fun u hu => not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (tile7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
    refine nz7_cases 600 601 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr 600 (by omega)) (hFr 601 (by omega)) (hG 600 (by omega)) (hG 601 (by omega)) (weakHead assumeHead) ?_ ?_
    · refine exI_below hv0 (.var 712) _ (allBoundIn_and (tile7_boundIn _ _ _) (push7_boundIn _ _ _)) (tbv 712) ?_
      simp only [Form.and, Form.subst, tile7_subst _ _ _ hv0 (Or.inl (by decide)), push7_subst_form _ _ _ hv0 (Or.inl (by decide)),
        Term.subst, show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide, show (712 : Nat) ≠ hv0 by decide, ↓reduceIte]
      exact andI
        (tile7Acc_congr (to900v 710) (to900v 700) (to900v 711) (to900v 712) (to900v 710) (to900 tb0) (to900v 711) (to900v 712)
          (eqRefl _) assumeHead (eqRefl _) (eqRefl _) (weakHead assumeHead))
        (push7_form_congr (to900 tb0) (to900v 712) (to900v 712) (to900v 700) (to900v 712) (to900v 712)
          (eqSymm assumeHead) (eqRefl _) (eqRefl _) (push7_nil (tbv 712)))
    · let bC := Form.and (.and (.eq (.var 700) (push7T (.var 600) (.var 601))) (.and (.lt .zero (.var 600)) (.lt (.var 600) radix))) (Nz7 (.var 601))
      let Δ1 := bC :: Δ0
      have hAc : Prov Δ1 (Tile7Acc (.var 710) (push7T (.var 600) (.var 601)) (.var 711) (.var 712)) :=
        tile7Acc_congr (to900v 710) (to900v 700) (to900v 711) (to900v 712)
          (to900v 710) (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900v 711) (to900v 712)
          (eqRefl _) (andEL (andEL assumeHead)) (eqRefl _) (eqRefl _) (weakHead assumeHead)
      have hFr1 : ∀ u, 602 ≤ u → u ≤ 603 → FreshInCtx u Δ1 := fun u _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
            (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp)))) (nz7_not_free (by simp [Term.vars]; omega)))
          (hFr u (by omega))
      have hEA : Prov Δ1 _ := tile7Acc_elim_cons 602 (by decide) (tbv 710) (tbv 600) (tbv 601) (tbv 711) (tbv 712)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead))) hAc
      refine exE 602 (hFr1 602 (by omega) (by omega)) (hG 602 (by omega)) hEA ?_
      let Δ2 := Form.and (.eq (.var 712) (push7T (.var 600) (.var 602))) (Tile7Acc (.var 710) (.var 601) (.var 711) (.var 602)) :: Δ1
      have hlt : Prov Δ2 (.lt (.var 601) (.var 700)) :=
        ltRwR (.var 601) (eqSymm (andEL (andEL (weakHead assumeHead)))) (tail_lt_push7T (andEL (andER (andEL (weakHead assumeHead)))))
      have hIH : Prov Δ2 (F (.var 601) (.var 710) (.var 711) (.var 602)) :=
        inst_ball_fn3 F hFB hFFV (fun _ _ _ _ v hv s => hFSub _ _ _ _ v (by omega) s)
          (tbv 601) (tbv 710) (tbv 711) (tbv 602) (weakHead (weakHead (weakHead (weakHead assumeHead)))) hlt
      have hEx1 : Prov Δ2 (.ex hv0 (.and (Tile7 (.var 710) (.var 711) (.var hv0)) (Push7 (.var 601) (.var hv0) (.var 602)))) :=
        impE (impE hIH (andER (weakHead assumeHead))) (andER assumeHead)
      have hFr800 : FreshInCtx hv0 Δ2 :=
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
          (tile7Acc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))
          (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
            (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
            (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]))
              (not_mem_freeVars_lt (by simp [Term.vars]) (by rw [radix, term_vars_num]; simp)))) (nz7_not_free (by simp [Term.vars])))
            (freshInCtx_cons (tile7Acc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
              (freshInCtx_cons (nz7_not_free (by simp [Term.vars]))
                (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars], by
                  intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                  rcases hFFV _ _ _ _ hv0 hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h⟩)) (freshInCtx_nil _)))))
      refine exE hv0 hFr800 (not_mem_freeVars_ex_self hv0 _) hEx1 ?_
      let Δ3 := Form.and (Tile7 (.var 710) (.var 711) (.var hv0)) (Push7 (.var 601) (.var hv0) (.var 602)) :: Δ2
      refine exE 603 (freshInCtx_cons (not_mem_freeVars_and (tile7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))
        (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
          (tile7Acc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))
          (hFr1 603 (by omega) (by omega))))
        (hG 603 (by omega)) (ex_eq_var 603 (.var hv0) (by simp [Term.vars])) ?_
      let Δ4 := Form.eq (.var 603) (.var hv0) :: Δ3
      have hT603 : Prov Δ4 (Tile7 (.var 710) (.var 711) (.var 603)) :=
        tile7_congr (to900v 710) (to900v 711) (to900v hv0) (to900v 710) (to900v 711) (to900v 603)
          (eqRefl _) (eqRefl _) (eqSymm assumeHead) (andEL (weakHead assumeHead))
      have hP603 : Prov Δ4 (Push7 (.var 601) (.var 603) (.var 602)) :=
        push7_form_congr (to900v 601) (to900v hv0) (to900v 602) (to900v 601) (to900v 603) (to900v 602)
          (eqRefl _) (eqSymm assumeHead) (eqRefl _) (andER (weakHead assumeHead))
      have hPC : Prov Δ4 (Push7 (.var 700) (.var 603) (.var 712)) :=
        push7_form_congr (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900v 603) (to900 (termBelow_push7T (tbv 600) (tbv 602)))
          (to900v 700) (to900v 603) (to900v 712)
          (eqSymm (andEL (andEL (weakHead (weakHead (weakHead assumeHead)))))) (eqRefl _)
          (eqSymm (andEL (weakHead (weakHead assumeHead))))
          (push7_cons (tbv 600) (tbv 601) (tbv 603) (tbv 602)
            (andEL (andER (andEL (weakHead (weakHead (weakHead assumeHead))))))
            (andER (andER (andEL (weakHead (weakHead (weakHead assumeHead)))))) hP603)
      refine exI_below hv0 (.var 603) _ (allBoundIn_and (tile7_boundIn _ _ _) (push7_boundIn _ _ _)) (tbv 603) ?_
      simp only [Form.and, Form.subst, tile7_subst _ _ _ hv0 (Or.inl (by decide)), push7_subst_form _ _ _ hv0 (Or.inl (by decide)),
        Term.subst, show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide, show (712 : Nat) ≠ hv0 by decide, ↓reduceIte]
      exact andI hT603 hPC) hc hq hn ho) hNz) hA
  let Q := Form.ex rV (.and (Tile7 q n (.var rV)) (Push7 cur (.var rV) out))
  have hRen : Prov [] (.imp (.ex hv0 (.and (Tile7 q n (.var hv0)) (Push7 cur (.var hv0) out))) Q) := by
    refine impI ?_
    refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (tile7_not_free (termBelow_not_mem hq (by omega)) (termBelow_not_mem hn (by omega)) (by simp [Term.vars]; omega))
        (push7_not_free (termBelow_not_mem hc (by omega)) (by simp [Term.vars]; omega) (termBelow_not_mem ho (by omega)))))) assumeHead ?_
    refine exE rV (freshInCtx_cons (not_mem_freeVars_and (tile7_not_free hr_nf.1 hr_nf.2.2.1 (by simp [Term.vars]; omega))
        (push7_not_free hr_nf.2.1 (by simp [Term.vars]; omega) hr_nf.2.2.2))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (tile7_not_free hr_nf.1 hr_nf.2.2.1 (by simp [Term.vars]; omega))
        (push7_not_free hr_nf.2.1 (by simp [Term.vars]; omega) hr_nf.2.2.2)))) (freshInCtx_nil _)))
      (not_mem_freeVars_ex_self rV _) (ex_eq_var rV (.var hv0) (by simp [Term.vars]; omega)) ?_
    exact exI_self rV _ (andI
      (tile7_congr (to900 hq) (to900 hn) (to900v hv0) (to900 hq) (to900 hn) (to900 (termBelow_var hrV)) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (andEL (weakHead assumeHead)))
      (push7_form_congr (to900 hc) (to900v hv0) (to900 ho) (to900 hc) (to900 (termBelow_var hrV)) (to900 ho) (eqRefl _) (eqSymm assumeHead) (eqRefl _) (andER (weakHead assumeHead))))
  exact impE (ofDerives hRen) hEx800

theorem tile7_succ {Γ : List Form} {q m r out : Term}
    (hq : TermBelow 800 q) (hm : TermBelow 800 m) (hr : TermBelow 800 r) (ho : TermBelow 800 out)
    (hNz : Prov Γ (Nz7 q)) (hT : Prov Γ (Tile7 q m r)) (hP : Prov Γ (Push7 q r out)) :
    Prov Γ (Tile7 q (.succ m) out) :=
  tile7Acc_zero_succ hq hm ho (tile7Acc_of_push7 hq hq hm hr ho hNz hT hP)

theorem tile7_elim_succ {Γ : List Form} (rV : Nat) {q m out : Term}
    (hrV : rV < 800) (hq : TermBelow 800 q) (hm : TermBelow 800 m) (ho : TermBelow 800 out)
    (hr_nf : rV ∉ q.vars ∧ rV ∉ m.vars ∧ rV ∉ out.vars)
    (hNz : Prov Γ (Nz7 q)) (hT : Prov Γ (Tile7 q (.succ m) out)) :
    Prov Γ (.ex rV (.and (Tile7 q m (.var rV)) (Push7 q (.var rV) out))) :=
  tile7Acc_to_push7 rV hrV hq hq hm ho ⟨hr_nf.1, hr_nf.1, hr_nf.2.1, hr_nf.2.2⟩ hNz (tile7_elim_succ_acc hq hm ho hT)

theorem tile7_total {Γ : List Form} (outV : Nat) {q n : Term}
    (ho : outV < 800) (hq : TermBelow 800 q) (hn : TermBelow 800 n)
    (ho_nf : outV ∉ q.vars ∧ outV ∉ n.vars) (hNz : Prov Γ (Nz7 q)) :
    Prov Γ (.ex outV (Tile7 q n (.var outV))) := by
  let F (n' q' : Term) : Form := .imp (Nz7 q') (.ex hv0 (Tile7 q' n' (.var hv0)))
  have hFB : ∀ n' q', AllBoundIn 800 906 (F n' q') := fun _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_ex (by omega) (by omega) (tile7_boundIn _ _ _))
  have hFSub : ∀ n' q' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n' q').subst v s = F (n'.subst v s) (q'.subst v s) :=
    fun _ _ v hv _ => by
      simp only [F, Form.ex, Form.subst, show hv0 ≠ v by omega, ↓reduceIte, nz7_subst _ v (by omega), tile7_subst _ _ _ v (by omega), Term.subst]
  have hEx800 := impE (nat_ind_fn1 (Γ := Γ) F hFB hFSub (by
    refine impI ?_
    refine exI_below hv0 .zero _ (tile7_boundIn _ _ _) tb0 ?_
    simp only [tile7_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst, show (710 : Nat) ≠ hv0 by decide, ↓reduceIte]
    exact tile7_zero (tbv 710)) (by
    refine impI ?_
    let IH := Form.all 710 (F (.var 700) (.var 710))
    let Δ0 := [Nz7 (.var 710), IH]
    have hIH : Prov Δ0 (F (.var 700) (.var 710)) :=
      inst_all_fn1 (fun q' => F (.var 700) q') (fun _ => hFB _ _)
        (fun _ v hv s => by rw [hFSub _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
        (tbv 710) (weakHead assumeHead)
    have hEx0 : Prov Δ0 (.ex hv0 (Tile7 (.var 710) (.var 700) (.var hv0))) := impE hIH assumeHead
    have hFr800 : FreshInCtx hv0 Δ0 :=
      freshInCtx_cons (nz7_not_free (by simp [Term.vars]))
        (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp (nz7_not_free (by simp [Term.vars])) (not_mem_freeVars_ex_self hv0 _)))) (freshInCtx_nil _))
    refine exE hv0 hFr800 (not_mem_freeVars_ex_self hv0 _) hEx0 ?_
    let Δ1 := Tile7 (.var 710) (.var 700) (.var hv0) :: Δ0
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ1 := fun u hu =>
      freshInCtx_cons (tile7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp (nz7_not_free (by simp [Term.vars]; omega))
            (not_mem_freeVars_ex (Or.inr (tile7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))) (freshInCtx_nil _)))
    have hG : ∀ u, u < 700 → u ∉ (Form.ex hv0 (Tile7 (.var 710) (.succ (.var 700)) (.var hv0))).freeVars := fun u hu =>
      not_mem_freeVars_ex (Or.inr (tile7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
    refine exE 600 (hFr 600 (by omega)) (hG 600 (by omega)) (ex_eq_var 600 (.var hv0) (by simp [Term.vars])) ?_
    let Δ2 := Form.eq (.var 600) (.var hv0) :: Δ1
    have hT600 : Prov Δ2 (Tile7 (.var 710) (.var 700) (.var 600)) :=
      tile7_congr (to900v 710) (to900v 700) (to900v hv0) (to900v 710) (to900v 700) (to900v 600)
        (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
    have hPEx : Prov Δ2 _ := push7_total 601 (by decide) (tbv 710) (tbv 600) ⟨by simp [Term.vars], by simp [Term.vars]⟩ (weakHead (weakHead assumeHead))
    refine exE 601 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr 601 (by omega))) (hG 601 (by omega)) hPEx ?_
    have hTS : Prov (Push7 (.var 710) (.var 600) (.var 601) :: Δ2) (Tile7 (.var 710) (.succ (.var 700)) (.var 601)) :=
      tile7_succ (tbv 710) (tbv 700) (tbv 600) (tbv 601) (weakHead (weakHead (weakHead assumeHead))) (weakHead hT600) assumeHead
    refine exI_below hv0 (.var 601) _ (tile7_boundIn _ _ _) (tbv 601) ?_
    simp only [tile7_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst, show (710 : Nat) ≠ hv0 by decide, show (700 : Nat) ≠ hv0 by decide, ↓reduceIte]
    exact hTS) hn hq) hNz
  have hRen : Prov [] (.imp (.ex hv0 (Tile7 q n (.var hv0))) (.ex outV (Tile7 q n (.var outV)))) := by
    refine impI ?_
    refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (tile7_not_free (termBelow_not_mem hq (by omega)) (termBelow_not_mem hn (by omega)) (by simp [Term.vars]; omega)))) assumeHead ?_
    refine exE outV (freshInCtx_cons (tile7_not_free ho_nf.1 ho_nf.2 (by simp [Term.vars]; omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (tile7_not_free ho_nf.1 ho_nf.2 (by simp [Term.vars]; omega)))) (freshInCtx_nil _)))
      (not_mem_freeVars_ex_self outV _) (ex_eq_var outV (.var hv0) (by simp [Term.vars]; omega)) ?_
    exact exI_self outV _ (tile7_congr (to900 hq) (to900 hn) (to900v hv0) (to900 hq) (to900 hn) (to900 (termBelow_var ho)) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead))
  exact impE (ofDerives hRen) hEx800

theorem tile7_unique {Γ : List Form} {q n o1 o2 : Term}
    (hq : TermBelow 800 q) (hn : TermBelow 800 n) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (hNz : Prov Γ (Nz7 q)) (h1 : Prov Γ (Tile7 q n o1)) (h2 : Prov Γ (Tile7 q n o2)) :
    Prov Γ (.eq o1 o2) := by
  let F (n' q' x y : Term) : Form := .imp (Nz7 q') (.imp (Tile7 q' n' x) (.imp (Tile7 q' n' y) (.eq x y)))
  have hFB : ∀ n' q' x y, AllBoundIn 800 906 (F n' q' x y) := fun _ _ _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (tile7_boundIn _ _ _) (allBoundIn_imp (tile7_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))
  have hFFV : ∀ n' q' x y z, z ∈ (F n' q' x y).freeVars → z ∈ n'.vars ∨ z ∈ q'.vars ∨ z ∈ x.vars ∨ z ∈ y.vars :=
    fun _ _ _ _ z hz => by
      simp only [F, Form.freeVars, List.mem_append] at hz
      rcases hz with h1 | h2 | h3 | h4 | h5
      · exact Or.inr (Or.inl (nz7_freeVars _ z h1))
      · rcases tile7_freeVars _ _ _ z h2 with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases tile7_freeVars _ _ _ z h3 with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h4))
      · exact Or.inr (Or.inr (Or.inr h5))
  have hFSub : ∀ n' q' x y v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F n' q' x y).subst v s = F (n'.subst v s) (q'.subst v s) (x.subst v s) (y.subst v s) :=
    fun _ _ _ _ v hv _ => by simp only [F, Form.subst, nz7_subst _ v (by omega), tile7_subst _ _ _ v (by omega)]
  have hAll := nat_ind_fn3 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI (impI ?_))
    exact eqTrans (tile7_elim_zero (tbv 710) (tbv 711) (weakHead assumeHead)) (eqSymm (tile7_elim_zero (tbv 710) (tbv 712) assumeHead))) (by
    refine impI (impI (impI ?_))
    let IH := Form.all 710 (.all 711 (.all 712 (F (.var 700) (.var 710) (.var 711) (.var 712))))
    let Δ0 := [Tile7 (.var 710) (.succ (.var 700)) (.var 712), Tile7 (.var 710) (.succ (.var 700)) (.var 711), Nz7 (.var 710), IH]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (tile7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (tile7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
            (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                 rcases hFFV _ _ _ _ u hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _))))
    have hG : ∀ u, u < 700 → u ∉ (Form.eq (.var 711) (.var 712)).freeVars := fun u hu =>
      not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    have hE1 : Prov Δ0 _ := tile7_elim_succ 600 (by decide) (tbv 710) (tbv 700) (tbv 711)
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead (weakHead assumeHead)) (weakHead assumeHead)
    refine exE 600 (hFr 600 (by omega)) (hG 600 (by omega)) hE1 ?_
    let Δ1 := Form.and (Tile7 (.var 710) (.var 700) (.var 600)) (Push7 (.var 710) (.var 600) (.var 711)) :: Δ0
    have hE2 : Prov Δ1 _ := tile7_elim_succ 601 (by decide) (tbv 710) (tbv 700) (tbv 712)
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead (weakHead (weakHead assumeHead))) (weakHead assumeHead)
    refine exE 601 (freshInCtx_cons (not_mem_freeVars_and (tile7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
      (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr 601 (by omega))) (hG 601 (by omega)) hE2 ?_
    let Δ2 := Form.and (Tile7 (.var 710) (.var 700) (.var 601)) (Push7 (.var 710) (.var 601) (.var 712)) :: Δ1
    have hIH : Prov Δ2 (F (.var 700) (.var 710) (.var 600) (.var 601)) :=
      inst_all_fn3 (fun q' x y => F (.var 700) q' x y)
        (fun _ _ _ => hFB _ _ _ _) (fun z hz => by rcases hFFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ _ v hv s => by rw [hFSub _ _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
        (tbv 710) (tbv 600) (tbv 601) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    have hNz2 : Prov Δ2 (Nz7 (.var 710)) := weakHead (weakHead (weakHead (weakHead assumeHead)))
    have hEqR : Prov Δ2 (.eq (.var 600) (.var 601)) :=
      impE (impE (impE hIH hNz2) (andEL (weakHead assumeHead))) (andEL assumeHead)
    have hP2' : Prov Δ2 (Push7 (.var 710) (.var 600) (.var 712)) :=
      push7_form_congr (to900v 710) (to900v 601) (to900v 712) (to900v 710) (to900v 600) (to900v 712)
        (eqRefl _) (eqSymm hEqR) (eqRefl _) (andER assumeHead)
    exact push7_unique (tbv 710) (tbv 600) (tbv 711) (tbv 712) hNz2 (andER (weakHead assumeHead)) hP2') hn hq ho1 ho2
  exact impE (impE (impE hAll hNz) h1) h2

theorem tile7_nz7 {Γ : List Form} {q n out : Term}
    (hq : TermBelow 800 q) (hn : TermBelow 800 n) (ho : TermBelow 800 out)
    (hNz : Prov Γ (Nz7 q)) (hT : Prov Γ (Tile7 q n out)) : Prov Γ (Nz7 out) := by
  let F (n' q' o' : Term) : Form := .imp (Nz7 q') (.imp (Tile7 q' n' o') (Nz7 o'))
  have hFB : ∀ n' q' o', AllBoundIn 800 906 (F n' q' o') := fun _ _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (tile7_boundIn _ _ _) (nz7_boundIn _))
  have hFFV : ∀ n' q' o' z, z ∈ (F n' q' o').freeVars → z ∈ n'.vars ∨ z ∈ q'.vars ∨ z ∈ o'.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3
    · exact Or.inr (Or.inl (nz7_freeVars _ z h1))
    · rcases tile7_freeVars _ _ _ z h2 with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inr (nz7_freeVars _ z h3))
  have hFSub : ∀ n' q' o' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n' q' o').subst v s = F (n'.subst v s) (q'.subst v s) (o'.subst v s) :=
    fun _ _ _ v hv _ => by simp only [F, Form.subst, nz7_subst _ v (by omega), tile7_subst _ _ _ v (by omega)]
  have hAll := nat_ind_fn2 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI ?_)
    exact nz7_congr (to900 tb0) (to900v 711) (eqSymm (tile7_elim_zero (tbv 710) (tbv 711) assumeHead)) nz7_nil) (by
    refine impI (impI ?_)
    let IH := Form.all 710 (.all 711 (F (.var 700) (.var 710) (.var 711)))
    let Δ0 := [Tile7 (.var 710) (.succ (.var 700)) (.var 711), Nz7 (.var 710), IH]
    have hE : Prov Δ0 _ := tile7_elim_succ 600 (by decide) (tbv 710) (tbv 700) (tbv 711)
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead) assumeHead
    have hFr : FreshInCtx 600 Δ0 :=
      freshInCtx_cons (tile7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (nz7_not_free (by simp [Term.vars]))
          (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                               rcases hFFV _ _ _ 600 hm.1.1 with h | h | h <;> simp [Term.vars] at h) (freshInCtx_nil _)))
    refine exE 600 hFr (nz7_not_free (by simp [Term.vars])) hE ?_
    let Δ1 := Form.and (Tile7 (.var 710) (.var 700) (.var 600)) (Push7 (.var 710) (.var 600) (.var 711)) :: Δ0
    have hIH : Prov Δ1 (F (.var 700) (.var 710) (.var 600)) :=
      inst_all_fn2 (fun q' o' => F (.var 700) q' o') (fun _ _ => hFB _ _ _)
        (fun z hz => by rcases hFFV _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ v hv s => by rw [hFSub _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
        (tbv 710) (tbv 600) (weakHead (weakHead (weakHead assumeHead)))
    have hNz600 : Prov Δ1 (Nz7 (.var 600)) := impE (impE hIH (weakHead (weakHead assumeHead))) (andEL assumeHead)
    exact push7_nz7 (tbv 710) (tbv 600) (tbv 711) (weakHead (weakHead assumeHead)) hNz600 (andER assumeHead)) hn hq ho
  exact impE (impE hAll hNz) hT

theorem tile7_data7 {Γ : List Form} {q n out : Term}
    (hq : TermBelow 800 q) (hn : TermBelow 800 n) (ho : TermBelow 800 out)
    (hD : Prov Γ (Data7 q)) (hT : Prov Γ (Tile7 q n out)) : Prov Γ (Data7 out) := by
  let F (n' q' o' : Term) : Form := .imp (Data7 q') (.imp (Tile7 q' n' o') (Data7 o'))
  have hFB : ∀ n' q' o', AllBoundIn 800 906 (F n' q' o') := fun _ _ _ =>
    allBoundIn_imp (data7_boundIn _) (allBoundIn_imp (tile7_boundIn _ _ _) (data7_boundIn _))
  have hFFV : ∀ n' q' o' z, z ∈ (F n' q' o').freeVars → z ∈ n'.vars ∨ z ∈ q'.vars ∨ z ∈ o'.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3
    · exact Or.inr (Or.inl (data7_freeVars _ z h1))
    · rcases tile7_freeVars _ _ _ z h2 with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inr (data7_freeVars _ z h3))
  have hFSub : ∀ n' q' o' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n' q' o').subst v s = F (n'.subst v s) (q'.subst v s) (o'.subst v s) :=
    fun _ _ _ v hv _ => by simp only [F, Form.subst, data7_subst _ v (by omega), tile7_subst _ _ _ v (by omega)]
  have hAll := nat_ind_fn2 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI ?_)
    exact data7_congr (to900 tb0) (to900v 711) (eqSymm (tile7_elim_zero (tbv 710) (tbv 711) assumeHead)) data7_nil) (by
    refine impI (impI ?_)
    let IH := Form.all 710 (.all 711 (F (.var 700) (.var 710) (.var 711)))
    let Δ0 := [Tile7 (.var 710) (.succ (.var 700)) (.var 711), Data7 (.var 710), IH]
    have hE : Prov Δ0 _ := tile7_elim_succ 600 (by decide) (tbv 710) (tbv 700) (tbv 711)
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (data7_to_nz7 (tbv 710) (weakHead assumeHead)) assumeHead
    have hFr : FreshInCtx 600 Δ0 :=
      freshInCtx_cons (tile7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (data7_not_free (by simp [Term.vars]))
          (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                               rcases hFFV _ _ _ 600 hm.1.1 with h | h | h <;> simp [Term.vars] at h) (freshInCtx_nil _)))
    refine exE 600 hFr (data7_not_free (by simp [Term.vars])) hE ?_
    let Δ1 := Form.and (Tile7 (.var 710) (.var 700) (.var 600)) (Push7 (.var 710) (.var 600) (.var 711)) :: Δ0
    have hIH : Prov Δ1 (F (.var 700) (.var 710) (.var 600)) :=
      inst_all_fn2 (fun q' o' => F (.var 700) q' o') (fun _ _ => hFB _ _ _)
        (fun z hz => by rcases hFFV _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ v hv s => by rw [hFSub _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
        (tbv 710) (tbv 600) (weakHead (weakHead (weakHead assumeHead)))
    have hD600 : Prov Δ1 (Data7 (.var 600)) := impE (impE hIH (weakHead (weakHead assumeHead))) (andEL assumeHead)
    exact push7_data7 (tbv 710) (tbv 600) (tbv 711) (weakHead (weakHead assumeHead)) hD600 (andER assumeHead)) hn hq ho
  exact impE (impE hAll hD) hT

theorem tile7_len7_ge {Γ : List Form} {q n tq len : Term}
    (hq : TermBelow 800 q) (hn : TermBelow 800 n) (htq : TermBelow 800 tq) (hlen : TermBelow 800 len)
    (hNz : Prov Γ (Nz7 q)) (hne : Prov Γ (.neg (.eq q .zero)))
    (hT : Prov Γ (Tile7 q n tq)) (hL : Prov Γ (Len7 tq len)) :
    Prov Γ (.le n len) := by
  let F (n' q' tq' l' : Term) : Form :=
    .imp (Nz7 q') (.imp (.neg (.eq q' .zero)) (.imp (Tile7 q' n' tq') (.imp (Len7 tq' l') (.le n' l'))))
  have hFB : ∀ n' q' tq' l', AllBoundIn 800 906 (F n' q' tq' l') := fun _ _ _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (tile7_boundIn _ _ _) (allBoundIn_imp (len7_boundIn _ _ ) (allBoundIn_le _ _ _ _))))
  have hFFV : ∀ n' q' tq' l' z, z ∈ (F n' q' tq' l').freeVars → z ∈ n'.vars ∨ z ∈ q'.vars ∨ z ∈ tq'.vars ∨ z ∈ l'.vars :=
    fun _ _ _ _ z hz => by
      simp only [F, Form.le, Form.freeVars, List.mem_append] at hz
      rcases hz with h1 | h2 | h3 | h4 | h5
      · exact Or.inr (Or.inl (nz7_freeVars _ z h1))
      · rcases h2 with h2a | h2b; exact Or.inr (Or.inl h2a); simp [Term.vars] at h2b
      · rcases tile7_freeVars _ _ _ z h3 with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr (Or.inl h))
      · rcases len7_freeVars _ _ z h4 with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
      · rcases h5 with h5a | h5b; exact Or.inl h5a; exact Or.inr (Or.inr (Or.inr h5b))
  have hFSub : ∀ n' q' tq' l' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F n' q' tq' l').subst v s = F (n'.subst v s) (q'.subst v s) (tq'.subst v s) (l'.subst v s) :=
    fun _ _ _ _ v hv _ => by
      simp only [F, Form.le, Form.subst, nz7_subst _ v (by omega), tile7_subst _ _ _ v (by omega), len7_subst _ _ v (by omega), Term.subst]
  have hAll := nat_ind_fn3 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI (impI (impI (zeroLe (.var 712)))))) (by
    refine impI (impI (impI (impI ?_)))
    let IH := Form.all 710 (.all 711 (.all 712 (F (.var 700) (.var 710) (.var 711) (.var 712))))
    let Δ0 := [Len7 (.var 711) (.var 712), Tile7 (.var 710) (.succ (.var 700)) (.var 711), .neg (.eq (.var 710) .zero), Nz7 (.var 710), IH]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (len7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (tile7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])))
            (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
              (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                   rcases hFFV _ _ _ _ u hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)))))
    have hG : ∀ u, u < 700 → u ∉ (Form.le (.succ (.var 700)) (.var 712)).freeVars := fun u hu =>
      not_mem_freeVars_lt (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    have hE : Prov Δ0 _ := tile7_elim_succ 600 (by decide) (tbv 710) (tbv 700) (tbv 711)
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead (weakHead (weakHead assumeHead))) (weakHead assumeHead)
    refine exE 600 (hFr 600 (by omega)) (hG 600 (by omega)) hE ?_
    let Δ1 := Form.and (Tile7 (.var 710) (.var 700) (.var 600)) (Push7 (.var 710) (.var 600) (.var 711)) :: Δ0
    have hFr1 : ∀ u, 601 ≤ u → u ≤ 602 → FreshInCtx u Δ1 := fun u _ _ =>
      freshInCtx_cons (not_mem_freeVars_and (tile7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFr u (by omega))
    have hNz1 : Prov Δ1 (Nz7 (.var 710)) := weakHead (weakHead (weakHead (weakHead assumeHead)))
    have hLq : Prov Δ1 _ := len7_total 601 (by decide) (tbv 710) (by simp [Term.vars]) hNz1
    refine exE 601 (hFr1 601 (by omega) (by omega)) (hG 601 (by omega)) hLq ?_
    let Δ2 := Len7 (.var 710) (.var 601) :: Δ1
    have hNz600 : Prov Δ2 (Nz7 (.var 600)) :=
      tile7_nz7 (tbv 710) (tbv 700) (tbv 600) (weakHead hNz1) (andEL (weakHead assumeHead))
    have hLr : Prov Δ2 _ := len7_total 602 (by decide) (tbv 600) (by simp [Term.vars]) hNz600
    refine exE 602 (freshInCtx_cons (len7_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFr1 602 (by omega) (by omega))) (hG 602 (by omega)) hLr ?_
    let Δ3 := Len7 (.var 600) (.var 602) :: Δ2
    have hNz3 : Prov Δ3 (Nz7 (.var 710)) := weakHead (weakHead hNz1)
    have hLadd : Prov Δ3 (Len7 (.var 711) (.add (.var 601) (.var 602))) :=
      len7_push7 (tbv 710) (tbv 600) (tbv 711) (tbv 601) (tbv 602) hNz3 (andER (weakHead (weakHead assumeHead))) (weakHead assumeHead) assumeHead
    have hNz711 : Prov Δ3 (Nz7 (.var 711)) :=
      push7_nz7 (tbv 710) (tbv 600) (tbv 711) hNz3 (weakHead hNz600) (andER (weakHead (weakHead assumeHead)))
    have hEqL : Prov Δ3 (.eq (.add (.var 601) (.var 602)) (.var 712)) :=
      len7_unique (tbv 711) (termBelow_add (tbv 601) (tbv 602)) (tbv 712) hNz711 hLadd (weakHead (weakHead (weakHead assumeHead)))
    have hPosQ : Prov Δ3 (.lt .zero (.var 601)) :=
      len7_pos_of_ne_zero (tbv 710) (tbv 601) hNz3 (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (weakHead assumeHead)
    have hIH : Prov Δ3 (F (.var 700) (.var 710) (.var 600) (.var 602)) :=
      inst_all_fn3 (fun q' tq' l' => F (.var 700) q' tq' l') (fun _ _ _ => hFB _ _ _ _)
        (fun z hz => by rcases hFFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ _ v hv s => by rw [hFSub _ _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
        (tbv 710) (tbv 600) (tbv 602) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
    have hLeIH : Prov Δ3 (.le (.var 700) (.var 602)) :=
      impE (impE (impE (impE hIH hNz3) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        (andEL (weakHead (weakHead assumeHead)))) assumeHead
    -- `1 ≤ 601` and `700 ≤ 602` → `succ 700 ≤ 601 + 602 = 712`
    have h1Le : Prov Δ3 (.le (.succ .zero) (.var 601)) := succLeOfLt hPosQ
    have hSumLe : Prov Δ3 (.le (.add (.succ .zero) (.var 700)) (.add (.var 601) (.var 602))) :=
      leTransCtx (addLeAddR (.var 700) h1Le) (addLeAddL (.var 601) hLeIH)
    have hEqS : Prov Δ3 (.eq (.add (.succ .zero) (.var 700)) (.succ (.var 700))) :=
      eqTrans (succAdd .zero (.var 700)) (congrSucc (zeroAdd (.var 700)))
    exact leRwR (.succ (.var 700)) hEqL (leRwL (.add (.var 601) (.var 602)) hEqS hSumLe)) hn hq htq hlen
  exact impE (impE (impE (impE hAll hNz) hne) hT) hL

/-- Queue rotation identity for `Tile7`: `t ++ tile (d :: t) n = tile (t ++ [d]) n ++ t`. -/
theorem tile7_rotate {Γ : List Form} {d t n qrot a b lhs rhs : Term}
    (hd : TermBelow 800 d) (ht : TermBelow 800 t) (hn : TermBelow 800 n)
    (hqr : TermBelow 800 qrot) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hl : TermBelow 800 lhs) (hr : TermBelow 800 rhs)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix)) (hNz : Prov Γ (Nz7 t))
    (hRot : Prov Γ (Push7 t (push7T d .zero) qrot))
    (hTa : Prov Γ (Tile7 (push7T d t) n a)) (hTb : Prov Γ (Tile7 qrot n b))
    (hL : Prov Γ (Push7 t a lhs)) (hR : Prov Γ (Push7 b t rhs)) :
    Prov Γ (.eq lhs rhs) := by
  let F (n' d' t' : Term) : Form :=
    .imp (.lt .zero d') (.imp (.lt d' radix) (.imp (Nz7 t')
      (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (Push7 t' (push7T d' .zero) (.var hv0))
        (.and (Tile7 (push7T d' t') n' (.var hv1))
        (.and (Tile7 (.var hv0) n' (.var hv2))
        (.and (Push7 t' (.var hv1) (.var hv3))
              (Push7 (.var hv2) t' (.var hv3))))))))))))
  have hFB : ∀ n' d' t', AllBoundIn 800 906 (F n' d' t') := fun _ _ _ =>
    allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (nz7_boundIn _)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (push7_boundIn _ _ _) (allBoundIn_and (tile7_boundIn _ _ _)
          (allBoundIn_and (tile7_boundIn _ _ _) (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _)))))))))))
  have hFFV : ∀ n' d' t' z, z ∈ (F n' d' t').freeVars → z ∈ n'.vars ∨ z ∈ d'.vars ∨ z ∈ t'.vars := fun _ _ _ z hz => by
    simp only [F, Form.ex, Form.and, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h1 | h2 | h3 | ⟨⟨⟨⟨h6, hn3⟩, hn2⟩, hn1⟩, hn0⟩
    · rcases h1 with h1a | h1b; simp [Term.vars] at h1a; exact Or.inr (Or.inl h1b)
    · rcases h2 with h2a | h2b; exact Or.inr (Or.inl h2a); rw [radix, term_vars_num] at h2b; exact nomatch h2b
    · exact Or.inr (Or.inr (nz7_freeVars _ z h3))
    · rcases h6 with ha | hb | hc | hd' | he
      · rcases push7_freeVars _ _ _ z ha with h | h | h
        · exact Or.inr (Or.inr h)
        · simp [push7T, radix, Term.vars, term_vars_num] at h; exact Or.inr (Or.inl h)
        · simp [Term.vars] at h; omega
      · rcases tile7_freeVars _ _ _ z hb with h | h | h
        · simp only [push7T, radix, Term.vars, term_vars_num, List.mem_append, List.not_mem_nil, false_or] at h
          rcases h with h' | h'; exact Or.inr (Or.inl h'); exact Or.inr (Or.inr h')
        · exact Or.inl h
        · simp [Term.vars] at h; omega
      · rcases tile7_freeVars _ _ _ z hc with h | h | h
        · simp [Term.vars] at h; omega
        · exact Or.inl h
        · simp [Term.vars] at h; omega
      · rcases push7_freeVars _ _ _ z hd' with h | h | h
        · exact Or.inr (Or.inr h)
        · simp [Term.vars] at h; omega
        · simp [Term.vars] at h; omega
      · rcases push7_freeVars _ _ _ z he with h | h | h
        · simp [Term.vars] at h; omega
        · exact Or.inr (Or.inr h)
        · simp [Term.vars] at h; omega
  have hFSub : ∀ n' d' t' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n' d' t').subst v s = F (n'.subst v s) (d'.subst v s) (t'.subst v s) :=
    fun _ _ _ v hv _ => by
      simp only [F, Form.ex, Form.and, Form.subst, show hv0 ≠ v by omega, show hv1 ≠ v by omega, show hv2 ≠ v by omega, show hv3 ≠ v by omega, ↓reduceIte,
        radix, term_subst_num, push7T_subst, nz7_subst _ v (by omega), push7_subst_form _ _ _ v (by omega),
        tile7_subst _ _ _ v (by omega), Term.subst]
  -- Prove the existential witness by `nat_ind_fn2`, then close with `close_inst7` + uniqueness!
  have hEx0 : Prov Γ (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
      (.and (Push7 t (push7T d .zero) (.var hv0))
      (.and (Tile7 (push7T d t) n (.var hv1))
      (.and (Tile7 (.var hv0) n (.var hv2))
      (.and (Push7 t (.var hv1) (.var hv3))
            (Push7 (.var hv2) t (.var hv3)))))))))) :=
    impE (impE (impE (nat_ind_fn2 (Γ := Γ) F hFB hFFV hFSub (by
      refine impI (impI (impI ?_))
      let Δ0 := [Nz7 (.var 711), .lt (.var 710) radix, .lt .zero (.var 710)]
      have hExQr : Prov Δ0 _ := push7_total 600 (by decide) (tbv 711) (termBelow_push7T (tbv 710) tb0)
        ⟨by simp [Term.vars], not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])⟩ assumeHead
      have hFr600 : FreshInCtx 600 Δ0 :=
        freshInCtx_cons (nz7_not_free (by simp [Term.vars]))
          (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by rw [radix, term_vars_num]; simp))
            (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _)))
      have hG : 600 ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (Push7 (.var 711) (push7T (.var 710) .zero) (.var hv0))
          (.and (Tile7 (push7T (.var 710) (.var 711)) .zero (.var hv1))
          (.and (Tile7 (.var hv0) .zero (.var hv2))
          (.and (Push7 (.var 711) (.var hv1) (.var hv3)) (Push7 (.var hv2) (.var 711) (.var hv3)))))))))).freeVars := by
        intro hm; rcases hFFV .zero (.var 710) (.var 711) 600 (by simp only [F, Form.freeVars, List.mem_append]; exact Or.inr (Or.inr (Or.inr hm))) with h | h | h <;> simp [Term.vars] at h
      refine exE 600 hFr600 hG hExQr ?_
      refine exI_below hv0 (.var 600) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (push7_boundIn _ _ _) (allBoundIn_and (tile7_boundIn _ _ _) (allBoundIn_and (tile7_boundIn _ _ _)
          (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _)))))))) (tbv 600) ?_
      simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, show hv3 ≠ hv0 by decide, ↓reduceIte,
        push7T_subst, push7_subst_form _ _ _ hv0 (Or.inl (by decide)), tile7_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst,
        show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide]
      refine exI_below hv1 .zero _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (push7_boundIn _ _ _) (allBoundIn_and (tile7_boundIn _ _ _) (allBoundIn_and (tile7_boundIn _ _ _)
          (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _))))))) tb0 ?_
      simp only [Form.subst, show hv2 ≠ hv1 by decide, show hv3 ≠ hv1 by decide, ↓reduceIte,
        push7T_subst, push7_subst_form _ _ _ hv1 (Or.inl (by decide)), tile7_subst _ _ _ hv1 (Or.inl (by decide)), Term.subst,
        show (710 : Nat) ≠ hv1 by decide, show (711 : Nat) ≠ hv1 by decide, show (600 : Nat) ≠ hv1 by decide]
      refine exI_below hv2 .zero _ (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (push7_boundIn _ _ _) (allBoundIn_and (tile7_boundIn _ _ _) (allBoundIn_and (tile7_boundIn _ _ _)
          (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _)))))) tb0 ?_
      simp only [Form.subst, show hv3 ≠ hv2 by decide, ↓reduceIte,
        push7T_subst, push7_subst_form _ _ _ hv2 (Or.inl (by decide)), tile7_subst _ _ _ hv2 (Or.inl (by decide)), Term.subst,
        show (710 : Nat) ≠ hv2 by decide, show (711 : Nat) ≠ hv2 by decide, show (600 : Nat) ≠ hv2 by decide]
      refine exI_below hv3 (.var 711) _
        (allBoundIn_and (push7_boundIn _ _ _) (allBoundIn_and (tile7_boundIn _ _ _) (allBoundIn_and (tile7_boundIn _ _ _)
          (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _))))) (tbv 711) ?_
      simp only [Form.subst, push7T_subst, push7_subst_form _ _ _ hv3 (Or.inl (by decide)), tile7_subst _ _ _ hv3 (Or.inl (by decide)),
        Term.subst, show (710 : Nat) ≠ hv3 by decide, show (711 : Nat) ≠ hv3 by decide, show (600 : Nat) ≠ hv3 by decide, ↓reduceIte]
      exact andI assumeHead (andI (tile7_zero (termBelow_push7T (tbv 710) (tbv 711)))
        (andI (tile7_zero (tbv 600)) (andI (push7_zero_right (tbv 711) (weakHead assumeHead)) (push7_nil (tbv 711)))))) (by
      refine impI (impI (impI ?_))
      let IH := Form.all 710 (.all 711 (F (.var 700) (.var 710) (.var 711)))
      let Δ0 := [Nz7 (.var 711), .lt (.var 710) radix, .lt .zero (.var 710), IH]
      have hIH : Prov Δ0 (F (.var 700) (.var 710) (.var 711)) :=
        inst_all_fn2 (fun d' t' => F (.var 700) d' t') (fun _ _ => hFB _ _ _)
          (fun z hz => by rcases hFFV _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ v hv s => by rw [hFSub _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
          (tbv 710) (tbv 711) (weakHead (weakHead (weakHead assumeHead)))
      have hExI : Prov Δ0 _ := impE (impE (impE hIH (weakHead (weakHead assumeHead))) (weakHead assumeHead)) assumeHead
      have hFr : ∀ u, (u < 700) ∨ (800 ≤ u ∧ u ≤ 803) → FreshInCtx u Δ0 := fun u hu =>
        freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp))
            (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
              (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                   rcases hFFV _ _ _ u hm.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _))))
      have hG : ∀ u, (u < 700) ∨ (800 ≤ u ∧ u ≤ 803) →
          u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
            (.and (Push7 (.var 711) (push7T (.var 710) .zero) (.var hv0))
            (.and (Tile7 (push7T (.var 710) (.var 711)) (.succ (.var 700)) (.var hv1))
            (.and (Tile7 (.var hv0) (.succ (.var 700)) (.var hv2))
            (.and (Push7 (.var 711) (.var hv1) (.var hv3)) (Push7 (.var hv2) (.var 711) (.var hv3)))))))))).freeVars := fun u hu hm => by
        rcases hFFV (.succ (.var 700)) (.var 710) (.var 711) u
          (by simp only [F, Form.freeVars, List.mem_append]; exact Or.inr (Or.inr (Or.inr hm))) with h | h | h <;> simp [Term.vars] at h <;> omega
      refine exE4 hv0 hv1 hv2 hv3 (hFr hv0 (Or.inr ⟨by omega, by omega⟩)) (hFr hv1 (Or.inr ⟨by omega, by omega⟩))
        (hFr hv2 (Or.inr ⟨by omega, by omega⟩)) (hFr hv3 (Or.inr ⟨by omega, by omega⟩))
        (hG hv0 (Or.inr ⟨by omega, by omega⟩)) (hG hv1 (Or.inr ⟨by omega, by omega⟩))
        (hG hv2 (Or.inr ⟨by omega, by omega⟩)) (hG hv3 (Or.inr ⟨by omega, by omega⟩)) hExI ?_
      let bIH := Form.and (Push7 (.var 711) (push7T (.var 710) .zero) (.var hv0))
        (.and (Tile7 (push7T (.var 710) (.var 711)) (.var 700) (.var hv1))
        (.and (Tile7 (.var hv0) (.var 700) (.var hv2))
        (.and (Push7 (.var 711) (.var hv1) (.var hv3)) (Push7 (.var hv2) (.var 711) (.var hv3)))))
      let Δ1 := bIH :: Δ0
      have hFr1 : ∀ u, 600 ≤ u → u ≤ 606 → FreshInCtx u Δ1 := fun u _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (tile7_not_free (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (not_mem_freeVars_and (tile7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (not_mem_freeVars_and (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))
          (hFr u (Or.inl (by omega)))
      refine exE 600 (hFr1 600 (by omega) (by omega)) (hG 600 (Or.inl (by omega))) (ex_eq_var 600 (.var hv0) (by simp [Term.vars])) ?_
      refine exE 601 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr1 601 (by omega) (by omega)))
        (hG 601 (Or.inl (by omega))) (ex_eq_var 601 (.var hv1) (by simp [Term.vars])) ?_
      refine exE 602 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr1 602 (by omega) (by omega))))
        (hG 602 (Or.inl (by omega))) (ex_eq_var 602 (.var hv2) (by simp [Term.vars])) ?_
      refine exE 603 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr1 603 (by omega) (by omega)))))
        (hG 603 (Or.inl (by omega))) (ex_eq_var 603 (.var hv3) (by simp [Term.vars])) ?_
      let Δ2 := Form.eq (.var 603) (.var hv3) :: Form.eq (.var 602) (.var hv2) :: Form.eq (.var 601) (.var hv1) :: Form.eq (.var 600) (.var hv0) :: Δ1
      have hFr2 : ∀ u, 604 ≤ u → u ≤ 605 → FreshInCtx u Δ2 := fun u _ _ =>
        freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr1 u (by omega) (by omega)))))
      -- 600 = qrot, 601 = a, 602 = b, 603 = m (`t++a = m = b++t`)
      have hB : Prov Δ2 bIH := weakHead (weakHead (weakHead (weakHead assumeHead)))
      have hNzT : Prov Δ2 (Nz7 (.var 711)) := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hLtD : Prov Δ2 (.lt (.var 710) radix) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      have hPosD : Prov Δ2 (.lt .zero (.var 710)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      have hRot0 : Prov Δ2 (Push7 (.var 711) (push7T (.var 710) .zero) (.var 600)) :=
        push7_form_congr (to900v 711) (to900 (termBelow_push7T (tbv 710) tb0)) (to900v hv0)
          (to900v 711) (to900 (termBelow_push7T (tbv 710) tb0)) (to900v 600)
          (eqRefl _) (eqRefl _) (eqSymm (weakHead (weakHead (weakHead assumeHead)))) (andEL hB)
      have hTa0 : Prov Δ2 (Tile7 (push7T (.var 710) (.var 711)) (.var 700) (.var 601)) :=
        tile7_congr (to900 (termBelow_push7T (tbv 710) (tbv 711))) (to900v 700) (to900v hv1)
          (to900 (termBelow_push7T (tbv 710) (tbv 711))) (to900v 700) (to900v 601)
          (eqRefl _) (eqRefl _) (eqSymm (weakHead (weakHead assumeHead))) (andEL (andER hB))
      have hTb0 : Prov Δ2 (Tile7 (.var 600) (.var 700) (.var 602)) :=
        tile7_congr (to900v hv0) (to900v 700) (to900v hv2) (to900v 600) (to900v 700) (to900v 602)
          (eqSymm (weakHead (weakHead (weakHead assumeHead)))) (eqRefl _) (eqSymm (weakHead assumeHead)) (andEL (andER (andER hB)))
      have hL0 : Prov Δ2 (Push7 (.var 711) (.var 601) (.var 603)) :=
        push7_form_congr (to900v 711) (to900v hv1) (to900v hv3) (to900v 711) (to900v 601) (to900v 603)
          (eqRefl _) (eqSymm (weakHead (weakHead assumeHead))) (eqSymm assumeHead) (andEL (andER (andER (andER hB))))
      have hR0 : Prov Δ2 (Push7 (.var 602) (.var 711) (.var 603)) :=
        push7_form_congr (to900v hv2) (to900v 711) (to900v hv3) (to900v 602) (to900v 711) (to900v 603)
          (eqSymm (weakHead assumeHead)) (eqRefl _) (eqSymm assumeHead) (andER (andER (andER (andER hB))))
      have hNzQr : Prov Δ2 (Nz7 (.var 600)) :=
        push7_nz7 (tbv 711) (termBelow_push7T (tbv 710) tb0) (tbv 600) hNzT (nz7_cons (tbv 710) tb0 hPosD hLtD nz7_nil) hRot0
      -- `a' = push7T d 603`, `b' = 604 = Push7 600 602`, `m' = 605 = Push7 600 603`
      refine exE 604 (hFr2 604 (by omega) (by omega)) (hG 604 (Or.inl (by omega)))
        (push7_total 604 (by decide) (tbv 600) (tbv 602) ⟨by simp [Term.vars], by simp [Term.vars]⟩ hNzQr) ?_
      let Δ3 := Push7 (.var 600) (.var 602) (.var 604) :: Δ2
      refine exE 605 (freshInCtx_cons (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (hFr2 605 (by omega) (by omega)))
        (hG 605 (Or.inl (by omega))) (push7_total 605 (by decide) (tbv 600) (tbv 603) ⟨by simp [Term.vars], by simp [Term.vars]⟩ (weakHead hNzQr)) ?_
      let Δ4 := Push7 (.var 600) (.var 603) (.var 605) :: Δ3
      have hNzDT : Prov Δ4 (Nz7 (push7T (.var 710) (.var 711))) :=
        nz7_cons (tbv 710) (tbv 711) (weakHead (weakHead hPosD)) (weakHead (weakHead hLtD)) (weakHead (weakHead hNzT))
      have hTaS : Prov Δ4 (Tile7 (push7T (.var 710) (.var 711)) (.succ (.var 700)) (push7T (.var 710) (.var 603))) :=
        tile7_succ (termBelow_push7T (tbv 710) (tbv 711)) (tbv 700) (tbv 601) (termBelow_push7T (tbv 710) (tbv 603))
          hNzDT (weakHead (weakHead hTa0))
          (push7_cons (tbv 710) (tbv 711) (tbv 601) (tbv 603) (weakHead (weakHead hPosD)) (weakHead (weakHead hLtD)) (weakHead (weakHead hL0)))
      have hTbS : Prov Δ4 (Tile7 (.var 600) (.succ (.var 700)) (.var 604)) :=
        tile7_succ (tbv 600) (tbv 700) (tbv 602) (tbv 604) (weakHead (weakHead hNzQr)) (weakHead (weakHead hTb0)) (weakHead assumeHead)
      have hLS : Prov Δ4 (Push7 (.var 711) (push7T (.var 710) (.var 603)) (.var 605)) :=
        push7_assoc_rev (tbv 711) (termBelow_push7T (tbv 710) tb0) (tbv 603) (tbv 600) (termBelow_push7T (tbv 710) (tbv 603)) (tbv 605)
          (weakHead (weakHead hNzT)) (nz7_cons (tbv 710) tb0 (weakHead (weakHead hPosD)) (weakHead (weakHead hLtD)) nz7_nil)
          (weakHead (weakHead hRot0))
          (push7_cons (tbv 710) tb0 (tbv 603) (tbv 603) (weakHead (weakHead hPosD)) (weakHead (weakHead hLtD)) (push7_nil (tbv 603)))
          assumeHead
      have hRS : Prov Δ4 (Push7 (.var 604) (.var 711) (.var 605)) :=
        push7_assoc (tbv 600) (tbv 602) (tbv 711) (tbv 604) (tbv 603) (tbv 605)
          (weakHead (weakHead hNzQr)) (weakHead assumeHead) (weakHead (weakHead hR0)) assumeHead
      refine exI_below hv0 (.var 600) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (push7_boundIn _ _ _) (allBoundIn_and (tile7_boundIn _ _ _) (allBoundIn_and (tile7_boundIn _ _ _)
          (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _)))))))) (tbv 600) ?_
      simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, show hv3 ≠ hv0 by decide, ↓reduceIte,
        push7T_subst, push7_subst_form _ _ _ hv0 (Or.inl (by decide)), tile7_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst,
        show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide]
      refine exI_below hv1 (push7T (.var 710) (.var 603)) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (push7_boundIn _ _ _) (allBoundIn_and (tile7_boundIn _ _ _) (allBoundIn_and (tile7_boundIn _ _ _)
          (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _))))))) (termBelow_push7T (tbv 710) (tbv 603)) ?_
      simp only [Form.subst, show hv2 ≠ hv1 by decide, show hv3 ≠ hv1 by decide, ↓reduceIte,
        push7T_subst, push7_subst_form _ _ _ hv1 (Or.inl (by decide)), tile7_subst _ _ _ hv1 (Or.inl (by decide)), Term.subst,
        show (700 : Nat) ≠ hv1 by decide, show (710 : Nat) ≠ hv1 by decide, show (711 : Nat) ≠ hv1 by decide, show (600 : Nat) ≠ hv1 by decide]
      refine exI_below hv2 (.var 604) _ (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (push7_boundIn _ _ _) (allBoundIn_and (tile7_boundIn _ _ _) (allBoundIn_and (tile7_boundIn _ _ _)
          (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _)))))) (tbv 604) ?_
      simp only [Form.subst, show hv3 ≠ hv2 by decide, ↓reduceIte,
        push7T_subst, push7_subst_form _ _ _ hv2 (Or.inl (by decide)), tile7_subst _ _ _ hv2 (Or.inl (by decide)), Term.subst,
        show (700 : Nat) ≠ hv2 by decide, show (710 : Nat) ≠ hv2 by decide, show (711 : Nat) ≠ hv2 by decide,
        show (600 : Nat) ≠ hv2 by decide, show (603 : Nat) ≠ hv2 by decide]
      refine exI_below hv3 (.var 605) _
        (allBoundIn_and (push7_boundIn _ _ _) (allBoundIn_and (tile7_boundIn _ _ _) (allBoundIn_and (tile7_boundIn _ _ _)
          (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _))))) (tbv 605) ?_
      simp only [Form.subst, push7T_subst, push7_subst_form _ _ _ hv3 (Or.inl (by decide)), tile7_subst _ _ _ hv3 (Or.inl (by decide)),
        Term.subst, show (700 : Nat) ≠ hv3 by decide, show (710 : Nat) ≠ hv3 by decide, show (711 : Nat) ≠ hv3 by decide,
        show (600 : Nat) ≠ hv3 by decide, show (603 : Nat) ≠ hv3 by decide, show (604 : Nat) ≠ hv3 by decide, ↓reduceIte]
      exact andI (weakHead (weakHead hRot0)) (andI hTaS (andI hTbS (andI hLS hRS)))) hn hd ht) hpos) hlt) hNz
  -- Equate witnesses using `close_inst7` (`d=700, t=701, n=702, qrot=703, a=704, b=705, pair(lhs,rhs)=...`)
  -- Actually `hEx0` already matches `d, t, n`: unpack via `close_inst7` on `(d, t, n, qrot, a, b, lhs)` and `∀ hv0` for `rhs`!
  have hFinal : Prov Γ (.imp (.lt .zero d) (.imp (.lt d radix) (.imp (Nz7 t) (.imp (Push7 t (push7T d .zero) qrot)
      (.imp (Tile7 (push7T d t) n a) (.imp (Tile7 qrot n b) (.imp (Push7 t a lhs)
        (.all hv4 (.imp (Push7 b t (.var hv4)) (.imp (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (Push7 t (push7T d .zero) (.var hv0))
          (.and (Tile7 (push7T d t) n (.var hv1))
          (.and (Tile7 (.var hv0) n (.var hv2))
          (.and (Push7 t (.var hv1) (.var hv3)) (Push7 (.var hv2) t (.var hv3)))))))))) (.eq lhs (.var hv4)))))))))))) := by
    refine close_inst7 (Γ := Γ)
      (fun d' t' n' qr' a' b' l' => .imp (.lt .zero d') (.imp (.lt d' radix) (.imp (Nz7 t') (.imp (Push7 t' (push7T d' .zero) qr')
        (.imp (Tile7 (push7T d' t') n' a') (.imp (Tile7 qr' n' b') (.imp (Push7 t' a' l')
          (.all hv4 (.imp (Push7 b' t' (.var hv4)) (.imp (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
            (.and (Push7 t' (push7T d' .zero) (.var hv0))
            (.and (Tile7 (push7T d' t') n' (.var hv1))
            (.and (Tile7 (.var hv0) n' (.var hv2))
            (.and (Push7 t' (.var hv1) (.var hv3)) (Push7 (.var hv2) t' (.var hv3)))))))))) (.eq l' (.var hv4))))))))))))
      (fun _ _ _ _ _ _ _ => allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (nz7_boundIn _)
        (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (tile7_boundIn _ _ _) (allBoundIn_imp (tile7_boundIn _ _ _)
          (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (push7_boundIn _ _ _)
            (allBoundIn_imp (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
              (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (push7_boundIn _ _ _) (allBoundIn_and (tile7_boundIn _ _ _)
                (allBoundIn_and (tile7_boundIn _ _ _) (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _)))))))))
              (allBoundIn_eq _ _ _ _)))))))))))
      (fun _ _ _ _ _ _ _ v hv s => by
        simp only [Form.ex, Form.and, Form.subst, show hv4 ≠ v by omega, show hv0 ≠ v by omega, show hv1 ≠ v by omega,
          show hv2 ≠ v by omega, show hv3 ≠ v by omega, ↓reduceIte, radix, term_subst_num, push7T_subst,
          nz7_subst _ v (by omega), push7_subst_form _ _ _ v (by omega), tile7_subst _ _ _ v (by omega), Term.subst])
      hd ht hn hqr ha hb hl ?_
    refine impI (impI (impI (impI (impI (impI (impI (allI hv4 (freshInCtx_cons (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (tile7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (tile7_not_free (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (push7_not_free (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
            (freshInCtx_cons (nz7_not_free (by simp [Term.vars]))
              (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by rw [radix, term_vars_num]; simp))
                (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _)))))))) (impI (impI ?_)))))))))
    let exW := Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
      (.and (Push7 (.var 701) (push7T (.var 700) .zero) (.var hv0))
      (.and (Tile7 (push7T (.var 700) (.var 701)) (.var 702) (.var hv1))
      (.and (Tile7 (.var hv0) (.var 702) (.var hv2))
      (.and (Push7 (.var 701) (.var hv1) (.var hv3)) (Push7 (.var hv2) (.var 701) (.var hv3)))))))))
    let Δ := [exW, Push7 (.var 705) (.var 701) (.var hv4), Push7 (.var 701) (.var 704) (.var 706),
      Tile7 (.var 703) (.var 702) (.var 705), Tile7 (push7T (.var 700) (.var 701)) (.var 702) (.var 704),
      Push7 (.var 701) (push7T (.var 700) .zero) (.var 703), Nz7 (.var 701), .lt (.var 700) radix, .lt .zero (.var 700)]
    have hFr : ∀ u, (600 ≤ u ∧ u ≤ 605) ∨ (800 ≤ u ∧ u ≤ 803) → FreshInCtx u Δ := fun u hu =>
      freshInCtx_cons (by intro hm; rcases hFFV (.var 702) (.var 700) (.var 701) u
                            (by simp only [F, Form.freeVars, List.mem_append]; exact Or.inr (Or.inr (Or.inr hm))) with h | h | h <;> simp [Term.vars] at h <;> omega)
        (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (tile7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (freshInCtx_cons (tile7_not_free (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
                  (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
                    (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp))
                      (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))))))
    have hG : ∀ u, (600 ≤ u ∧ u ≤ 605) ∨ (800 ≤ u ∧ u ≤ 803) → u ∉ (Form.eq (.var 706) (.var hv4)).freeVars := fun u hu =>
      not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE4 hv0 hv1 hv2 hv3 (hFr hv0 (Or.inr ⟨by omega, by omega⟩)) (hFr hv1 (Or.inr ⟨by omega, by omega⟩))
      (hFr hv2 (Or.inr ⟨by omega, by omega⟩)) (hFr hv3 (Or.inr ⟨by omega, by omega⟩))
      (hG hv0 (Or.inr ⟨by omega, by omega⟩)) (hG hv1 (Or.inr ⟨by omega, by omega⟩))
      (hG hv2 (Or.inr ⟨by omega, by omega⟩)) (hG hv3 (Or.inr ⟨by omega, by omega⟩)) assumeHead ?_
    let bW := Form.and (Push7 (.var 701) (push7T (.var 700) .zero) (.var hv0))
      (.and (Tile7 (push7T (.var 700) (.var 701)) (.var 702) (.var hv1))
      (.and (Tile7 (.var hv0) (.var 702) (.var hv2))
      (.and (Push7 (.var 701) (.var hv1) (.var hv3)) (Push7 (.var hv2) (.var 701) (.var hv3)))))
    let Δ1 := bW :: Δ
    have hFr1 : ∀ u, 600 ≤ u → u ≤ 604 → FreshInCtx u Δ1 := fun u _ _ =>
      freshInCtx_cons (not_mem_freeVars_and (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (tile7_not_free (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (tile7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (not_mem_freeVars_and (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))
        (hFr u (Or.inl ⟨by omega, by omega⟩))
    refine exE 600 (hFr1 600 (by omega) (by omega)) (hG 600 (Or.inl ⟨by omega, by omega⟩)) (ex_eq_var 600 (.var hv0) (by simp [Term.vars])) ?_
    refine exE 601 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr1 601 (by omega) (by omega)))
      (hG 601 (Or.inl ⟨by omega, by omega⟩)) (ex_eq_var 601 (.var hv1) (by simp [Term.vars])) ?_
    refine exE 602 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr1 602 (by omega) (by omega))))
      (hG 602 (Or.inl ⟨by omega, by omega⟩)) (ex_eq_var 602 (.var hv2) (by simp [Term.vars])) ?_
    refine exE 603 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr1 603 (by omega) (by omega)))))
      (hG 603 (Or.inl ⟨by omega, by omega⟩)) (ex_eq_var 603 (.var hv3) (by simp [Term.vars])) ?_
    refine exE 604 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr1 604 (by omega) (by omega))))))
      (hG 604 (Or.inl ⟨by omega, by omega⟩)) (ex_eq_var 604 (.var hv4) (by simp [Term.vars])) ?_
    let Δ2 := Form.eq (.var 604) (.var hv4) :: Form.eq (.var 603) (.var hv3) :: Form.eq (.var 602) (.var hv2) ::
      Form.eq (.var 601) (.var hv1) :: Form.eq (.var 600) (.var hv0) :: Δ1
    have hW : Prov Δ2 bW := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
    have hRorig : Prov Δ2 (Push7 (.var 705) (.var 701) (.var 604)) :=
      push7_form_congr (to900v 705) (to900v 701) (to900v hv4) (to900v 705) (to900v 701) (to900v 604)
        (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
    have hLorig : Prov Δ2 (Push7 (.var 701) (.var 704) (.var 706)) :=
      weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
    have hTbOrig : Prov Δ2 (Tile7 (.var 703) (.var 702) (.var 705)) :=
      weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
    have hTaOrig : Prov Δ2 (Tile7 (push7T (.var 700) (.var 701)) (.var 702) (.var 704)) :=
      weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
    have hRotOrig : Prov Δ2 (Push7 (.var 701) (push7T (.var 700) .zero) (.var 703)) :=
      weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
    have hNzT : Prov Δ2 (Nz7 (.var 701)) :=
      weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
    have hLtD : Prov Δ2 (.lt (.var 700) radix) :=
      weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
    have hPosD : Prov Δ2 (.lt .zero (.var 700)) :=
      weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))))
    have hRot6 : Prov Δ2 (Push7 (.var 701) (push7T (.var 700) .zero) (.var 600)) :=
      push7_form_congr (to900v 701) (to900 (termBelow_push7T (tbv 700) tb0)) (to900v hv0)
        (to900v 701) (to900 (termBelow_push7T (tbv 700) tb0)) (to900v 600)
        (eqRefl _) (eqRefl _) (eqSymm (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andEL hW)
    have hTa6 : Prov Δ2 (Tile7 (push7T (.var 700) (.var 701)) (.var 702) (.var 601)) :=
      tile7_congr (to900 (termBelow_push7T (tbv 700) (tbv 701))) (to900v 702) (to900v hv1)
        (to900 (termBelow_push7T (tbv 700) (tbv 701))) (to900v 702) (to900v 601)
        (eqRefl _) (eqRefl _) (eqSymm (weakHead (weakHead (weakHead assumeHead)))) (andEL (andER hW))
    have hTb6 : Prov Δ2 (Tile7 (.var 600) (.var 702) (.var 602)) :=
      tile7_congr (to900v hv0) (to900v 702) (to900v hv2) (to900v 600) (to900v 702) (to900v 602)
        (eqSymm (weakHead (weakHead (weakHead (weakHead assumeHead))))) (eqRefl _) (eqSymm (weakHead (weakHead assumeHead))) (andEL (andER (andER hW)))
    have hL6 : Prov Δ2 (Push7 (.var 701) (.var 601) (.var 603)) :=
      push7_form_congr (to900v 701) (to900v hv1) (to900v hv3) (to900v 701) (to900v 601) (to900v 603)
        (eqRefl _) (eqSymm (weakHead (weakHead (weakHead assumeHead)))) (eqSymm (weakHead assumeHead)) (andEL (andER (andER (andER hW))))
    have hR6 : Prov Δ2 (Push7 (.var 602) (.var 701) (.var 603)) :=
      push7_form_congr (to900v hv2) (to900v 701) (to900v hv3) (to900v 602) (to900v 701) (to900v 603)
        (eqSymm (weakHead (weakHead assumeHead))) (eqRefl _) (eqSymm (weakHead assumeHead)) (andER (andER (andER (andER hW))))
    have hEqQr : Prov Δ2 (.eq (.var 600) (.var 703)) := push7_unique (tbv 701) (termBelow_push7T (tbv 700) tb0) (tbv 600) (tbv 703) hNzT hRot6 hRotOrig
    have hEqA : Prov Δ2 (.eq (.var 601) (.var 704)) :=
      tile7_unique (termBelow_push7T (tbv 700) (tbv 701)) (tbv 702) (tbv 601) (tbv 704) (nz7_cons (tbv 700) (tbv 701) hPosD hLtD hNzT) hTa6 hTaOrig
    have hNzQr : Prov Δ2 (Nz7 (.var 703)) := push7_nz7 (tbv 701) (termBelow_push7T (tbv 700) tb0) (tbv 703) hNzT (nz7_cons (tbv 700) tb0 hPosD hLtD nz7_nil) hRotOrig
    have hEqB : Prov Δ2 (.eq (.var 602) (.var 705)) :=
      tile7_unique (tbv 703) (tbv 702) (tbv 602) (tbv 705) hNzQr
        (tile7_congr (to900v 600) (to900v 702) (to900v 602) (to900v 703) (to900v 702) (to900v 602) hEqQr (eqRefl _) (eqRefl _) hTb6) hTbOrig
    have hEqL : Prov Δ2 (.eq (.var 706) (.var 603)) :=
      push7_unique (tbv 701) (tbv 704) (tbv 706) (tbv 603) hNzT hLorig
        (push7_form_congr (to900v 701) (to900v 601) (to900v 603) (to900v 701) (to900v 704) (to900v 603) (eqRefl _) hEqA (eqRefl _) hL6)
    have hNzB : Prov Δ2 (Nz7 (.var 705)) := tile7_nz7 (tbv 703) (tbv 702) (tbv 705) hNzQr hTbOrig
    have hEqR : Prov Δ2 (.eq (.var 603) (.var 604)) :=
      push7_unique (tbv 705) (tbv 701) (tbv 603) (tbv 604) hNzB
        (push7_form_congr (to900v 602) (to900v 701) (to900v 603) (to900v 705) (to900v 701) (to900v 603) hEqB (eqRefl _) (eqRefl _) hR6) hRorig
    exact eqTrans hEqL (eqTrans hEqR assumeHead)
  have hStep := impE (impE (impE (impE (impE (impE (impE hFinal hpos) hlt) hNz) hRot) hTa) hTb) hL
  have hInst := allE_below (lo := 800) (hi := 906) hv4 rhs _
    (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (push7_boundIn _ _ _)
        (allBoundIn_and (tile7_boundIn _ _ _) (allBoundIn_and (tile7_boundIn _ _ _) (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _)))))))))
      (allBoundIn_eq _ _ _ _))) hr hStep
  simp only [Form.ex, Form.and, Form.subst, show hv0 ≠ hv4 by decide, show hv1 ≠ hv4 by decide, show hv2 ≠ hv4 by decide, show hv3 ≠ hv4 by decide, ↓reduceIte,
    push7T_subst, push7_subst_form _ _ _ hv4 (Or.inl (by decide)), tile7_subst _ _ _ hv4 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free d hv4 rhs (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv4 rhs (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free n hv4 rhs (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free b hv4 rhs (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free lhs hv4 rhs (termBelow_not_mem hl (by omega))] at hInst
  exact impE (impE hInst hR) hEx0

end Stair28ToHardy.BlocksPaidPA
