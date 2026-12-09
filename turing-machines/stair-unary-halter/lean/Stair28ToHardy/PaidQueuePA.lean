import Stair28ToHardy.BlocksPaidPA

/-!
# `Take7` and `Paid7` Queue Rotation Algebra Inside `BeeperPA.Spec.PA`

Formalizes:
- `Take7 (n xs out)`: prefix of length `n` on `Nz7` radix-7 tapes, with
  `take7_push7_of_le_len`, `take7_pushRun_le`, and `take7_pushRun_gt`;
- `Paid7 (n q q1 q2)`: `n` paid queue rotations (`Stair28/Queue.lean`), with
  `paid7_total`, `paid7_unique`, `paid7_nz7`, `paid7_data7`, `paid7_xcount7`,
  `paid7_tape` (`Rev7 q1 ++ q2 = q2 ++ Rev7 q`), and
  `paid7_periodic` (`Rev7 q2 = Take7 n (Tile7 q n)`).
-/
namespace Stair28ToHardy.PaidQueuePA

open BeeperPA.Spec.PA
open PAKit.ND PAKit.Code PAKit.Horn
open Stair28ToHardy.Radix7Tape Stair28ToHardy.GuardStepPA
open Stair28ToHardy.WormOpsPA Stair28ToHardy.BattleOpsPA
open Stair28ToHardy.PlanCyclePA Stair28ToHardy.CycleCandPA
open Stair28ToHardy.RadixOpsPA Stair28ToHardy.RadixOps2PA Stair28ToHardy.BlocksPaidPA
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## 0. Small Shared Helpers -/

theorem exE7 {Γ : List Form} (x1 x2 x3 x4 x5 x6 x7 : Nat) {p q : Form}
    (hf1 : FreshInCtx x1 Γ) (hf2 : FreshInCtx x2 Γ) (hf3 : FreshInCtx x3 Γ)
    (hf4 : FreshInCtx x4 Γ) (hf5 : FreshInCtx x5 Γ) (hf6 : FreshInCtx x6 Γ) (hf7 : FreshInCtx x7 Γ)
    (hq1 : x1 ∉ q.freeVars) (hq2 : x2 ∉ q.freeVars) (hq3 : x3 ∉ q.freeVars)
    (hq4 : x4 ∉ q.freeVars) (hq5 : x5 ∉ q.freeVars) (hq6 : x6 ∉ q.freeVars) (hq7 : x7 ∉ q.freeVars)
    (hex : Prov Γ (.ex x1 (.ex x2 (.ex x3 (.ex x4 (.ex x5 (.ex x6 (.ex x7 p))))))))
    (hbody : Prov (p :: Γ) q) : Prov Γ q := by
  refine exE x1 hf1 hq1 hex ?_
  refine exE x2 (freshInCtx_cons (not_mem_freeVars_ex_self x2 _) hf2) hq2 assumeHead ?_
  refine exE x3 (freshInCtx_cons (not_mem_freeVars_ex_self x3 _)
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self x3 _))) hf3)) hq3 assumeHead ?_
  refine exE x4 (freshInCtx_cons (not_mem_freeVars_ex_self x4 _)
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self x4 _)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self x4 _))))) hf4))) hq4 assumeHead ?_
  refine exE x5 (freshInCtx_cons (not_mem_freeVars_ex_self x5 _)
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self x5 _)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self x5 _)))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self x5 _))))))) hf5)))) hq5 assumeHead ?_
  refine exE x6 (freshInCtx_cons (not_mem_freeVars_ex_self x6 _)
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self x6 _)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self x6 _)))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self x6 _)))))))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self x6 _))))))))) hf6))))) hq6 assumeHead ?_
  refine exE x7 (freshInCtx_cons (not_mem_freeVars_ex_self x7 _)
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self x7 _)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self x7 _)))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self x7 _)))))))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self x7 _)))))))))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self x7 _))))))))))) hf7)))))) hq7 assumeHead ?_
  exact weakSub (by
    intro f hf; rcases List.mem_cons.mp hf with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))))))) hbody

/-! ## 1. `Take7 (n xs out)`: Prefix of Length `n` on `Nz7` Tapes -/

def take7Body : HornBody :=
  .or (.ex hv0 (.pure (.eq (.var hornV) (tup3 .zero (.var hv0) .zero))))
  (.or (.ex hv0 (.pure (.eq (.var hornV) (tup3 (.succ (.var hv0)) .zero .zero))))
       (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.pure (.and (.eq (.var hornV) (tup3 (.succ (.var hv0)) (push7T (.var hv1) (.var hv2)) (push7T (.var hv1) (.var hv3))))
                             (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix))))
                (.req (tup3 (.var hv0) (.var hv2) (.var hv3)))))))))

theorem take7Body_valid : take7Body.Valid [] :=
  ⟨⟨by decide, by decide, by decide, valid_pure_qf rfl (by decide)⟩,
   ⟨by decide, by decide, by decide, valid_pure_qf rfl (by decide)⟩,
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide,
   valid_pure_qf rfl (by decide), valid_req (by decide)⟩

def Take7 (n xs out : Term) : Form := hornDerivable take7Body (tup3 n xs out)

theorem take7_boundIn (n xs out : Term) : AllBoundIn 800 906 (Take7 n xs out) :=
  hornDerivable_boundIn take7Body_valid _

theorem take7_freeVars (n xs out : Term) (u : Nat) (h : u ∈ (Take7 n xs out).freeVars) :
    u ∈ n.vars ∨ u ∈ xs.vars ∨ u ∈ out.vars :=
  mem_tup3_vars (hornDerivable_freeVars take7Body_valid (tup3 n xs out) u h)

theorem take7_not_free {n xs out : Term} {u : Nat} (h1 : u ∉ n.vars) (h2 : u ∉ xs.vars) (h3 : u ∉ out.vars) :
    u ∉ (Take7 n xs out).freeVars := fun hm => by
  rcases take7_freeVars n xs out u hm with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

theorem take7_subst (n xs out : Term) (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (Take7 n xs out).subst v s = Take7 (n.subst v s) (xs.subst v s) (out.subst v s) := by
  unfold Take7; rw [hornDerivable_subst take7Body_valid (tup3 n xs out) hv s, tup3_subst]

private theorem take7_eval_subst (t : Term) :
    (take7Body.eval (hornDerivable take7Body)).subst hornV t =
    .or (.ex hv0 (.eq t (tup3 .zero (.var hv0) .zero)))
    (.or (.ex hv0 (.eq t (tup3 (.succ (.var hv0)) .zero .zero)))
         (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
            (.and (.and (.eq t (tup3 (.succ (.var hv0)) (push7T (.var hv1) (.var hv2)) (push7T (.var hv1) (.var hv3))))
                        (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix)))
                  (Take7 (.var hv0) (.var hv2) (.var hv3)))))))) := by
  change (Form.or (.ex hv0 (.eq (.var hornV) (tup3 .zero (.var hv0) .zero)))
    (.or (.ex hv0 (.eq (.var hornV) (tup3 (.succ (.var hv0)) .zero .zero)))
         (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
            (.and (.and (.eq (.var hornV) (tup3 (.succ (.var hv0)) (push7T (.var hv1) (.var hv2)) (push7T (.var hv1) (.var hv3))))
                        (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix)))
                  (hornDerivable take7Body (tup3 (.var hv0) (.var hv2) (.var hv3)))))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst, tup3_subst, push7T_subst, radix, term_subst_num, Term.subst,
    show hv0 ≠ hornV by decide, show hv1 ≠ hornV by decide, show hv2 ≠ hornV by decide, show hv3 ≠ hornV by decide, ↓reduceIte,
    hornDerivable_subst take7Body_valid (tup3 (.var hv0) (.var hv2) (.var hv3)) (x := hornV) (Or.inl (by decide))]
  rfl

theorem take7_congr {Γ : List Form} {n1 x1 o1 n2 x2 o2 : Term}
    (hn1 : TermOutside 900 906 n1) (hx1 : TermOutside 900 906 x1) (ho1 : TermOutside 900 906 o1)
    (hn2 : TermOutside 900 906 n2) (hx2 : TermOutside 900 906 x2) (ho2 : TermOutside 900 906 o2)
    (en : Prov Γ (.eq n1 n2)) (ex : Prov Γ (.eq x1 x2)) (eo : Prov Γ (.eq o1 o2))
    (h : Prov Γ (Take7 n1 x1 o1)) : Prov Γ (Take7 n2 x2 o2) :=
  hornDerivable_congr_any take7Body_valid (termOutside_tup3 hn1 hx1 ho1) (termOutside_tup3 hn2 hx2 ho2)
    (tup3_congr en ex eo) h

theorem take7_zero {Γ : List Form} {xs : Term} (hxs : TermBelow 800 xs) : Prov Γ (Take7 .zero xs .zero) := by
  apply horn_intro take7Body_valid (termBelow_tup3 tb0 hxs tb0)
  rw [take7_eval_subst]; apply orIL
  refine exI_below hv0 xs _ (allBoundIn_eq _ _ _ _) hxs ?_
  simp only [Form.subst, tup3_subst, Term.subst, ↓reduceIte, term_subst_of_not_free xs hv0 xs (termBelow_not_mem hxs (by omega))]
  exact eqRefl _

theorem take7_succ_nil {Γ : List Form} {m : Term} (hm : TermBelow 800 m) : Prov Γ (Take7 (.succ m) .zero .zero) := by
  apply horn_intro take7Body_valid (termBelow_tup3 (termBelow_succ hm) tb0 tb0)
  rw [take7_eval_subst]; apply orIR; apply orIL
  refine exI_below hv0 m _ (allBoundIn_eq _ _ _ _) hm ?_
  simp only [Form.subst, tup3_subst, Term.subst, ↓reduceIte, term_subst_of_not_free m hv0 m (termBelow_not_mem hm (by omega))]
  exact eqRefl _

theorem take7_succ_cons {Γ : List Form} {m d t r : Term}
    (hm : TermBelow 800 m) (hd : TermBelow 800 d) (ht : TermBelow 800 t) (hr : TermBelow 800 r)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (h : Prov Γ (Take7 m t r)) : Prov Γ (Take7 (.succ m) (push7T d t) (push7T d r)) := by
  apply horn_intro take7Body_valid (termBelow_tup3 (termBelow_succ hm) (termBelow_push7T hd ht) (termBelow_push7T hd hr))
  rw [take7_eval_subst]; apply orIR; apply orIR
  refine exI_below hv0 m _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))
      (take7_boundIn _ _ _))))) hm ?_
  simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, show hv3 ≠ hv0 by decide, ↓reduceIte,
    tup3_subst, push7T_subst, radix, term_subst_num, take7_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free m hv0 m (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free d hv0 m (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv0 m (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free r hv0 m (termBelow_not_mem hr (by omega))]
  refine exI_below hv1 d _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))
      (take7_boundIn _ _ _)))) hd ?_
  simp only [Form.subst, show hv2 ≠ hv1 by decide, show hv3 ≠ hv1 by decide, ↓reduceIte,
    tup3_subst, push7T_subst, take7_subst _ _ _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free m hv1 d (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free d hv1 d (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv1 d (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free r hv1 d (termBelow_not_mem hr (by omega))]
  refine exI_below hv2 t _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))
      (take7_boundIn _ _ _))) ht ?_
  simp only [Form.subst, show hv3 ≠ hv2 by decide, ↓reduceIte,
    tup3_subst, push7T_subst, take7_subst _ _ _ hv2 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free m hv2 t (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free d hv2 t (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv2 t (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free r hv2 t (termBelow_not_mem hr (by omega))]
  refine exI_below hv3 r _
    (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))
      (take7_boundIn _ _ _)) hr ?_
  simp only [Form.subst, tup3_subst, push7T_subst, take7_subst _ _ _ hv3 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free m hv3 r (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free d hv3 r (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv3 r (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free r hv3 r (termBelow_not_mem hr (by omega))]
  exact andI (andI (eqRefl _) (andI hpos hlt)) h

theorem take7_succ_cons_num {Γ : List Form} {d : Nat} (h1 : 0 < d) (h2 : d < 7) {m t r : Term}
    (hm : TermBelow 800 m) (ht : TermBelow 800 t) (hr : TermBelow 800 r)
    (h : Prov Γ (Take7 m t r)) : Prov Γ (Take7 (.succ m) (push7 d t) (push7 d r)) :=
  take7_succ_cons hm (termBelow_num 800 d) ht hr (zero_lt_num h1) (num_lt_radix h2) h

theorem take7_elim_zero {Γ : List Form} {xs out : Term}
    (hxs : TermBelow 800 xs) (ho : TermBelow 800 out)
    (h : Prov Γ (Take7 .zero xs out)) : Prov Γ (.eq out .zero) := by
  have hClosed : Prov [] (.imp (Take7 .zero xs out) (.eq out .zero)) := by
    refine impI ?_
    have he : Prov [Take7 .zero xs out] _ := horn_elim take7Body_valid (termBelow_tup3 tb0 hxs ho) assumeHead
    rw [take7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 803 → FreshInCtx u [Take7 .zero xs out] := fun u _ _ =>
      freshInCtx_cons (take7_not_free (by simp [Term.vars]) (termBelow_not_mem hxs (by omega)) (termBelow_not_mem ho (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 803 → u ∉ (Form.eq out .zero).freeVars := fun u _ _ =>
      not_mem_freeVars_eq_pair (termBelow_not_mem ho (by omega)) (by simp [Term.vars])
    have hNF1 : ∀ u, 800 ≤ u → u ≤ 803 → u ∉ (Form.ex hv0 (.eq (tup3 .zero xs out) (tup3 (.succ (.var hv0)) .zero .zero))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_eq_pair
          (not_mem_tup3_vars (by simp [Term.vars]) (termBelow_not_mem hxs (by omega)) (termBelow_not_mem ho (by omega)))
          (not_mem_tup3_vars (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]))))
    have hNF4 : ∀ u, 800 ≤ u → u ≤ 803 →
        u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.and (.eq (tup3 .zero xs out) (tup3 (.succ (.var hv0)) (push7T (.var hv1) (.var hv2)) (push7T (.var hv1) (.var hv3))))
                      (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix)))
                (Take7 (.var hv0) (.var hv2) (.var hv3))))))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · by_cases h2 : u = hv2
          · subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
          · have h3 : u = hv3 := by omega
            subst h3; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))
    refine orE he ?_ (orE assumeHead ?_ ?_)
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega))) (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact andER (andER (tup3_inj assumeHead))
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _)
        (freshInCtx_cons (not_mem_freeVars_or (hNF1 hv0 (by omega) (by omega)) (hNF4 hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (succNeZero (.var hv0)) (eqSymm (andEL (tup3_inj assumeHead))))
    · refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (hNF4 hv0 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF1 hv0 (by omega) (by omega)) (hNF4 hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (hNF4 hv1 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF1 hv1 (by omega) (by omega)) (hNF4 hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (freshInCtx_cons (hNF4 hv2 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF1 hv2 (by omega) (by omega)) (hNF4 hv2 (by omega) (by omega))) (hFr hv2 (by omega) (by omega))))
        (freshInCtx_cons (hNF4 hv3 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF1 hv3 (by omega) (by omega)) (hNF4 hv3 (by omega) (by omega))) (hFr hv3 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) (hG hv3 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (succNeZero (.var hv0)) (eqSymm (andEL (tup3_inj (andEL (andEL assumeHead))))))
  exact impE (ofDerives hClosed) h

theorem take7_elim_succ_nil {Γ : List Form} {m out : Term}
    (hm : TermBelow 800 m) (ho : TermBelow 800 out)
    (h : Prov Γ (Take7 (.succ m) .zero out)) : Prov Γ (.eq out .zero) := by
  have hClosed : Prov [] (.imp (Take7 (.succ m) .zero out) (.eq out .zero)) := by
    refine impI ?_
    have he : Prov [Take7 (.succ m) .zero out] _ := horn_elim take7Body_valid (termBelow_tup3 (termBelow_succ hm) tb0 ho) assumeHead
    rw [take7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 803 → FreshInCtx u [Take7 (.succ m) .zero out] := fun u _ _ =>
      freshInCtx_cons (take7_not_free (termBelow_not_mem hm (by omega)) (by simp [Term.vars]) (termBelow_not_mem ho (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 803 → u ∉ (Form.eq out .zero).freeVars := fun u _ _ =>
      not_mem_freeVars_eq_pair (termBelow_not_mem ho (by omega)) (by simp [Term.vars])
    have hNF1 : ∀ u, 800 ≤ u → u ≤ 803 → u ∉ (Form.ex hv0 (.eq (tup3 (.succ m) .zero out) (tup3 (.succ (.var hv0)) .zero .zero))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_eq_pair
          (not_mem_tup3_vars (termBelow_not_mem hm (by omega)) (by simp [Term.vars]) (termBelow_not_mem ho (by omega)))
          (not_mem_tup3_vars (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]))))
    have hNF4 : ∀ u, 800 ≤ u → u ≤ 803 →
        u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.and (.eq (tup3 (.succ m) .zero out) (tup3 (.succ (.var hv0)) (push7T (.var hv1) (.var hv2)) (push7T (.var hv1) (.var hv3))))
                      (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix)))
                (Take7 (.var hv0) (.var hv2) (.var hv3))))))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · by_cases h2 : u = hv2
          · subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
          · have h3 : u = hv3 := by omega
            subst h3; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))
    refine orE he ?_ (orE assumeHead ?_ ?_)
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega))) (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (succNeZero m) (andEL (tup3_inj assumeHead)))
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _)
        (freshInCtx_cons (not_mem_freeVars_or (hNF1 hv0 (by omega) (by omega)) (hNF4 hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact andER (andER (tup3_inj assumeHead))
    · refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (hNF4 hv0 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF1 hv0 (by omega) (by omega)) (hNF4 hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (hNF4 hv1 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF1 hv1 (by omega) (by omega)) (hNF4 hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (freshInCtx_cons (hNF4 hv2 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF1 hv2 (by omega) (by omega)) (hNF4 hv2 (by omega) (by omega))) (hFr hv2 (by omega) (by omega))))
        (freshInCtx_cons (hNF4 hv3 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF1 hv3 (by omega) (by omega)) (hNF4 hv3 (by omega) (by omega))) (hFr hv3 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) (hG hv3 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7T_ne_zero (andEL (andER (andEL assumeHead)))) (eqSymm (andEL (andER (tup3_inj (andEL (andEL assumeHead)))))))
  exact impE (ofDerives hClosed) h

theorem take7_elim_succ_cons {Γ : List Form} (rV : Nat) {m d t out : Term}
    (hrV : rV < 800) (hm : TermBelow 800 m) (hd : TermBelow 800 d) (ht : TermBelow 800 t) (ho : TermBelow 800 out)
    (hr_nf : rV ∉ m.vars ∧ rV ∉ d.vars ∧ rV ∉ t.vars ∧ rV ∉ out.vars)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (h : Prov Γ (Take7 (.succ m) (push7T d t) out)) :
    Prov Γ (.ex rV (.and (.eq out (push7T d (.var rV))) (Take7 m t (.var rV)))) := by
  let Q := Form.ex rV (.and (.eq out (push7T d (.var rV))) (Take7 m t (.var rV)))
  have hClosed : Prov [] (.imp (.lt .zero d) (.imp (.lt d radix) (.imp (Take7 (.succ m) (push7T d t) out) Q))) := by
    refine impI (impI (impI ?_))
    let Δ0 := [Take7 (.succ m) (push7T d t) out, .lt d radix, .lt .zero d]
    have he : Prov Δ0 _ := horn_elim take7Body_valid (termBelow_tup3 (termBelow_succ hm) (termBelow_push7T hd ht) ho) assumeHead
    rw [take7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 803 → FreshInCtx u Δ0 := fun u _ _ =>
      freshInCtx_cons (take7_not_free (termBelow_not_mem hm (by omega)) (not_mem_push7T (termBelow_not_mem hd (by omega)) (termBelow_not_mem ht (by omega))) (termBelow_not_mem ho (by omega)))
        (freshInCtx_cons (not_mem_freeVars_lt (termBelow_not_mem hd (by omega)) (by rw [radix, term_vars_num]; simp))
          (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (termBelow_not_mem hd (by omega))) (freshInCtx_nil _)))
    have hG : ∀ u, 800 ≤ u → u ≤ 803 → u ∉ Q.freeVars := fun u _ _ =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (termBelow_not_mem ho (by omega)) (not_mem_push7T (termBelow_not_mem hd (by omega)) (by simp [Term.vars]; omega)))
        (take7_not_free (termBelow_not_mem hm (by omega)) (termBelow_not_mem ht (by omega)) (by simp [Term.vars]; omega))))
    have hNF1 : ∀ u, 800 ≤ u → u ≤ 803 → u ∉ (Form.ex hv0 (.eq (tup3 (.succ m) (push7T d t) out) (tup3 (.succ (.var hv0)) .zero .zero))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_eq_pair
          (not_mem_tup3_vars (termBelow_not_mem hm (by omega)) (not_mem_push7T (termBelow_not_mem hd (by omega)) (termBelow_not_mem ht (by omega))) (termBelow_not_mem ho (by omega)))
          (not_mem_tup3_vars (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]))))
    have hNF4 : ∀ u, 800 ≤ u → u ≤ 803 →
        u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.and (.eq (tup3 (.succ m) (push7T d t) out) (tup3 (.succ (.var hv0)) (push7T (.var hv1) (.var hv2)) (push7T (.var hv1) (.var hv3))))
                      (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix)))
                (Take7 (.var hv0) (.var hv2) (.var hv3))))))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · by_cases h2 : u = hv2
          · subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
          · have h3 : u = hv3 := by omega
            subst h3; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))
    refine orE he ?_ (orE assumeHead ?_ ?_)
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega))) (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (succNeZero m) (andEL (tup3_inj assumeHead)))
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _)
        (freshInCtx_cons (not_mem_freeVars_or (hNF1 hv0 (by omega) (by omega)) (hNF4 hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7T_ne_zero (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (andEL (andER (tup3_inj assumeHead))))
    · refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (hNF4 hv0 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF1 hv0 (by omega) (by omega)) (hNF4 hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (hNF4 hv1 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF1 hv1 (by omega) (by omega)) (hNF4 hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (freshInCtx_cons (hNF4 hv2 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF1 hv2 (by omega) (by omega)) (hNF4 hv2 (by omega) (by omega))) (hFr hv2 (by omega) (by omega))))
        (freshInCtx_cons (hNF4 hv3 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF1 hv3 (by omega) (by omega)) (hNF4 hv3 (by omega) (by omega))) (hFr hv3 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) (hG hv3 (by omega) (by omega)) assumeHead ?_
      let b1 := Form.eq (tup3 (.succ m) (push7T d t) out) (tup3 (.succ (.var hv0)) .zero .zero)
      let b2 := Form.and (.and (.eq (tup3 (.succ m) (push7T d t) out) (tup3 (.succ (.var hv0)) (push7T (.var hv1) (.var hv2)) (push7T (.var hv1) (.var hv3))))
        (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix))) (Take7 (.var hv0) (.var hv2) (.var hv3))
      have hb1 : rV ∉ b1.freeVars := not_mem_freeVars_eq_pair
        (not_mem_tup3_vars hr_nf.1 (not_mem_push7T hr_nf.2.1 hr_nf.2.2.1) hr_nf.2.2.2)
        (not_mem_tup3_vars (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]))
      have hb2 : rV ∉ b2.freeVars := not_mem_freeVars_and (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (not_mem_tup3_vars hr_nf.1 (not_mem_push7T hr_nf.2.1 hr_nf.2.2.1) hr_nf.2.2.2)
          (not_mem_tup3_vars (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
        (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
          (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp))))
        (take7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      have hFrR : FreshInCtx rV (b2 :: .ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 b2))) ::
          .or (.ex hv0 b1) (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 b2)))) :: Δ0) :=
        freshInCtx_cons hb2 (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hb2))))))))
          (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr hb1))
              (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hb2)))))))))
            (freshInCtx_cons (take7_not_free hr_nf.1 (not_mem_push7T hr_nf.2.1 hr_nf.2.2.1) hr_nf.2.2.2)
              (freshInCtx_cons (not_mem_freeVars_lt hr_nf.2.1 (by rw [radix, term_vars_num]; simp))
                (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) hr_nf.2.1) (freshInCtx_nil _))))))
      refine exE rV hFrR (not_mem_freeVars_ex_self rV _) (ex_eq_var rV (.var hv3) (by simp [Term.vars]; omega)) ?_
      let Δ1 := Form.eq (.var rV) (.var hv3) :: b2 :: .ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 b2))) ::
        .or (.ex hv0 b1) (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 b2)))) :: Δ0
      have hT : Prov Δ1 _ := tup3_inj (andEL (andEL (weakHead assumeHead)))
      have hInj : Prov Δ1 _ := push7T_inj (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        (andER (andER (andEL (weakHead assumeHead)))) (andEL (andER hT))
      exact exI_self rV _ (andI
        (eqTrans (andER (andER hT)) (push7T_congr (eqSymm (andEL hInj)) (eqSymm assumeHead)))
        (take7_congr (to900v hv0) (to900v hv2) (to900v hv3) (to900 hm) (to900 ht) (to900 (termBelow_var hrV))
          (eqSymm (succInj (andEL hT))) (eqSymm (andER hInj)) (eqSymm assumeHead) (andER (weakHead assumeHead))))
  exact impE (impE (impE (ofDerives hClosed) hpos) hlt) h

theorem take7_total {Γ : List Form} (outV : Nat) {n xs : Term}
    (ho : outV < 800) (hn : TermBelow 800 n) (hxs : TermBelow 800 xs)
    (ho_nf : outV ∉ n.vars ∧ outV ∉ xs.vars) (hNz : Prov Γ (Nz7 xs)) :
    Prov Γ (.ex outV (Take7 n xs (.var outV))) := by
  let F (n' x' : Term) : Form := .imp (Nz7 x') (.ex hv0 (Take7 n' x' (.var hv0)))
  have hFB : ∀ n' x', AllBoundIn 800 906 (F n' x') := fun _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_ex (by omega) (by omega) (take7_boundIn _ _ _))
  have hFSub : ∀ n' x' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n' x').subst v s = F (n'.subst v s) (x'.subst v s) :=
    fun _ _ v hv _ => by
      simp only [F, Form.ex, Form.subst, show hv0 ≠ v by omega, ↓reduceIte, nz7_subst _ v (by omega), take7_subst _ _ _ v (by omega), Term.subst]
  have hEx800 := impE (nat_ind_fn1 (Γ := Γ) F hFB hFSub (by
    refine impI ?_
    refine exI_below hv0 .zero _ (take7_boundIn _ _ _) tb0 ?_
    simp only [take7_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst, show (710 : Nat) ≠ hv0 by decide, ↓reduceIte]
    exact take7_zero (tbv 710)) (by
    refine impI ?_
    let IH := Form.all 710 (F (.var 700) (.var 710))
    let Δ0 := [Nz7 (.var 710), IH]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp (nz7_not_free (by simp [Term.vars]; omega))
          (not_mem_freeVars_ex (Or.inr (take7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))) (freshInCtx_nil _))
    have hG : ∀ u, u < 700 → u ∉ (Form.ex hv0 (Take7 (.succ (.var 700)) (.var 710) (.var hv0))).freeVars := fun u hu =>
      not_mem_freeVars_ex (Or.inr (take7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
    refine nz7_cases 600 601 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr 600 (by omega)) (hFr 601 (by omega)) (hG 600 (by omega)) (hG 601 (by omega)) assumeHead ?_ ?_
    · refine exI_below hv0 .zero _ (take7_boundIn _ _ _) tb0 ?_
      simp only [take7_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, ↓reduceIte]
      exact take7_congr (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900 tb0)
        (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900 tb0) (eqRefl _) (eqSymm assumeHead) (eqRefl _) (take7_succ_nil (tbv 700))
    · let bC := Form.and (.and (.eq (.var 710) (push7T (.var 600) (.var 601))) (.and (.lt .zero (.var 600)) (.lt (.var 600) radix))) (Nz7 (.var 601))
      let Δ1 := bC :: Δ0
      have hIH : Prov Δ1 (F (.var 700) (.var 601)) :=
        inst_all_fn1 (fun x' => F (.var 700) x') (fun _ => hFB _ _)
          (fun _ v hv s => by rw [hFSub _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
          (tbv 601) (weakHead (weakHead assumeHead))
      have hExT : Prov Δ1 (.ex hv0 (Take7 (.var 700) (.var 601) (.var hv0))) := impE hIH (andER assumeHead)
      have hFr800 : FreshInCtx hv0 Δ1 :=
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
          (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]))
            (not_mem_freeVars_lt (by simp [Term.vars]) (by rw [radix, term_vars_num]; simp)))) (nz7_not_free (by simp [Term.vars])))
          (freshInCtx_cons (nz7_not_free (by simp [Term.vars]))
            (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp (nz7_not_free (by simp [Term.vars])) (not_mem_freeVars_ex_self hv0 _)))) (freshInCtx_nil _)))
      refine exE hv0 hFr800 (not_mem_freeVars_ex_self hv0 _) hExT ?_
      let Δ2 := Take7 (.var 700) (.var 601) (.var hv0) :: Δ1
      have hFr602 : FreshInCtx 602 Δ2 :=
        freshInCtx_cons (take7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
            (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
            (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]))
              (not_mem_freeVars_lt (by simp [Term.vars]) (by rw [radix, term_vars_num]; simp)))) (nz7_not_free (by simp [Term.vars])))
            (hFr 602 (by omega)))
      refine exE 602 hFr602 (hG 602 (by omega)) (ex_eq_var 602 (.var hv0) (by simp [Term.vars])) ?_
      let Δ3 := Form.eq (.var 602) (.var hv0) :: Δ2
      have hT602 : Prov Δ3 (Take7 (.var 700) (.var 601) (.var 602)) :=
        take7_congr (to900v 700) (to900v 601) (to900v hv0) (to900v 700) (to900v 601) (to900v 602)
          (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
      have hTS : Prov Δ3 (Take7 (.succ (.var 700)) (.var 710) (push7T (.var 600) (.var 602))) :=
        take7_congr (to900 (termBelow_succ (tbv 700))) (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900 (termBelow_push7T (tbv 600) (tbv 602)))
          (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900 (termBelow_push7T (tbv 600) (tbv 602)))
          (eqRefl _) (eqSymm (andEL (andEL (weakHead (weakHead assumeHead))))) (eqRefl _)
          (take7_succ_cons (tbv 700) (tbv 600) (tbv 601) (tbv 602)
            (andEL (andER (andEL (weakHead (weakHead assumeHead)))))
            (andER (andER (andEL (weakHead (weakHead assumeHead))))) hT602)
      refine exI_below hv0 (push7T (.var 600) (.var 602)) _ (take7_boundIn _ _ _) (termBelow_push7T (tbv 600) (tbv 602)) ?_
      simp only [take7_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, ↓reduceIte]
      exact hTS) hn hxs) hNz
  have hRen : Prov [] (.imp (.ex hv0 (Take7 n xs (.var hv0))) (.ex outV (Take7 n xs (.var outV)))) := by
    refine impI ?_
    refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (take7_not_free (termBelow_not_mem hn (by omega)) (termBelow_not_mem hxs (by omega)) (by simp [Term.vars]; omega)))) assumeHead ?_
    refine exE outV (freshInCtx_cons (take7_not_free ho_nf.1 ho_nf.2 (by simp [Term.vars]; omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (take7_not_free ho_nf.1 ho_nf.2 (by simp [Term.vars]; omega)))) (freshInCtx_nil _)))
      (not_mem_freeVars_ex_self outV _) (ex_eq_var outV (.var hv0) (by simp [Term.vars]; omega)) ?_
    exact exI_self outV _ (take7_congr (to900 hn) (to900 hxs) (to900v hv0) (to900 hn) (to900 hxs) (to900 (termBelow_var ho)) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead))
  exact impE (ofDerives hRen) hEx800

theorem take7_unique {Γ : List Form} {n xs o1 o2 : Term}
    (hn : TermBelow 800 n) (hxs : TermBelow 800 xs) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (hNz : Prov Γ (Nz7 xs)) (h1 : Prov Γ (Take7 n xs o1)) (h2 : Prov Γ (Take7 n xs o2)) :
    Prov Γ (.eq o1 o2) := by
  let F (n' x' y1 y2 : Term) : Form := .imp (Nz7 x') (.imp (Take7 n' x' y1) (.imp (Take7 n' x' y2) (.eq y1 y2)))
  have hFB : ∀ n' x' y1 y2, AllBoundIn 800 906 (F n' x' y1 y2) := fun _ _ _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (take7_boundIn _ _ _) (allBoundIn_imp (take7_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))
  have hFFV : ∀ n' x' y1 y2 z, z ∈ (F n' x' y1 y2).freeVars → z ∈ n'.vars ∨ z ∈ x'.vars ∨ z ∈ y1.vars ∨ z ∈ y2.vars :=
    fun _ _ _ _ z hz => by
      simp only [F, Form.freeVars, List.mem_append] at hz
      rcases hz with h1 | h2 | h3 | h4 | h5
      · exact Or.inr (Or.inl (nz7_freeVars _ z h1))
      · rcases take7_freeVars _ _ _ z h2 with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))
      · rcases take7_freeVars _ _ _ z h3 with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h4))
      · exact Or.inr (Or.inr (Or.inr h5))
  have hFSub : ∀ n' x' y1 y2 v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F n' x' y1 y2).subst v s = F (n'.subst v s) (x'.subst v s) (y1.subst v s) (y2.subst v s) :=
    fun _ _ _ _ v hv _ => by simp only [F, Form.subst, nz7_subst _ v (by omega), take7_subst _ _ _ v (by omega)]
  have hAll := nat_ind_fn3 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI (impI ?_))
    exact eqTrans (take7_elim_zero (tbv 710) (tbv 711) (weakHead assumeHead)) (eqSymm (take7_elim_zero (tbv 710) (tbv 712) assumeHead))) (by
    refine impI (impI (impI ?_))
    let IH := Form.all 710 (.all 711 (.all 712 (F (.var 700) (.var 710) (.var 711) (.var 712))))
    let Δ0 := [Take7 (.succ (.var 700)) (.var 710) (.var 712), Take7 (.succ (.var 700)) (.var 710) (.var 711), Nz7 (.var 710), IH]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (take7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (take7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
            (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                 rcases hFFV _ _ _ _ u hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _))))
    have hG : ∀ u, u < 700 → u ∉ (Form.eq (.var 711) (.var 712)).freeVars := fun u hu =>
      not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine nz7_cases 600 601 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr 600 (by omega)) (hFr 601 (by omega)) (hG 600 (by omega)) (hG 601 (by omega)) (weakHead (weakHead assumeHead)) ?_ ?_
    · have h1' : Prov (Form.eq (.var 710) .zero :: Δ0) (Take7 (.succ (.var 700)) .zero (.var 711)) :=
        take7_congr (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900v 711)
          (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v 711) (eqRefl _) assumeHead (eqRefl _) (weakHead (weakHead assumeHead))
      have h2' : Prov (Form.eq (.var 710) .zero :: Δ0) (Take7 (.succ (.var 700)) .zero (.var 712)) :=
        take7_congr (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900v 712)
          (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v 712) (eqRefl _) assumeHead (eqRefl _) (weakHead assumeHead)
      exact eqTrans (take7_elim_succ_nil (tbv 700) (tbv 711) h1') (eqSymm (take7_elim_succ_nil (tbv 700) (tbv 712) h2'))
    · let bC := Form.and (.and (.eq (.var 710) (push7T (.var 600) (.var 601))) (.and (.lt .zero (.var 600)) (.lt (.var 600) radix))) (Nz7 (.var 601))
      let Δ1 := bC :: Δ0
      have hFr1 : ∀ u, 602 ≤ u → u ≤ 603 → FreshInCtx u Δ1 := fun u _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
            (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp)))) (nz7_not_free (by simp [Term.vars]; omega)))
          (hFr u (by omega))
      have h1' : Prov Δ1 (Take7 (.succ (.var 700)) (push7T (.var 600) (.var 601)) (.var 711)) :=
        take7_congr (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900v 711)
          (to900 (termBelow_succ (tbv 700))) (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900v 711)
          (eqRefl _) (andEL (andEL assumeHead)) (eqRefl _) (weakHead (weakHead assumeHead))
      have h2' : Prov Δ1 (Take7 (.succ (.var 700)) (push7T (.var 600) (.var 601)) (.var 712)) :=
        take7_congr (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900v 712)
          (to900 (termBelow_succ (tbv 700))) (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900v 712)
          (eqRefl _) (andEL (andEL assumeHead)) (eqRefl _) (weakHead assumeHead)
      have hE1 : Prov Δ1 _ := take7_elim_succ_cons 602 (by decide) (tbv 700) (tbv 600) (tbv 601) (tbv 711)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead))) h1'
      refine exE 602 (hFr1 602 (by omega) (by omega)) (hG 602 (by omega)) hE1 ?_
      let Δ2 := Form.and (.eq (.var 711) (push7T (.var 600) (.var 602))) (Take7 (.var 700) (.var 601) (.var 602)) :: Δ1
      have hE2 : Prov Δ2 _ := take7_elim_succ_cons 603 (by decide) (tbv 700) (tbv 600) (tbv 601) (tbv 712)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (andEL (andER (andEL (weakHead assumeHead)))) (andER (andER (andEL (weakHead assumeHead)))) (weakHead h2')
      refine exE 603 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
        (take7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr1 603 (by omega) (by omega))) (hG 603 (by omega)) hE2 ?_
      let Δ3 := Form.and (.eq (.var 712) (push7T (.var 600) (.var 603))) (Take7 (.var 700) (.var 601) (.var 603)) :: Δ2
      have hIH : Prov Δ3 (F (.var 700) (.var 601) (.var 602) (.var 603)) :=
        inst_all_fn3 (fun x' y1 y2 => F (.var 700) x' y1 y2) (fun _ _ _ => hFB _ _ _ _)
          (fun z hz => by rcases hFFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ _ v hv s => by rw [hFSub _ _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
          (tbv 601) (tbv 602) (tbv 603) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      have hEq : Prov Δ3 (.eq (.var 602) (.var 603)) :=
        impE (impE (impE hIH (andER (weakHead (weakHead assumeHead)))) (andER (weakHead assumeHead))) (andER assumeHead)
      exact eqTrans (andEL (weakHead assumeHead)) (eqTrans (push7T_congr (eqRefl _) hEq) (eqSymm (andEL assumeHead)))) hn hxs ho1 ho2
  exact impE (impE (impE hAll hNz) h1) h2

theorem take7_data7 {Γ : List Form} {n xs out : Term}
    (hn : TermBelow 800 n) (hxs : TermBelow 800 xs) (ho : TermBelow 800 out)
    (hD : Prov Γ (Data7 xs)) (hT : Prov Γ (Take7 n xs out)) : Prov Γ (Data7 out) := by
  let F (n' x' o' : Term) : Form := .imp (Data7 x') (.imp (Take7 n' x' o') (Data7 o'))
  have hFB : ∀ n' x' o', AllBoundIn 800 906 (F n' x' o') := fun _ _ _ =>
    allBoundIn_imp (data7_boundIn _) (allBoundIn_imp (take7_boundIn _ _ _) (data7_boundIn _))
  have hFFV : ∀ n' x' o' z, z ∈ (F n' x' o').freeVars → z ∈ n'.vars ∨ z ∈ x'.vars ∨ z ∈ o'.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3
    · exact Or.inr (Or.inl (data7_freeVars _ z h1))
    · exact take7_freeVars _ _ _ z h2
    · exact Or.inr (Or.inr (data7_freeVars _ z h3))
  have hFSub : ∀ n' x' o' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n' x' o').subst v s = F (n'.subst v s) (x'.subst v s) (o'.subst v s) :=
    fun _ _ _ v hv _ => by simp only [F, Form.subst, data7_subst _ v (by omega), take7_subst _ _ _ v (by omega)]
  have hAll := nat_ind_fn2 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI ?_)
    exact data7_congr (to900 tb0) (to900v 711) (eqSymm (take7_elim_zero (tbv 710) (tbv 711) assumeHead)) data7_nil) (by
    refine impI (impI ?_)
    let IH := Form.all 710 (.all 711 (F (.var 700) (.var 710) (.var 711)))
    let Δ0 := [Take7 (.succ (.var 700)) (.var 710) (.var 711), Data7 (.var 710), IH]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (take7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (data7_not_free (by simp [Term.vars]; omega))
          (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                               rcases hFFV _ _ _ u hm.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)))
    have hG : ∀ u, u < 700 → u ∉ (Data7 (.var 711)).freeVars := fun u hu => data7_not_free (by simp [Term.vars]; omega)
    refine data7_cases 600 (by decide) (tbv 710) (by simp [Term.vars]) (hFr 600 (by omega)) (hG 600 (by omega)) (weakHead assumeHead) ?_ ?_ ?_
    · have hT0 : Prov (Form.eq (.var 710) .zero :: Δ0) (Take7 (.succ (.var 700)) .zero (.var 711)) :=
        take7_congr (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900v 711) (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v 711)
          (eqRefl _) assumeHead (eqRefl _) (weakHead assumeHead)
      exact data7_congr (to900 tb0) (to900v 711) (eqSymm (take7_elim_succ_nil (tbv 700) (tbv 711) hT0)) data7_nil
    · let Δ1 := Form.and (.eq (.var 710) (push7 dX (.var 600))) (Data7 (.var 600)) :: Δ0
      have hTX : Prov Δ1 (Take7 (.succ (.var 700)) (push7 dX (.var 600)) (.var 711)) :=
        take7_congr (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900v 711)
          (to900 (termBelow_succ (tbv 700))) (to900 (termBelow_push7 dX (tbv 600))) (to900v 711)
          (eqRefl _) (andEL assumeHead) (eqRefl _) (weakHead assumeHead)
      have hE : Prov Δ1 _ := take7_elim_succ_cons 601 (by decide) (tbv 700) (termBelow_num 800 dX) (tbv 600) (tbv 711)
        ⟨by simp [Term.vars], by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars]⟩
        (zero_lt_num (by decide)) (num_lt_radix (by decide)) hTX
      refine exE 601 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])))
        (data7_not_free (by simp [Term.vars]))) (hFr 601 (by omega))) (hG 601 (by omega)) hE ?_
      let Δ2 := Form.and (.eq (.var 711) (push7 dX (.var 601))) (Take7 (.var 700) (.var 600) (.var 601)) :: Δ1
      have hIH : Prov Δ2 (F (.var 700) (.var 600) (.var 601)) :=
        inst_all_fn2 (fun x' o' => F (.var 700) x' o') (fun _ _ => hFB _ _ _)
          (fun z hz => by rcases hFFV _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ v hv s => by rw [hFSub _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
          (tbv 600) (tbv 601) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hD601 : Prov Δ2 (Data7 (.var 601)) := impE (impE hIH (andER (weakHead assumeHead))) (andER assumeHead)
      exact data7_congr (to900 (termBelow_push7 dX (tbv 601))) (to900v 711) (eqSymm (andEL assumeHead)) (data7_cons_X (tbv 601) hD601)
    · let Δ1 := Form.and (.eq (.var 710) (push7 dP (.var 600))) (Data7 (.var 600)) :: Δ0
      have hTP : Prov Δ1 (Take7 (.succ (.var 700)) (push7 dP (.var 600)) (.var 711)) :=
        take7_congr (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900v 711)
          (to900 (termBelow_succ (tbv 700))) (to900 (termBelow_push7 dP (tbv 600))) (to900v 711)
          (eqRefl _) (andEL assumeHead) (eqRefl _) (weakHead assumeHead)
      have hE : Prov Δ1 _ := take7_elim_succ_cons 601 (by decide) (tbv 700) (termBelow_num 800 dP) (tbv 600) (tbv 711)
        ⟨by simp [Term.vars], by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars]⟩
        (zero_lt_num (by decide)) (num_lt_radix (by decide)) hTP
      refine exE 601 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])))
        (data7_not_free (by simp [Term.vars]))) (hFr 601 (by omega))) (hG 601 (by omega)) hE ?_
      let Δ2 := Form.and (.eq (.var 711) (push7 dP (.var 601))) (Take7 (.var 700) (.var 600) (.var 601)) :: Δ1
      have hIH : Prov Δ2 (F (.var 700) (.var 600) (.var 601)) :=
        inst_all_fn2 (fun x' o' => F (.var 700) x' o') (fun _ _ => hFB _ _ _)
          (fun z hz => by rcases hFFV _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ v hv s => by rw [hFSub _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
          (tbv 600) (tbv 601) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hD601 : Prov Δ2 (Data7 (.var 601)) := impE (impE hIH (andER (weakHead assumeHead))) (andER assumeHead)
      exact data7_congr (to900 (termBelow_push7 dP (tbv 601))) (to900v 711) (eqSymm (andEL assumeHead)) (data7_cons_P (tbv 601) hD601)) hn hxs ho
  exact impE (impE hAll hD) hT

/-- `n ≤ Len7 xs → Take7 n (Push7 xs ys) = Take7 n xs`. -/
theorem take7_push7_of_le_len {Γ : List Form} {n xs ys lx xy out : Term}
    (hn : TermBelow 800 n) (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys)
    (hlx : TermBelow 800 lx) (hxy : TermBelow 800 xy) (ho : TermBelow 800 out)
    (hNz : Prov Γ (Nz7 xs)) (hLx : Prov Γ (Len7 xs lx)) (hle : Prov Γ (.le n lx))
    (hP : Prov Γ (Push7 xs ys xy)) (hT : Prov Γ (Take7 n xs out)) :
    Prov Γ (Take7 n xy out) := by
  let F (n' x' l' : Term) : Form :=
    .imp (Nz7 x') (.imp (Len7 x' l') (.imp (.le n' l')
      (.all hv0 (.all hv1 (.all hv2 (.imp (Push7 x' (.var hv0) (.var hv1)) (.imp (Take7 n' x' (.var hv2)) (Take7 n' (.var hv1) (.var hv2)))))))))
  have hFB : ∀ n' x' l', AllBoundIn 800 906 (F n' x' l') := fun _ _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (len7_boundIn _ _) (allBoundIn_imp (allBoundIn_le _ _ _ _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (take7_boundIn _ _ _) (take7_boundIn _ _ _))))))))
  have hFFV : ∀ n' x' l' z, z ∈ (F n' x' l').freeVars → z ∈ n'.vars ∨ z ∈ x'.vars ∨ z ∈ l'.vars := fun _ _ _ z hz => by
    simp only [F, Form.le, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h1 | h2 | h3 | ⟨⟨⟨h4, hn2⟩, hn1⟩, hn0⟩
    · exact Or.inr (Or.inl (nz7_freeVars _ z h1))
    · rcases len7_freeVars _ _ z h2 with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
    · rcases h3 with h3a | h3b; exact Or.inl h3a; exact Or.inr (Or.inr h3b)
    · rcases h4 with h4a | h4b | h4c
      · rcases push7_freeVars _ _ _ z h4a with h | h | h
        · exact Or.inr (Or.inl h)
        · simp [Term.vars] at h; omega
        · simp [Term.vars] at h; omega
      · rcases take7_freeVars _ _ _ z h4b with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · simp [Term.vars] at h; omega
      · rcases take7_freeVars _ _ _ z h4c with h | h | h
        · exact Or.inl h
        · simp [Term.vars] at h; omega
        · simp [Term.vars] at h; omega
  have hFSub : ∀ n' x' l' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n' x' l').subst v s = F (n'.subst v s) (x'.subst v s) (l'.subst v s) :=
    fun _ _ _ v hv _ => by
      simp only [F, Form.le, Form.subst, show hv0 ≠ v by omega, show hv1 ≠ v by omega, show hv2 ≠ v by omega, ↓reduceIte,
        nz7_subst _ v (by omega), len7_subst _ _ v (by omega), push7_subst_form _ _ _ v (by omega),
        take7_subst _ _ _ v (by omega), Term.subst]
  have hAll := nat_ind_fn2 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI (impI ?_))
    let Δb := [Form.le .zero (.var 711), Len7 (.var 710) (.var 711), Nz7 (.var 710)]
    have hFrB : ∀ u, 800 ≤ u → u ≤ 802 → FreshInCtx u Δb := fun u _ _ =>
      freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
        (freshInCtx_cons (len7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))
    refine allI hv0 (hFrB hv0 (by omega) (by omega)) (allI hv1 (hFrB hv1 (by omega) (by omega)) (allI hv2 (hFrB hv2 (by omega) (by omega)) (impI (impI ?_))))
    let Δ0 := [Take7 .zero (.var 710) (.var hv2), Push7 (.var 710) (.var hv0) (.var hv1), Form.le .zero (.var 711), Len7 (.var 710) (.var 711), Nz7 (.var 710)]
    have hFr6 : ∀ u, 600 ≤ u → u ≤ 601 → FreshInCtx u Δ0 := fun u _ _ =>
      freshInCtx_cons (take7_not_free (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
            (freshInCtx_cons (len7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))
    have hG6 : ∀ u, 600 ≤ u → u ≤ 601 → u ∉ (Take7 .zero (.var hv1) (.var hv2)).freeVars := fun u _ _ =>
      take7_not_free (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE 600 (hFr6 600 (by omega) (by omega)) (hG6 600 (by omega) (by omega)) (ex_eq_var 600 (.var hv1) (by simp [Term.vars])) ?_
    refine exE 601 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr6 601 (by omega) (by omega)))
      (hG6 601 (by omega) (by omega)) (ex_eq_var 601 (.var hv2) (by simp [Term.vars])) ?_
    let Δ1 := Form.eq (.var 601) (.var hv2) :: Form.eq (.var 600) (.var hv1) :: Δ0
    have hT6 : Prov Δ1 (Take7 .zero (.var 710) (.var 601)) :=
      take7_congr (to900 tb0) (to900v 710) (to900v hv2) (to900 tb0) (to900v 710) (to900v 601)
        (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead (weakHead assumeHead))
    have hEq0 : Prov Δ1 (.eq (.var 601) .zero) := take7_elim_zero (tbv 710) (tbv 601) hT6
    exact take7_congr (to900 tb0) (to900v 600) (to900 tb0) (to900 tb0) (to900v hv1) (to900v hv2)
      (eqRefl _) (weakHead assumeHead) (eqTrans (eqSymm hEq0) assumeHead) (take7_zero (tbv 600))) (by
    refine impI (impI (impI ?_))
    let IH := Form.all 710 (.all 711 (F (.var 700) (.var 710) (.var 711)))
    let Δs := [Form.le (.succ (.var 700)) (.var 711), Len7 (.var 710) (.var 711), Nz7 (.var 710), IH]
    have hFrS : ∀ u, 800 ≤ u → u ≤ 802 → FreshInCtx u Δs := fun u _ _ =>
      freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (len7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
            (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                 rcases hFFV _ _ _ u hm.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _))))
    refine allI hv0 (hFrS hv0 (by omega) (by omega)) (allI hv1 (hFrS hv1 (by omega) (by omega)) (allI hv2 (hFrS hv2 (by omega) (by omega)) (impI (impI ?_))))
    let Δ0 := [Take7 (.succ (.var 700)) (.var 710) (.var hv2), Push7 (.var 710) (.var hv0) (.var hv1),
      Form.le (.succ (.var 700)) (.var 711), Len7 (.var 710) (.var 711), Nz7 (.var 710), IH]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (take7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (len7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
                (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                     rcases hFFV _ _ _ u hm.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _))))))
    have hG : ∀ u, u < 700 → u ∉ (Take7 (.succ (.var 700)) (.var hv1) (.var hv2)).freeVars := fun u hu =>
      take7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE 600 (hFr 600 (by omega)) (hG 600 (by omega)) (ex_eq_var 600 (.var hv0) (by simp [Term.vars])) ?_
    refine exE 601 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr 601 (by omega)))
      (hG 601 (by omega)) (ex_eq_var 601 (.var hv1) (by simp [Term.vars])) ?_
    refine exE 602 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr 602 (by omega))))
      (hG 602 (by omega)) (ex_eq_var 602 (.var hv2) (by simp [Term.vars])) ?_
    let Δ1 := Form.eq (.var 602) (.var hv2) :: Form.eq (.var 601) (.var hv1) :: Form.eq (.var 600) (.var hv0) :: Δ0
    have hFr1 : ∀ u, 603 ≤ u → u ≤ 607 → FreshInCtx u Δ1 := fun u _ _ =>
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr u (by omega))))
    refine nz7_cases 603 604 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr1 603 (by omega) (by omega)) (hFr1 604 (by omega) (by omega)) (hG 603 (by omega)) (hG 604 (by omega))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) ?_ ?_
    · -- `710 = 0` contradicts `succ 700 ≤ 711` since `711 = 0`!
      have hL0 : Prov (Form.eq (.var 710) .zero :: Δ1) (Len7 .zero (.var 711)) :=
        len7_congr (to900v 710) (to900v 711) (to900 tb0) (to900v 711) assumeHead (eqRefl _)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      have hEq711 : Prov (Form.eq (.var 710) .zero :: Δ1) (.eq (.var 711) .zero) := len7_elim_nil (tbv 711) hL0
      have hLe0 : Prov (Form.eq (.var 710) .zero :: Δ1) (.lt (.succ (.var 700)) (.succ .zero)) :=
        ltRwR (.succ (.var 700)) (congrSucc hEq711) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      exact botE (negE (ltZeroCtx (.var 700)) (ltOfSuccLe hLe0))
    · let bC := Form.and (.and (.eq (.var 710) (push7T (.var 603) (.var 604))) (.and (.lt .zero (.var 603)) (.lt (.var 603) radix))) (Nz7 (.var 604))
      let Δ2 := bC :: Δ1
      have hFr2 : ∀ u, 605 ≤ u → u ≤ 607 → FreshInCtx u Δ2 := fun u _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
            (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp)))) (nz7_not_free (by simp [Term.vars]; omega)))
          (hFr1 u (by omega) (by omega))
      have hPos3 : Prov Δ2 (.lt .zero (.var 603)) := andEL (andER (andEL assumeHead))
      have hLt3 : Prov Δ2 (.lt (.var 603) radix) := andER (andER (andEL assumeHead))
      have hEq710 : Prov Δ2 (.eq (.var 710) (push7T (.var 603) (.var 604))) := andEL (andEL assumeHead)
      have hPc : Prov Δ2 (Push7 (push7T (.var 603) (.var 604)) (.var 600) (.var 601)) :=
        push7_form_congr (to900v 710) (to900v hv0) (to900v hv1) (to900 (termBelow_push7T (tbv 603) (tbv 604))) (to900v 600) (to900v 601)
          hEq710 (eqSymm (weakHead (weakHead (weakHead assumeHead)))) (eqSymm (weakHead (weakHead assumeHead)))
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      have hTc : Prov Δ2 (Take7 (.succ (.var 700)) (push7T (.var 603) (.var 604)) (.var 602)) :=
        take7_congr (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900v hv2)
          (to900 (termBelow_succ (tbv 700))) (to900 (termBelow_push7T (tbv 603) (tbv 604))) (to900v 602)
          (eqRefl _) hEq710 (eqSymm (weakHead assumeHead)) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hLc : Prov Δ2 (Len7 (push7T (.var 603) (.var 604)) (.var 711)) :=
        len7_congr (to900v 710) (to900v 711) (to900 (termBelow_push7T (tbv 603) (tbv 604))) (to900v 711)
          hEq710 (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      have hEP : Prov Δ2 _ := push7_elim_cons 605 (by decide) (tbv 603) (tbv 604) (tbv 600) (tbv 601)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ hPos3 hLt3 hPc
      refine exE 605 (hFr2 605 (by omega) (by omega)) (hG 605 (by omega)) hEP ?_
      let Δ3 := Form.and (.eq (.var 601) (push7T (.var 603) (.var 605))) (Push7 (.var 604) (.var 600) (.var 605)) :: Δ2
      have hET : Prov Δ3 _ := take7_elim_succ_cons 606 (by decide) (tbv 700) (tbv 603) (tbv 604) (tbv 602)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead hPos3) (weakHead hLt3) (weakHead hTc)
      refine exE 606 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
        (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr2 606 (by omega) (by omega))) (hG 606 (by omega)) hET ?_
      let Δ4 := Form.and (.eq (.var 602) (push7T (.var 603) (.var 606))) (Take7 (.var 700) (.var 604) (.var 606)) :: Δ3
      have hEL : Prov Δ4 _ := len7_elim_cons 607 (by decide) (tbv 603) (tbv 604) (tbv 711)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead (weakHead hPos3)) (weakHead (weakHead hLt3)) (weakHead (weakHead hLc))
      refine exE 607 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
          (take7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))
        (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
          (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr2 607 (by omega) (by omega)))) (hG 607 (by omega)) hEL ?_
      let Δ5 := Form.and (.eq (.var 711) (.succ (.var 607))) (Len7 (.var 604) (.var 607)) :: Δ4
      have hLe700 : Prov Δ5 (.le (.var 700) (.var 607)) :=
        ltOfSuccLe (ltRwR (.succ (.var 700)) (congrSucc (andEL assumeHead))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
      have hIH : Prov Δ5 (F (.var 700) (.var 604) (.var 607)) :=
        inst_all_fn2 (fun x' l' => F (.var 700) x' l') (fun _ _ => hFB _ _ _)
          (fun z hz => by rcases hFFV _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ v hv s => by rw [hFSub _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
          (tbv 604) (tbv 607)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
      have hIHAll := impE (impE (impE hIH (andER (weakHead (weakHead (weakHead assumeHead))))) (andER assumeHead)) hLe700
      have hI1 := allE_below (lo := 800) (hi := 906) hv0 (.var 600) _
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (take7_boundIn _ _ _) (take7_boundIn _ _ _)))))
        (tbv 600) hIHAll
      simp only [Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
        push7_subst_form _ _ _ hv0 (Or.inl (by decide)), take7_subst _ _ _ hv0 (Or.inl (by decide)),
        Term.subst, show (604 : Nat) ≠ hv0 by decide, show (700 : Nat) ≠ hv0 by decide] at hI1
      have hI2 := allE_below (lo := 800) (hi := 906) hv1 (.var 605) _
        (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (take7_boundIn _ _ _) (take7_boundIn _ _ _))))
        (tbv 605) hI1
      simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte,
        push7_subst_form _ _ _ hv1 (Or.inl (by decide)), take7_subst _ _ _ hv1 (Or.inl (by decide)),
        Term.subst, show (604 : Nat) ≠ hv1 by decide, show (600 : Nat) ≠ hv1 by decide, show (700 : Nat) ≠ hv1 by decide] at hI2
      have hI3 := allE_below (lo := 800) (hi := 906) hv2 (.var 606) _
        (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (take7_boundIn _ _ _) (take7_boundIn _ _ _))) (tbv 606) hI2
      simp only [Form.subst, ↓reduceIte, push7_subst_form _ _ _ hv2 (Or.inl (by decide)), take7_subst _ _ _ hv2 (Or.inl (by decide)),
        Term.subst, show (604 : Nat) ≠ hv2 by decide, show (600 : Nat) ≠ hv2 by decide, show (605 : Nat) ≠ hv2 by decide, show (700 : Nat) ≠ hv2 by decide] at hI3
      have hT605 : Prov Δ5 (Take7 (.var 700) (.var 605) (.var 606)) :=
        impE (impE hI3 (andER (weakHead (weakHead assumeHead)))) (andER (weakHead assumeHead))
      have hTS : Prov Δ5 (Take7 (.succ (.var 700)) (push7T (.var 603) (.var 605)) (push7T (.var 603) (.var 606))) :=
        take7_succ_cons (tbv 700) (tbv 603) (tbv 605) (tbv 606) (weakHead (weakHead (weakHead hPos3))) (weakHead (weakHead (weakHead hLt3))) hT605
      exact take7_congr (to900 (termBelow_succ (tbv 700))) (to900 (termBelow_push7T (tbv 603) (tbv 605))) (to900 (termBelow_push7T (tbv 603) (tbv 606)))
        (to900 (termBelow_succ (tbv 700))) (to900v hv1) (to900v hv2) (eqRefl _)
        (eqTrans (eqSymm (andEL (weakHead (weakHead assumeHead)))) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        (eqTrans (eqSymm (andEL (weakHead assumeHead))) (weakHead (weakHead (weakHead (weakHead assumeHead))))) hTS) hn hxs hlx
  have hS := impE (impE (impE hAll hNz) hLx) hle
  have h1 := allE_below (lo := 800) (hi := 906) hv0 ys _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (take7_boundIn _ _ _) (take7_boundIn _ _ _))))) hys hS
  simp only [Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
    push7_subst_form _ _ _ hv0 (Or.inl (by decide)), take7_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free xs hv0 ys (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free n hv0 ys (termBelow_not_mem hn (by omega))] at h1
  have h2 := allE_below (lo := 800) (hi := 906) hv1 xy _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (take7_boundIn _ _ _) (take7_boundIn _ _ _)))) hxy h1
  simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte,
    push7_subst_form _ _ _ hv1 (Or.inl (by decide)), take7_subst _ _ _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free xs hv1 xy (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys hv1 xy (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free n hv1 xy (termBelow_not_mem hn (by omega))] at h2
  have h3 := allE_below (lo := 800) (hi := 906) hv2 out _
    (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (take7_boundIn _ _ _) (take7_boundIn _ _ _))) ho h2
  simp only [Form.subst, ↓reduceIte, push7_subst_form _ _ _ hv2 (Or.inl (by decide)), take7_subst _ _ _ hv2 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free xs hv2 out (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys hv2 out (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free xy hv2 out (termBelow_not_mem hxy (by omega)),
    term_subst_of_not_free n hv2 out (termBelow_not_mem hn (by omega))] at h3
  exact impE (impE h3 hP) hT

/-- `j ≤ x → Take7 j (PushRun d x tail) = PushRun d j 0`. -/
theorem take7_pushRun_le {Γ : List Form} {d j x tail full out : Term}
    (hd : TermBelow 800 d) (hj : TermBelow 800 j) (hx : TermBelow 800 x)
    (ht : TermBelow 800 tail) (hf : TermBelow 800 full) (ho : TermBelow 800 out)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (hle : Prov Γ (.le j x)) (hF : Prov Γ (PushRun d x tail full)) (hO : Prov Γ (PushRun d j .zero out)) :
    Prov Γ (Take7 j full out) := by
  let F (j' d' x' : Term) : Form :=
    .imp (.lt .zero d') (.imp (.lt d' radix) (.imp (.le j' x')
      (.all hv0 (.all hv1 (.all hv2 (.imp (PushRun d' x' (.var hv0) (.var hv1)) (.imp (PushRun d' j' .zero (.var hv2)) (Take7 j' (.var hv1) (.var hv2)))))))))
  have hFB : ∀ j' d' x', AllBoundIn 800 906 (F j' d' x') := fun _ _ _ =>
    allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (allBoundIn_le _ _ _ _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (take7_boundIn _ _ _))))))))
  have hFFV : ∀ j' d' x' z, z ∈ (F j' d' x').freeVars → z ∈ j'.vars ∨ z ∈ d'.vars ∨ z ∈ x'.vars := fun _ _ _ z hz => by
    simp only [F, Form.le, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h1 | h2 | h3 | ⟨⟨⟨h4, hn2⟩, hn1⟩, hn0⟩
    · rcases h1 with h1a | h1b; simp [Term.vars] at h1a; exact Or.inr (Or.inl h1b)
    · rcases h2 with h2a | h2b; exact Or.inr (Or.inl h2a); rw [radix, term_vars_num] at h2b; exact nomatch h2b
    · rcases h3 with h3a | h3b; exact Or.inl h3a; exact Or.inr (Or.inr h3b)
    · rcases h4 with h4a | h4b | h4c
      · rcases pushRun_freeVars _ _ _ _ z h4a with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · simp [Term.vars] at h; omega
        · simp [Term.vars] at h; omega
      · rcases pushRun_freeVars _ _ _ _ z h4b with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · simp [Term.vars] at h
        · simp [Term.vars] at h; omega
      · rcases take7_freeVars _ _ _ z h4c with h | h | h
        · exact Or.inl h
        · simp [Term.vars] at h; omega
        · simp [Term.vars] at h; omega
  have hFSub : ∀ j' d' x' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F j' d' x').subst v s = F (j'.subst v s) (d'.subst v s) (x'.subst v s) :=
    fun _ _ _ v hv _ => by
      simp only [F, Form.le, Form.subst, show hv0 ≠ v by omega, show hv1 ≠ v by omega, show hv2 ≠ v by omega, ↓reduceIte,
        radix, term_subst_num, pushRun_subst _ _ _ _ v (by omega), take7_subst _ _ _ v (by omega), Term.subst]
  have hAll := nat_ind_fn2 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI (impI ?_))
    let Δb := [Form.le .zero (.var 711), .lt (.var 710) radix, .lt .zero (.var 710)]
    have hFrB : ∀ u, 800 ≤ u → u ≤ 802 → FreshInCtx u Δb := fun u _ _ =>
      freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp))
          (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega)) (freshInCtx_nil _)))
    refine allI hv0 (hFrB hv0 (by omega) (by omega)) (allI hv1 (hFrB hv1 (by omega) (by omega)) (allI hv2 (hFrB hv2 (by omega) (by omega)) (impI (impI ?_))))
    let Δ0 := [PushRun (.var 710) .zero .zero (.var hv2), PushRun (.var 710) (.var 711) (.var hv0) (.var hv1),
      Form.le .zero (.var 711), .lt (.var 710) radix, .lt .zero (.var 710)]
    have hFr6 : ∀ u, 600 ≤ u → u ≤ 601 → FreshInCtx u Δ0 := fun u _ _ =>
      freshInCtx_cons (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]; omega))
        (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
            (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp))
              (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))
    have hG6 : ∀ u, 600 ≤ u → u ≤ 601 → u ∉ (Take7 .zero (.var hv1) (.var hv2)).freeVars := fun u _ _ =>
      take7_not_free (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE 600 (hFr6 600 (by omega) (by omega)) (hG6 600 (by omega) (by omega)) (ex_eq_var 600 (.var hv1) (by simp [Term.vars])) ?_
    refine exE 601 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr6 601 (by omega) (by omega)))
      (hG6 601 (by omega) (by omega)) (ex_eq_var 601 (.var hv2) (by simp [Term.vars])) ?_
    let Δ1 := Form.eq (.var 601) (.var hv2) :: Form.eq (.var 600) (.var hv1) :: Δ0
    have hO6 : Prov Δ1 (PushRun (.var 710) .zero .zero (.var 601)) :=
      pushRun_congr (to900v 710) (to900 tb0) (to900 tb0) (to900v hv2) (to900v 710) (to900 tb0) (to900 tb0) (to900v 601)
        (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead (weakHead assumeHead))
    have hEq0 : Prov Δ1 (.eq (.var 601) .zero) := pushRun_elim_zero (tbv 710) tb0 (tbv 601) hO6
    exact take7_congr (to900 tb0) (to900v 600) (to900 tb0) (to900 tb0) (to900v hv1) (to900v hv2)
      (eqRefl _) (weakHead assumeHead) (eqTrans (eqSymm hEq0) assumeHead) (take7_zero (tbv 600))) (by
    refine impI (impI (impI ?_))
    let IH := Form.all 710 (.all 711 (F (.var 700) (.var 710) (.var 711)))
    let Δs := [Form.le (.succ (.var 700)) (.var 711), .lt (.var 710) radix, .lt .zero (.var 710), IH]
    have hFrS : ∀ u, 800 ≤ u → u ≤ 802 → FreshInCtx u Δs := fun u _ _ =>
      freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp))
          (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
            (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                 rcases hFFV _ _ _ u hm.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _))))
    refine allI hv0 (hFrS hv0 (by omega) (by omega)) (allI hv1 (hFrS hv1 (by omega) (by omega)) (allI hv2 (hFrS hv2 (by omega) (by omega)) (impI (impI ?_))))
    let Δ0 := [PushRun (.var 710) (.succ (.var 700)) .zero (.var hv2), PushRun (.var 710) (.var 711) (.var hv0) (.var hv1),
      Form.le (.succ (.var 700)) (.var 711), .lt (.var 710) radix, .lt .zero (.var 710), IH]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
        (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp))
              (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
                (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                     rcases hFFV _ _ _ u hm.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _))))))
    have hG : ∀ u, u < 700 → u ∉ (Take7 (.succ (.var 700)) (.var hv1) (.var hv2)).freeVars := fun u hu =>
      take7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE 600 (hFr 600 (by omega)) (hG 600 (by omega)) (ex_eq_var 600 (.var hv0) (by simp [Term.vars])) ?_
    refine exE 601 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr 601 (by omega)))
      (hG 601 (by omega)) (ex_eq_var 601 (.var hv1) (by simp [Term.vars])) ?_
    refine exE 602 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr 602 (by omega))))
      (hG 602 (by omega)) (ex_eq_var 602 (.var hv2) (by simp [Term.vars])) ?_
    let Δ1 := Form.eq (.var 602) (.var hv2) :: Form.eq (.var 601) (.var hv1) :: Form.eq (.var 600) (.var hv0) :: Δ0
    have hFr1 : ∀ u, 603 ≤ u → u ≤ 605 → FreshInCtx u Δ1 := fun u _ _ =>
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr u (by omega))))
    refine casesNat 603 (.var 711) (by simp [Term.vars]) (hFr1 603 (by omega) (by omega)) (hG 603 (by omega)) ?_ ?_
    · have hLe0 : Prov (Form.eq (.var 711) .zero :: Δ1) (.lt (.succ (.var 700)) (.succ .zero)) :=
        ltRwR (.succ (.var 700)) (congrSucc assumeHead) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      exact botE (negE (ltZeroCtx (.var 700)) (ltOfSuccLe hLe0))
    · let Δ2 := Form.eq (.var 711) (.succ (.var 603)) :: Δ1
      have hFr2 : ∀ u, 604 ≤ u → u ≤ 605 → FreshInCtx u Δ2 := fun u _ _ =>
        freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr1 u (by omega) (by omega))
      have hF2 : Prov Δ2 (PushRun (.var 710) (.succ (.var 603)) (.var 600) (.var 601)) :=
        pushRun_congr (to900v 710) (to900v 711) (to900v hv0) (to900v hv1) (to900v 710) (to900 (termBelow_succ (tbv 603))) (to900v 600) (to900v 601)
          (eqRefl _) assumeHead (eqSymm (weakHead (weakHead (weakHead assumeHead)))) (eqSymm (weakHead (weakHead assumeHead)))
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      have hO2 : Prov Δ2 (PushRun (.var 710) (.succ (.var 700)) .zero (.var 602)) :=
        pushRun_congr (to900v 710) (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v hv2)
          (to900v 710) (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v 602)
          (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm (weakHead assumeHead)) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hEF : Prov Δ2 _ := pushRun_elim_succ 604 (by decide) (tbv 710) (tbv 603) (tbv 600) (tbv 601)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ hF2
      refine exE 604 (hFr2 604 (by omega) (by omega)) (hG 604 (by omega)) hEF ?_
      let Δ3 := Form.and (.eq (.var 601) (push7T (.var 710) (.var 604))) (PushRun (.var 710) (.var 603) (.var 600) (.var 604)) :: Δ2
      have hEO : Prov Δ3 _ := pushRun_elim_succ 605 (by decide) (tbv 710) (tbv 700) tb0 (tbv 602)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead hO2)
      refine exE 605 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
        (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr2 605 (by omega) (by omega)))
        (hG 605 (by omega)) hEO ?_
      let Δ4 := Form.and (.eq (.var 602) (push7T (.var 710) (.var 605))) (PushRun (.var 710) (.var 700) .zero (.var 605)) :: Δ3
      have hLe700 : Prov Δ4 (.le (.var 700) (.var 603)) :=
        ltOfSuccLe (ltRwR (.succ (.var 700)) (congrSucc (weakHead (weakHead assumeHead)))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
      have hIH : Prov Δ4 (F (.var 700) (.var 710) (.var 603)) :=
        inst_all_fn2 (fun d' x' => F (.var 700) d' x') (fun _ _ => hFB _ _ _)
          (fun z hz => by rcases hFFV _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ v hv s => by rw [hFSub _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
          (tbv 710) (tbv 603)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
      have hPos4 : Prov Δ4 (.lt .zero (.var 710)) :=
        weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
      have hLt4 : Prov Δ4 (.lt (.var 710) radix) :=
        weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      have hIHAll := impE (impE (impE hIH hPos4) hLt4) hLe700
      have hI1 := allE_below (lo := 800) (hi := 906) hv0 (.var 600) _
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (take7_boundIn _ _ _)))))
        (tbv 600) hIHAll
      simp only [Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
        pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)), take7_subst _ _ _ hv0 (Or.inl (by decide)),
        Term.subst, show (710 : Nat) ≠ hv0 by decide, show (603 : Nat) ≠ hv0 by decide, show (700 : Nat) ≠ hv0 by decide] at hI1
      have hI2 := allE_below (lo := 800) (hi := 906) hv1 (.var 604) _
        (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (take7_boundIn _ _ _))))
        (tbv 604) hI1
      simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte,
        pushRun_subst _ _ _ _ hv1 (Or.inl (by decide)), take7_subst _ _ _ hv1 (Or.inl (by decide)),
        Term.subst, show (710 : Nat) ≠ hv1 by decide, show (603 : Nat) ≠ hv1 by decide, show (600 : Nat) ≠ hv1 by decide, show (700 : Nat) ≠ hv1 by decide] at hI2
      have hI3 := allE_below (lo := 800) (hi := 906) hv2 (.var 605) _
        (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (take7_boundIn _ _ _))) (tbv 605) hI2
      simp only [Form.subst, ↓reduceIte, pushRun_subst _ _ _ _ hv2 (Or.inl (by decide)), take7_subst _ _ _ hv2 (Or.inl (by decide)),
        Term.subst, show (710 : Nat) ≠ hv2 by decide, show (603 : Nat) ≠ hv2 by decide, show (600 : Nat) ≠ hv2 by decide,
        show (604 : Nat) ≠ hv2 by decide, show (700 : Nat) ≠ hv2 by decide] at hI3
      have hT604 : Prov Δ4 (Take7 (.var 700) (.var 604) (.var 605)) :=
        impE (impE hI3 (andER (weakHead assumeHead))) (andER assumeHead)
      have hTS : Prov Δ4 (Take7 (.succ (.var 700)) (push7T (.var 710) (.var 604)) (push7T (.var 710) (.var 605))) :=
        take7_succ_cons (tbv 700) (tbv 710) (tbv 604) (tbv 605) hPos4 hLt4 hT604
      exact take7_congr (to900 (termBelow_succ (tbv 700))) (to900 (termBelow_push7T (tbv 710) (tbv 604))) (to900 (termBelow_push7T (tbv 710) (tbv 605)))
        (to900 (termBelow_succ (tbv 700))) (to900v hv1) (to900v hv2) (eqRefl _)
        (eqTrans (eqSymm (andEL (weakHead assumeHead))) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        (eqTrans (eqSymm (andEL assumeHead)) (weakHead (weakHead (weakHead assumeHead)))) hTS) hj hd hx
  have hS := impE (impE (impE hAll hpos) hlt) hle
  have h1 := allE_below (lo := 800) (hi := 906) hv0 tail _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (take7_boundIn _ _ _))))) ht hS
  simp only [Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
    pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)), take7_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free d hv0 tail (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free x hv0 tail (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free j hv0 tail (termBelow_not_mem hj (by omega))] at h1
  have h2 := allE_below (lo := 800) (hi := 906) hv1 full _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (take7_boundIn _ _ _)))) hf h1
  simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte,
    pushRun_subst _ _ _ _ hv1 (Or.inl (by decide)), take7_subst _ _ _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free d hv1 full (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free x hv1 full (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free tail hv1 full (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free j hv1 full (termBelow_not_mem hj (by omega))] at h2
  have h3 := allE_below (lo := 800) (hi := 906) hv2 out _
    (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (take7_boundIn _ _ _))) ho h2
  simp only [Form.subst, ↓reduceIte, pushRun_subst _ _ _ _ hv2 (Or.inl (by decide)), take7_subst _ _ _ hv2 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free d hv2 out (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free x hv2 out (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free tail hv2 out (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free full hv2 out (termBelow_not_mem hf (by omega)),
    term_subst_of_not_free j hv2 out (termBelow_not_mem hj (by omega))] at h3
  exact impE (impE h3 hF) hO

/-- `Take7 (x + 1 + j') (PushRun d x (P :: tail)) = PushRun d x (P :: Take7 j' tail)`. -/
theorem take7_pushRun_gt {Γ : List Form} {d x j' tail full tk out : Term}
    (hd : TermBelow 800 d) (hx : TermBelow 800 x) (hj : TermBelow 800 j')
    (ht : TermBelow 800 tail) (hf : TermBelow 800 full) (htk : TermBelow 800 tk) (ho : TermBelow 800 out)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (hF : Prov Γ (PushRun d x (push7 dP tail) full)) (hTk : Prov Γ (Take7 j' tail tk))
    (hO : Prov Γ (PushRun d x (push7 dP tk) out)) :
    Prov Γ (Take7 (.add (.succ x) j') full out) := by
  let F (x' d' j'' : Term) : Form :=
    .imp (.lt .zero d') (.imp (.lt d' radix)
      (.all hv0 (.all hv1 (.all hv2 (.all hv3
        (.imp (PushRun d' x' (push7 dP (.var hv0)) (.var hv1))
        (.imp (Take7 j'' (.var hv0) (.var hv2))
        (.imp (PushRun d' x' (push7 dP (.var hv2)) (.var hv3))
              (Take7 (.add (.succ x') j'') (.var hv1) (.var hv3))))))))))
  have hFB : ∀ x' d' j'', AllBoundIn 800 906 (F x' d' j'') := fun _ _ _ =>
    allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (allBoundIn_lt _ _ _ _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (pushRun_boundIn _ _ _ _)
          (allBoundIn_imp (take7_boundIn _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (take7_boundIn _ _ _)))))))))
  have hFFV : ∀ x' d' j'' z, z ∈ (F x' d' j'').freeVars → z ∈ x'.vars ∨ z ∈ d'.vars ∨ z ∈ j''.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h1 | h2 | ⟨⟨⟨⟨h3, hn3⟩, hn2⟩, hn1⟩, hn0⟩
    · rcases h1 with h1a | h1b; simp [Term.vars] at h1a; exact Or.inr (Or.inl h1b)
    · rcases h2 with h2a | h2b; exact Or.inr (Or.inl h2a); rw [radix, term_vars_num] at h2b; exact nomatch h2b
    · rcases h3 with h3a | h3b | h3c | h3d
      · rcases pushRun_freeVars _ _ _ _ z h3a with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · simp [push7, radix, Term.vars, term_vars_num] at h; omega
        · simp [Term.vars] at h; omega
      · rcases take7_freeVars _ _ _ z h3b with h | h | h
        · exact Or.inr (Or.inr h)
        · simp [Term.vars] at h; omega
        · simp [Term.vars] at h; omega
      · rcases pushRun_freeVars _ _ _ _ z h3c with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · simp [push7, radix, Term.vars, term_vars_num] at h; omega
        · simp [Term.vars] at h; omega
      · rcases take7_freeVars _ _ _ z h3d with h | h | h
        · simp only [Term.vars, List.mem_append] at h
          rcases h with ha | hb; exact Or.inl ha; exact Or.inr (Or.inr hb)
        · simp [Term.vars] at h; omega
        · simp [Term.vars] at h; omega
  have hFSub : ∀ x' d' j'' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x' d' j'').subst v s = F (x'.subst v s) (d'.subst v s) (j''.subst v s) :=
    fun _ _ _ v hv _ => by
      simp only [F, Form.subst, show hv0 ≠ v by omega, show hv1 ≠ v by omega, show hv2 ≠ v by omega, show hv3 ≠ v by omega, ↓reduceIte,
        radix, term_subst_num, push7_subst, pushRun_subst _ _ _ _ v (by omega), take7_subst _ _ _ v (by omega), Term.subst]
  have hAll := nat_ind_fn2 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI ?_)
    let Δb : List Form := [.lt (.var 710) radix, .lt .zero (.var 710)]
    have hFrB : ∀ u, 800 ≤ u → u ≤ 803 → FreshInCtx u Δb := fun u _ _ =>
      freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp))
        (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega)) (freshInCtx_nil _))
    refine allI hv0 (hFrB hv0 (by omega) (by omega)) (allI hv1 (hFrB hv1 (by omega) (by omega))
      (allI hv2 (hFrB hv2 (by omega) (by omega)) (allI hv3 (hFrB hv3 (by omega) (by omega)) (impI (impI (impI ?_))))))
    let Δ0 := [PushRun (.var 710) .zero (push7 dP (.var hv2)) (.var hv3), Take7 (.var 711) (.var hv0) (.var hv2),
      PushRun (.var 710) .zero (push7 dP (.var hv0)) (.var hv1), .lt (.var 710) radix, .lt .zero (.var 710)]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
        (freshInCtx_cons (take7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
            (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp))
              (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))
    have hG : ∀ u, u < 700 → u ∉ (Take7 (.add (.succ .zero) (.var 711)) (.var hv1) (.var hv3)).freeVars := fun u hu =>
      take7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE 600 (hFr 600 (by omega)) (hG 600 (by omega)) (ex_eq_var 600 (.var hv0) (by simp [Term.vars])) ?_
    refine exE 601 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr 601 (by omega)))
      (hG 601 (by omega)) (ex_eq_var 601 (.var hv1) (by simp [Term.vars])) ?_
    refine exE 602 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr 602 (by omega))))
      (hG 602 (by omega)) (ex_eq_var 602 (.var hv2) (by simp [Term.vars])) ?_
    refine exE 603 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr 603 (by omega)))))
      (hG 603 (by omega)) (ex_eq_var 603 (.var hv3) (by simp [Term.vars])) ?_
    let Δ1 := Form.eq (.var 603) (.var hv3) :: Form.eq (.var 602) (.var hv2) :: Form.eq (.var 601) (.var hv1) :: Form.eq (.var 600) (.var hv0) :: Δ0
    have hF6 : Prov Δ1 (PushRun (.var 710) .zero (push7 dP (.var 600)) (.var 601)) :=
      pushRun_congr (to900v 710) (to900 tb0) (termOutside_push7 dP (to900v hv0)) (to900v hv1)
        (to900v 710) (to900 tb0) (to900 (termBelow_push7 dP (tbv 600))) (to900v 601)
        (eqRefl _) (eqRefl _) (push7_congr dP (eqSymm (weakHead (weakHead (weakHead assumeHead))))) (eqSymm (weakHead (weakHead assumeHead)))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    have hTk6 : Prov Δ1 (Take7 (.var 711) (.var 600) (.var 602)) :=
      take7_congr (to900v 711) (to900v hv0) (to900v hv2) (to900v 711) (to900v 600) (to900v 602)
        (eqRefl _) (eqSymm (weakHead (weakHead (weakHead assumeHead)))) (eqSymm (weakHead assumeHead))
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    have hO6 : Prov Δ1 (PushRun (.var 710) .zero (push7 dP (.var 602)) (.var 603)) :=
      pushRun_congr (to900v 710) (to900 tb0) (termOutside_push7 dP (to900v hv2)) (to900v hv3)
        (to900v 710) (to900 tb0) (to900 (termBelow_push7 dP (tbv 602))) (to900v 603)
        (eqRefl _) (eqRefl _) (push7_congr dP (eqSymm (weakHead assumeHead))) (eqSymm assumeHead)
        (weakHead (weakHead (weakHead (weakHead assumeHead))))
    have hEqF : Prov Δ1 (.eq (.var 601) (push7 dP (.var 600))) := pushRun_elim_zero (tbv 710) (termBelow_push7 dP (tbv 600)) (tbv 601) hF6
    have hEqO : Prov Δ1 (.eq (.var 603) (push7 dP (.var 602))) := pushRun_elim_zero (tbv 710) (termBelow_push7 dP (tbv 602)) (tbv 603) hO6
    have hTP : Prov Δ1 (Take7 (.succ (.var 711)) (push7 dP (.var 600)) (push7 dP (.var 602))) :=
      take7_succ_cons_num (d := dP) (by decide) (by decide) (tbv 711) (tbv 600) (tbv 602) hTk6
    have hEqN : Prov Δ1 (.eq (.succ (.var 711)) (.add (.succ .zero) (.var 711))) :=
      eqSymm (eqTrans (succAdd .zero (.var 711)) (congrSucc (zeroAdd (.var 711))))
    exact take7_congr (to900 (termBelow_succ (tbv 711))) (to900 (termBelow_push7 dP (tbv 600))) (to900 (termBelow_push7 dP (tbv 602)))
      (to900 (termBelow_add (termBelow_succ tb0) (tbv 711))) (to900v hv1) (to900v hv3)
      hEqN (eqTrans (eqSymm hEqF) (weakHead (weakHead assumeHead))) (eqTrans (eqSymm hEqO) assumeHead) hTP) (by
    refine impI (impI ?_)
    let IH := Form.all 710 (.all 711 (F (.var 700) (.var 710) (.var 711)))
    let Δs := [.lt (.var 710) radix, .lt .zero (.var 710), IH]
    have hFrS : ∀ u, 800 ≤ u → u ≤ 803 → FreshInCtx u Δs := fun u _ _ =>
      freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp))
        (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
          (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                               rcases hFFV _ _ _ u hm.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)))
    refine allI hv0 (hFrS hv0 (by omega) (by omega)) (allI hv1 (hFrS hv1 (by omega) (by omega))
      (allI hv2 (hFrS hv2 (by omega) (by omega)) (allI hv3 (hFrS hv3 (by omega) (by omega)) (impI (impI (impI ?_))))))
    let Δ0 := [PushRun (.var 710) (.succ (.var 700)) (push7 dP (.var hv2)) (.var hv3), Take7 (.var 711) (.var hv0) (.var hv2),
      PushRun (.var 710) (.succ (.var 700)) (push7 dP (.var hv0)) (.var hv1), .lt (.var 710) radix, .lt .zero (.var 710), IH]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
        (freshInCtx_cons (take7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
            (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp))
              (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
                (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                     rcases hFFV _ _ _ u hm.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _))))))
    have hG : ∀ u, u < 700 → u ∉ (Take7 (.add (.succ (.succ (.var 700))) (.var 711)) (.var hv1) (.var hv3)).freeVars := fun u hu =>
      take7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE 600 (hFr 600 (by omega)) (hG 600 (by omega)) (ex_eq_var 600 (.var hv0) (by simp [Term.vars])) ?_
    refine exE 601 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr 601 (by omega)))
      (hG 601 (by omega)) (ex_eq_var 601 (.var hv1) (by simp [Term.vars])) ?_
    refine exE 602 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr 602 (by omega))))
      (hG 602 (by omega)) (ex_eq_var 602 (.var hv2) (by simp [Term.vars])) ?_
    refine exE 603 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr 603 (by omega)))))
      (hG 603 (by omega)) (ex_eq_var 603 (.var hv3) (by simp [Term.vars])) ?_
    let Δ1 := Form.eq (.var 603) (.var hv3) :: Form.eq (.var 602) (.var hv2) :: Form.eq (.var 601) (.var hv1) :: Form.eq (.var 600) (.var hv0) :: Δ0
    have hFr1 : ∀ u, 604 ≤ u → u ≤ 605 → FreshInCtx u Δ1 := fun u _ _ =>
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr u (by omega)))))
    have hF6 : Prov Δ1 (PushRun (.var 710) (.succ (.var 700)) (push7 dP (.var 600)) (.var 601)) :=
      pushRun_congr (to900v 710) (to900 (termBelow_succ (tbv 700))) (termOutside_push7 dP (to900v hv0)) (to900v hv1)
        (to900v 710) (to900 (termBelow_succ (tbv 700))) (to900 (termBelow_push7 dP (tbv 600))) (to900v 601)
        (eqRefl _) (eqRefl _) (push7_congr dP (eqSymm (weakHead (weakHead (weakHead assumeHead))))) (eqSymm (weakHead (weakHead assumeHead)))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    have hTk6 : Prov Δ1 (Take7 (.var 711) (.var 600) (.var 602)) :=
      take7_congr (to900v 711) (to900v hv0) (to900v hv2) (to900v 711) (to900v 600) (to900v 602)
        (eqRefl _) (eqSymm (weakHead (weakHead (weakHead assumeHead)))) (eqSymm (weakHead assumeHead))
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    have hO6 : Prov Δ1 (PushRun (.var 710) (.succ (.var 700)) (push7 dP (.var 602)) (.var 603)) :=
      pushRun_congr (to900v 710) (to900 (termBelow_succ (tbv 700))) (termOutside_push7 dP (to900v hv2)) (to900v hv3)
        (to900v 710) (to900 (termBelow_succ (tbv 700))) (to900 (termBelow_push7 dP (tbv 602))) (to900v 603)
        (eqRefl _) (eqRefl _) (push7_congr dP (eqSymm (weakHead assumeHead))) (eqSymm assumeHead)
        (weakHead (weakHead (weakHead (weakHead assumeHead))))
    have hEF : Prov Δ1 _ := pushRun_elim_succ 604 (by decide) (tbv 710) (tbv 700) (termBelow_push7 dP (tbv 600)) (tbv 601)
      ⟨by simp [Term.vars], by simp [Term.vars], not_mem_push7 (by simp [Term.vars]), by simp [Term.vars]⟩ hF6
    refine exE 604 (hFr1 604 (by omega) (by omega)) (hG 604 (by omega)) hEF ?_
    let Δ2 := Form.and (.eq (.var 601) (push7T (.var 710) (.var 604))) (PushRun (.var 710) (.var 700) (push7 dP (.var 600)) (.var 604)) :: Δ1
    have hEO : Prov Δ2 _ := pushRun_elim_succ 605 (by decide) (tbv 710) (tbv 700) (termBelow_push7 dP (tbv 602)) (tbv 603)
      ⟨by simp [Term.vars], by simp [Term.vars], not_mem_push7 (by simp [Term.vars]), by simp [Term.vars]⟩ (weakHead hO6)
    refine exE 605 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
      (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars])))
      (hFr1 605 (by omega) (by omega))) (hG 605 (by omega)) hEO ?_
    let Δ3 := Form.and (.eq (.var 603) (push7T (.var 710) (.var 605))) (PushRun (.var 710) (.var 700) (push7 dP (.var 602)) (.var 605)) :: Δ2
    have hIH : Prov Δ3 (F (.var 700) (.var 710) (.var 711)) :=
      inst_all_fn2 (fun d' j'' => F (.var 700) d' j'') (fun _ _ => hFB _ _ _)
        (fun z hz => by rcases hFFV _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ v hv s => by rw [hFSub _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
        (tbv 710) (tbv 711)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
    have hPos3 : Prov Δ3 (.lt .zero (.var 710)) :=
      weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
    have hLt3 : Prov Δ3 (.lt (.var 710) radix) :=
      weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
    have hIHAll := impE (impE hIH hPos3) hLt3
    have hI1 := allE_below (lo := 800) (hi := 906) hv0 (.var 600) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (take7_boundIn _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (take7_boundIn _ _ _)))))))
      (tbv 600) hIHAll
    simp only [Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, show hv3 ≠ hv0 by decide, ↓reduceIte,
      push7_subst, pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)), take7_subst _ _ _ hv0 (Or.inl (by decide)),
      Term.subst, show (710 : Nat) ≠ hv0 by decide, show (700 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide] at hI1
    have hI2 := allE_below (lo := 800) (hi := 906) hv1 (.var 604) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (take7_boundIn _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (take7_boundIn _ _ _))))))
      (tbv 604) hI1
    simp only [Form.subst, show hv2 ≠ hv1 by decide, show hv3 ≠ hv1 by decide, ↓reduceIte,
      push7_subst, pushRun_subst _ _ _ _ hv1 (Or.inl (by decide)), take7_subst _ _ _ hv1 (Or.inl (by decide)),
      Term.subst, show (710 : Nat) ≠ hv1 by decide, show (700 : Nat) ≠ hv1 by decide, show (711 : Nat) ≠ hv1 by decide, show (600 : Nat) ≠ hv1 by decide] at hI2
    have hI3 := allE_below (lo := 800) (hi := 906) hv2 (.var 602) _
      (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (take7_boundIn _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (take7_boundIn _ _ _)))))
      (tbv 602) hI2
    simp only [Form.subst, show hv3 ≠ hv2 by decide, ↓reduceIte,
      push7_subst, pushRun_subst _ _ _ _ hv2 (Or.inl (by decide)), take7_subst _ _ _ hv2 (Or.inl (by decide)),
      Term.subst, show (710 : Nat) ≠ hv2 by decide, show (700 : Nat) ≠ hv2 by decide, show (711 : Nat) ≠ hv2 by decide,
      show (600 : Nat) ≠ hv2 by decide, show (604 : Nat) ≠ hv2 by decide] at hI3
    have hI4 := allE_below (lo := 800) (hi := 906) hv3 (.var 605) _
      (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (take7_boundIn _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (take7_boundIn _ _ _))))
      (tbv 605) hI3
    simp only [Form.subst, ↓reduceIte, push7_subst, pushRun_subst _ _ _ _ hv3 (Or.inl (by decide)), take7_subst _ _ _ hv3 (Or.inl (by decide)),
      Term.subst, show (710 : Nat) ≠ hv3 by decide, show (700 : Nat) ≠ hv3 by decide, show (711 : Nat) ≠ hv3 by decide,
      show (600 : Nat) ≠ hv3 by decide, show (604 : Nat) ≠ hv3 by decide, show (602 : Nat) ≠ hv3 by decide] at hI4
    have hT604 : Prov Δ3 (Take7 (.add (.succ (.var 700)) (.var 711)) (.var 604) (.var 605)) :=
      impE (impE (impE hI4 (andER (weakHead assumeHead))) (weakHead (weakHead hTk6))) (andER assumeHead)
    have hTS : Prov Δ3 (Take7 (.succ (.add (.succ (.var 700)) (.var 711))) (push7T (.var 710) (.var 604)) (push7T (.var 710) (.var 605))) :=
      take7_succ_cons (termBelow_add (termBelow_succ (tbv 700)) (tbv 711)) (tbv 710) (tbv 604) (tbv 605) hPos3 hLt3 hT604
    exact take7_congr (to900 (termBelow_succ (termBelow_add (termBelow_succ (tbv 700)) (tbv 711))))
      (to900 (termBelow_push7T (tbv 710) (tbv 604))) (to900 (termBelow_push7T (tbv 710) (tbv 605)))
      (to900 (termBelow_add (termBelow_succ (termBelow_succ (tbv 700))) (tbv 711))) (to900v hv1) (to900v hv3)
      (eqSymm (succAdd (.succ (.var 700)) (.var 711)))
      (eqTrans (eqSymm (andEL (weakHead assumeHead))) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      (eqTrans (eqSymm (andEL assumeHead)) (weakHead (weakHead assumeHead))) hTS) hx hd hj
  have hS := impE (impE hAll hpos) hlt
  have h1 := allE_below (lo := 800) (hi := 906) hv0 tail _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (take7_boundIn _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (take7_boundIn _ _ _))))))) ht hS
  simp only [Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, show hv3 ≠ hv0 by decide, ↓reduceIte,
    push7_subst, pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)), take7_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free d hv0 tail (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free x hv0 tail (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free j' hv0 tail (termBelow_not_mem hj (by omega))] at h1
  have h2 := allE_below (lo := 800) (hi := 906) hv1 full _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (take7_boundIn _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (take7_boundIn _ _ _)))))) hf h1
  simp only [Form.subst, show hv2 ≠ hv1 by decide, show hv3 ≠ hv1 by decide, ↓reduceIte,
    push7_subst, pushRun_subst _ _ _ _ hv1 (Or.inl (by decide)), take7_subst _ _ _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free d hv1 full (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free x hv1 full (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free tail hv1 full (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free j' hv1 full (termBelow_not_mem hj (by omega))] at h2
  have h3 := allE_below (lo := 800) (hi := 906) hv2 tk _
    (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (take7_boundIn _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (take7_boundIn _ _ _))))) htk h2
  simp only [Form.subst, show hv3 ≠ hv2 by decide, ↓reduceIte,
    push7_subst, pushRun_subst _ _ _ _ hv2 (Or.inl (by decide)), take7_subst _ _ _ hv2 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free d hv2 tk (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free x hv2 tk (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free tail hv2 tk (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free full hv2 tk (termBelow_not_mem hf (by omega)),
    term_subst_of_not_free j' hv2 tk (termBelow_not_mem hj (by omega))] at h3
  have h4 := allE_below (lo := 800) (hi := 906) hv3 out _
    (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (take7_boundIn _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (take7_boundIn _ _ _)))) ho h3
  simp only [Form.subst, ↓reduceIte, push7_subst, pushRun_subst _ _ _ _ hv3 (Or.inl (by decide)), take7_subst _ _ _ hv3 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free d hv3 out (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free x hv3 out (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free tail hv3 out (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free full hv3 out (termBelow_not_mem hf (by omega)),
    term_subst_of_not_free tk hv3 out (termBelow_not_mem htk (by omega)),
    term_subst_of_not_free j' hv3 out (termBelow_not_mem hj (by omega))] at h4
  exact impE (impE (impE h4 hF) hTk) hO

/-! ## 2. `Paid7 (n q q1 q2)`: Paid Queue Rotations & Periodic Tiling Law -/

/-- Combined pure Horn definition for `Snoc7` (tag 0) and `Paid7` (tag 1):
    - Tag 0 (`Snoc7 xs d out`, for `0 < d < 7`): appends single digit `d` to the right of `xs`.
    - Tag 1 (`Paid7 n q q1 q2`): `n` paid rotations of queue `q` yielding `(q1, q2)`. -/
def paid7Body : HornBody :=
  .or (.or (.ex hv0 (.pure (.and (.eq (.var hornV) (tagT 0 (tup3 .zero (.var hv0) (push7T (.var hv0) .zero))))
                                 (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix)))))
           (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
              (.and (.pure (.and (.eq (.var hornV) (tagT 0 (tup3 (push7T (.var hv0) (.var hv1)) (.var hv2) (push7T (.var hv0) (.var hv3)))))
                                 (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix))))
                    (.req (tagT 0 (tup3 (.var hv1) (.var hv2) (.var hv3))))))))))
  (.or (.ex hv0 (.pure (.eq (.var hornV) (tagT 1 (tup4 .zero (.var hv0) (.var hv0) .zero)))))
  (.or (.ex hv0 (.pure (.eq (.var hornV) (tagT 1 (tup4 (.succ (.var hv0)) .zero .zero .zero)))))
       (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6
          (.and (.pure (.and (.eq (.var hornV) (tagT 1 (tup4 (.succ (.var hv0)) (push7T (.var hv1) (.var hv2)) (.var hv3) (.var hv4))))
                             (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix))))
                (.and (.req (tagT 0 (tup3 (.var hv2) (.var hv1) (.var hv5))))
                (.and (.req (tagT 1 (tup4 (.var hv0) (.var hv5) (.var hv3) (.var hv6))))
                      (.req (tagT 0 (tup3 (.var hv6) (.var hv1) (.var hv4))))))))))))))))

theorem paid7Body_valid : paid7Body.Valid [] :=
  ⟨⟨⟨by decide, by decide, by decide, valid_pure_qf rfl (by decide)⟩,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    valid_pure_qf rfl (by decide), valid_req (by decide)⟩,
   ⟨by decide, by decide, by decide, valid_pure_qf rfl (by decide)⟩,
   ⟨by decide, by decide, by decide, valid_pure_qf rfl (by decide)⟩,
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide,
   valid_pure_qf rfl (by decide), valid_req (by decide), valid_req (by decide), valid_req (by decide)⟩

def Snoc7 (xs d out : Term) : Form := hornDerivable paid7Body (tagT 0 (tup3 xs d out))
def Paid7 (n q q1 q2 : Term) : Form := hornDerivable paid7Body (tagT 1 (tup4 n q q1 q2))

theorem snoc7_boundIn (xs d out : Term) : AllBoundIn 800 906 (Snoc7 xs d out) :=
  hornDerivable_boundIn paid7Body_valid _
theorem paid7_boundIn (n q q1 q2 : Term) : AllBoundIn 800 906 (Paid7 n q q1 q2) :=
  hornDerivable_boundIn paid7Body_valid _

theorem snoc7_freeVars (xs d out : Term) (u : Nat) (h : u ∈ (Snoc7 xs d out).freeVars) :
    u ∈ xs.vars ∨ u ∈ d.vars ∨ u ∈ out.vars :=
  mem_tup3_vars (mem_tagT_vars (hornDerivable_freeVars paid7Body_valid (tagT 0 (tup3 xs d out)) u h))
theorem snoc7_not_free {xs d out : Term} {u : Nat} (h1 : u ∉ xs.vars) (h2 : u ∉ d.vars) (h3 : u ∉ out.vars) :
    u ∉ (Snoc7 xs d out).freeVars := fun hm => by
  rcases snoc7_freeVars xs d out u hm with h | h | h; exact h1 h; exact h2 h; exact h3 h

theorem paid7_freeVars (n q q1 q2 : Term) (u : Nat) (h : u ∈ (Paid7 n q q1 q2).freeVars) :
    u ∈ n.vars ∨ u ∈ q.vars ∨ u ∈ q1.vars ∨ u ∈ q2.vars :=
  mem_tup4_vars (mem_tagT_vars (hornDerivable_freeVars paid7Body_valid (tagT 1 (tup4 n q q1 q2)) u h))
theorem paid7_not_free {n q q1 q2 : Term} {u : Nat}
    (h1 : u ∉ n.vars) (h2 : u ∉ q.vars) (h3 : u ∉ q1.vars) (h4 : u ∉ q2.vars) :
    u ∉ (Paid7 n q q1 q2).freeVars := fun hm => by
  rcases paid7_freeVars n q q1 q2 u hm with h | h | h | h; exact h1 h; exact h2 h; exact h3 h; exact h4 h

theorem snoc7_subst (xs d out : Term) (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (Snoc7 xs d out).subst v s = Snoc7 (xs.subst v s) (d.subst v s) (out.subst v s) := by
  unfold Snoc7; rw [hornDerivable_subst paid7Body_valid (tagT 0 (tup3 xs d out)) hv s, tagT_subst, tup3_subst]
theorem paid7_subst (n q q1 q2 : Term) (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (Paid7 n q q1 q2).subst v s = Paid7 (n.subst v s) (q.subst v s) (q1.subst v s) (q2.subst v s) := by
  unfold Paid7; rw [hornDerivable_subst paid7Body_valid (tagT 1 (tup4 n q q1 q2)) hv s, tagT_subst, tup4_subst]

private theorem paid7_eval_subst (t : Term) :
    (paid7Body.eval (hornDerivable paid7Body)).subst hornV t =
    .or (.or (.ex hv0 (.and (.eq t (tagT 0 (tup3 .zero (.var hv0) (push7T (.var hv0) .zero))))
                            (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
                (.and (.and (.eq t (tagT 0 (tup3 (push7T (.var hv0) (.var hv1)) (.var hv2) (push7T (.var hv0) (.var hv3)))))
                            (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix)))
                      (Snoc7 (.var hv1) (.var hv2) (.var hv3))))))))
    (.or (.ex hv0 (.eq t (tagT 1 (tup4 .zero (.var hv0) (.var hv0) .zero))))
    (.or (.ex hv0 (.eq t (tagT 1 (tup4 (.succ (.var hv0)) .zero .zero .zero))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6
            (.and (.and (.eq t (tagT 1 (tup4 (.succ (.var hv0)) (push7T (.var hv1) (.var hv2)) (.var hv3) (.var hv4))))
                        (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix)))
                  (.and (Snoc7 (.var hv2) (.var hv1) (.var hv5))
                  (.and (Paid7 (.var hv0) (.var hv5) (.var hv3) (.var hv6))
                        (Snoc7 (.var hv6) (.var hv1) (.var hv4)))))))))))))) := by
  change (Form.or (.or (.ex hv0 (.and (.eq (.var hornV) (tagT 0 (tup3 .zero (.var hv0) (push7T (.var hv0) .zero))))
                                      (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix))))
                       (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
                          (.and (.and (.eq (.var hornV) (tagT 0 (tup3 (push7T (.var hv0) (.var hv1)) (.var hv2) (push7T (.var hv0) (.var hv3)))))
                                      (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix)))
                                (hornDerivable paid7Body (tagT 0 (tup3 (.var hv1) (.var hv2) (.var hv3))))))))))
    (.or (.ex hv0 (.eq (.var hornV) (tagT 1 (tup4 .zero (.var hv0) (.var hv0) .zero))))
    (.or (.ex hv0 (.eq (.var hornV) (tagT 1 (tup4 (.succ (.var hv0)) .zero .zero .zero))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6
            (.and (.and (.eq (.var hornV) (tagT 1 (tup4 (.succ (.var hv0)) (push7T (.var hv1) (.var hv2)) (.var hv3) (.var hv4))))
                        (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix)))
                  (.and (hornDerivable paid7Body (tagT 0 (tup3 (.var hv2) (.var hv1) (.var hv5))))
                  (.and (hornDerivable paid7Body (tagT 1 (tup4 (.var hv0) (.var hv5) (.var hv3) (.var hv6))))
                        (hornDerivable paid7Body (tagT 0 (tup3 (.var hv6) (.var hv1) (.var hv4))))))))))))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst, tagT_subst, tup3_subst, push7T_subst, radix, term_subst_num, Term.subst,
    show hv0 ≠ hornV by decide, show hv1 ≠ hornV by decide, show hv2 ≠ hornV by decide,
    show hv3 ≠ hornV by decide, show hv4 ≠ hornV by decide, show hv5 ≠ hornV by decide, show hv6 ≠ hornV by decide, ↓reduceIte,
    hornDerivable_subst paid7Body_valid (tagT 0 (tup3 (.var hv1) (.var hv2) (.var hv3))) (x := hornV) (Or.inl (by decide)),
    hornDerivable_subst paid7Body_valid (tagT 0 (tup3 (.var hv2) (.var hv1) (.var hv5))) (x := hornV) (Or.inl (by decide)),
    hornDerivable_subst paid7Body_valid (tagT 1 (tup4 (.var hv0) (.var hv5) (.var hv3) (.var hv6))) (x := hornV) (Or.inl (by decide)),
    hornDerivable_subst paid7Body_valid (tagT 0 (tup3 (.var hv6) (.var hv1) (.var hv4))) (x := hornV) (Or.inl (by decide))]
  rfl

theorem snoc7_congr {Γ : List Form} {x1 d1 o1 x2 d2 o2 : Term}
    (hx1 : TermOutside 900 906 x1) (hd1 : TermOutside 900 906 d1) (ho1 : TermOutside 900 906 o1)
    (hx2 : TermOutside 900 906 x2) (hd2 : TermOutside 900 906 d2) (ho2 : TermOutside 900 906 o2)
    (ex : Prov Γ (.eq x1 x2)) (ed : Prov Γ (.eq d1 d2)) (eo : Prov Γ (.eq o1 o2))
    (h : Prov Γ (Snoc7 x1 d1 o1)) : Prov Γ (Snoc7 x2 d2 o2) :=
  hornDerivable_congr_any paid7Body_valid (termOutside_tagT 0 (termOutside_tup3 hx1 hd1 ho1))
    (termOutside_tagT 0 (termOutside_tup3 hx2 hd2 ho2)) (tagT_congr 0 (tup3_congr ex ed eo)) h

theorem paid7_congr {Γ : List Form} {n1 q1 a1 b1 n2 q2 a2 b2 : Term}
    (hn1 : TermOutside 900 906 n1) (hq1 : TermOutside 900 906 q1) (ha1 : TermOutside 900 906 a1) (hb1 : TermOutside 900 906 b1)
    (hn2 : TermOutside 900 906 n2) (hq2 : TermOutside 900 906 q2) (ha2 : TermOutside 900 906 a2) (hb2 : TermOutside 900 906 b2)
    (en : Prov Γ (.eq n1 n2)) (eq_ : Prov Γ (.eq q1 q2)) (ea : Prov Γ (.eq a1 a2)) (eb : Prov Γ (.eq b1 b2))
    (h : Prov Γ (Paid7 n1 q1 a1 b1)) : Prov Γ (Paid7 n2 q2 a2 b2) :=
  hornDerivable_congr_any paid7Body_valid (termOutside_tagT 1 (termOutside_tup4 hn1 hq1 ha1 hb1))
    (termOutside_tagT 1 (termOutside_tup4 hn2 hq2 ha2 hb2)) (tagT_congr 1 (tup4_congr en eq_ ea eb)) h

theorem snoc7_nil {Γ : List Form} {d : Term} (hd : TermBelow 800 d)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix)) :
    Prov Γ (Snoc7 .zero d (push7T d .zero)) := by
  apply horn_intro paid7Body_valid (termBelow_tagT 0 (termBelow_tup3 tb0 hd (termBelow_push7T hd tb0)))
  rw [paid7_eval_subst]; apply orIL; apply orIL
  refine exI_below hv0 d _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _))) hd ?_
  simp only [Form.and, Form.subst, tagT_subst, tup3_subst, push7T_subst, radix, term_subst_num, Term.subst, ↓reduceIte,
    term_subst_of_not_free d hv0 d (termBelow_not_mem hd (by omega))]
  exact andI (eqRefl _) (andI hpos hlt)

theorem snoc7_cons {Γ : List Form} {a t d r : Term}
    (ha : TermBelow 800 a) (ht : TermBelow 800 t) (hd : TermBelow 800 d) (hr : TermBelow 800 r)
    (hpos : Prov Γ (.lt .zero a)) (hlt : Prov Γ (.lt a radix))
    (h : Prov Γ (Snoc7 t d r)) : Prov Γ (Snoc7 (push7T a t) d (push7T a r)) := by
  apply horn_intro paid7Body_valid (termBelow_tagT 0 (termBelow_tup3 (termBelow_push7T ha ht) hd (termBelow_push7T ha hr)))
  rw [paid7_eval_subst]; apply orIL; apply orIR
  refine exI_below hv0 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))
      (snoc7_boundIn _ _ _))))) ha ?_
  simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, show hv3 ≠ hv0 by decide, ↓reduceIte,
    tagT_subst, tup3_subst, push7T_subst, radix, term_subst_num, snoc7_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a hv0 a (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free t hv0 a (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free d hv0 a (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free r hv0 a (termBelow_not_mem hr (by omega))]
  refine exI_below hv1 t _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))
      (snoc7_boundIn _ _ _)))) ht ?_
  simp only [Form.subst, show hv2 ≠ hv1 by decide, show hv3 ≠ hv1 by decide, ↓reduceIte,
    tagT_subst, tup3_subst, push7T_subst, snoc7_subst _ _ _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a hv1 t (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free t hv1 t (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free d hv1 t (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free r hv1 t (termBelow_not_mem hr (by omega))]
  refine exI_below hv2 d _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))
      (snoc7_boundIn _ _ _))) hd ?_
  simp only [Form.subst, show hv3 ≠ hv2 by decide, ↓reduceIte,
    tagT_subst, tup3_subst, push7T_subst, snoc7_subst _ _ _ hv2 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a hv2 d (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free t hv2 d (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free d hv2 d (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free r hv2 d (termBelow_not_mem hr (by omega))]
  refine exI_below hv3 r _
    (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))
      (snoc7_boundIn _ _ _)) hr ?_
  simp only [Form.subst, tagT_subst, tup3_subst, push7T_subst, snoc7_subst _ _ _ hv3 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free a hv3 r (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free t hv3 r (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free d hv3 r (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free r hv3 r (termBelow_not_mem hr (by omega))]
  exact andI (andI (eqRefl _) (andI hpos hlt)) h

theorem paid7_zero {Γ : List Form} {q : Term} (hq : TermBelow 800 q) : Prov Γ (Paid7 .zero q q .zero) := by
  apply horn_intro paid7Body_valid (termBelow_tagT 1 (termBelow_tup4 tb0 hq hq tb0))
  rw [paid7_eval_subst]; apply orIR; apply orIL
  refine exI_below hv0 q _ (allBoundIn_eq _ _ _ _) hq ?_
  simp only [Form.subst, tagT_subst, tup4_subst, Term.subst, ↓reduceIte, term_subst_of_not_free q hv0 q (termBelow_not_mem hq (by omega))]
  exact eqRefl _

theorem paid7_succ_nil {Γ : List Form} {m : Term} (hm : TermBelow 800 m) : Prov Γ (Paid7 (.succ m) .zero .zero .zero) := by
  apply horn_intro paid7Body_valid (termBelow_tagT 1 (termBelow_tup4 (termBelow_succ hm) tb0 tb0 tb0))
  rw [paid7_eval_subst]; apply orIR; apply orIR; apply orIL
  refine exI_below hv0 m _ (allBoundIn_eq _ _ _ _) hm ?_
  simp only [Form.subst, tagT_subst, tup4_subst, Term.subst, ↓reduceIte, term_subst_of_not_free m hv0 m (termBelow_not_mem hm (by omega))]
  exact eqRefl _

private theorem paid7_succ_cons_raw {Γ : List Form} {m d t q1 q2 qrot mid : Term}
    (hm : TermBelow 800 m) (hd : TermBelow 800 d) (ht : TermBelow 800 t)
    (hq1 : TermBelow 800 q1) (hq2 : TermBelow 800 q2) (hqr : TermBelow 800 qrot) (hmid : TermBelow 800 mid)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (hRot : Prov Γ (Snoc7 t d qrot)) (hP : Prov Γ (Paid7 m qrot q1 mid)) (hOut : Prov Γ (Snoc7 mid d q2)) :
    Prov Γ (Paid7 (.succ m) (push7T d t) q1 q2) := by
  apply horn_intro paid7Body_valid (termBelow_tagT 1 (termBelow_tup4 (termBelow_succ hm) (termBelow_push7T hd ht) hq1 hq2))
  rw [paid7_eval_subst]; apply orIR; apply orIR; apply orIR
  have hB0 : ∀ a b c e f g h', AllBoundIn 800 906
      (.and (.and (.eq (tagT 1 (tup4 (.succ m) (push7T d t) q1 q2)) (tagT 1 (tup4 (.succ a) (push7T b c) e f)))
                  (.and (.lt .zero b) (.lt b radix)))
            (.and (Snoc7 c b g) (.and (Paid7 a g e h') (Snoc7 h' b f)))) := fun _ _ _ _ _ _ _ =>
    allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))
      (allBoundIn_and (snoc7_boundIn _ _ _) (allBoundIn_and (paid7_boundIn _ _ _ _) (snoc7_boundIn _ _ _)))
  refine exI_below hv0 m _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _ _))))))) hm ?_
  simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, show hv3 ≠ hv0 by decide,
    show hv4 ≠ hv0 by decide, show hv5 ≠ hv0 by decide, show hv6 ≠ hv0 by decide, ↓reduceIte,
    tagT_subst, tup4_subst, push7T_subst, radix, term_subst_num,
    snoc7_subst _ _ _ hv0 (Or.inl (by decide)), paid7_subst _ _ _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free m hv0 m (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free d hv0 m (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv0 m (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free q1 hv0 m (termBelow_not_mem hq1 (by omega)),
    term_subst_of_not_free q2 hv0 m (termBelow_not_mem hq2 (by omega))]
  refine exI_below hv1 d _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _ _)))))) hd ?_
  simp only [Form.subst, show hv2 ≠ hv1 by decide, show hv3 ≠ hv1 by decide, show hv4 ≠ hv1 by decide,
    show hv5 ≠ hv1 by decide, show hv6 ≠ hv1 by decide, ↓reduceIte,
    tagT_subst, tup4_subst, push7T_subst, snoc7_subst _ _ _ hv1 (Or.inl (by decide)), paid7_subst _ _ _ _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free m hv1 d (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free d hv1 d (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv1 d (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free q1 hv1 d (termBelow_not_mem hq1 (by omega)),
    term_subst_of_not_free q2 hv1 d (termBelow_not_mem hq2 (by omega))]
  refine exI_below hv2 t _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _ _))))) ht ?_
  simp only [Form.subst, show hv3 ≠ hv2 by decide, show hv4 ≠ hv2 by decide, show hv5 ≠ hv2 by decide, show hv6 ≠ hv2 by decide, ↓reduceIte,
    tagT_subst, tup4_subst, push7T_subst, snoc7_subst _ _ _ hv2 (Or.inl (by decide)), paid7_subst _ _ _ _ hv2 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free m hv2 t (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free d hv2 t (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv2 t (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free q1 hv2 t (termBelow_not_mem hq1 (by omega)),
    term_subst_of_not_free q2 hv2 t (termBelow_not_mem hq2 (by omega))]
  refine exI_below hv3 q1 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _ _)))) hq1 ?_
  simp only [Form.subst, show hv4 ≠ hv3 by decide, show hv5 ≠ hv3 by decide, show hv6 ≠ hv3 by decide, ↓reduceIte,
    tagT_subst, tup4_subst, push7T_subst, snoc7_subst _ _ _ hv3 (Or.inl (by decide)), paid7_subst _ _ _ _ hv3 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free m hv3 q1 (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free d hv3 q1 (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv3 q1 (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free q1 hv3 q1 (termBelow_not_mem hq1 (by omega)),
    term_subst_of_not_free q2 hv3 q1 (termBelow_not_mem hq2 (by omega))]
  refine exI_below hv4 q2 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _ _))) hq2 ?_
  simp only [Form.subst, show hv5 ≠ hv4 by decide, show hv6 ≠ hv4 by decide, ↓reduceIte,
    tagT_subst, tup4_subst, push7T_subst, snoc7_subst _ _ _ hv4 (Or.inl (by decide)), paid7_subst _ _ _ _ hv4 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free m hv4 q2 (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free d hv4 q2 (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv4 q2 (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free q1 hv4 q2 (termBelow_not_mem hq1 (by omega)),
    term_subst_of_not_free q2 hv4 q2 (termBelow_not_mem hq2 (by omega))]
  refine exI_below hv5 qrot _ (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _ _)) hqr ?_
  simp only [Form.subst, show hv6 ≠ hv5 by decide, ↓reduceIte,
    tagT_subst, tup4_subst, push7T_subst, snoc7_subst _ _ _ hv5 (Or.inl (by decide)), paid7_subst _ _ _ _ hv5 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free m hv5 qrot (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free d hv5 qrot (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv5 qrot (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free q1 hv5 qrot (termBelow_not_mem hq1 (by omega)),
    term_subst_of_not_free q2 hv5 qrot (termBelow_not_mem hq2 (by omega))]
  refine exI_below hv6 mid _ (hB0 _ _ _ _ _ _ _) hmid ?_
  simp only [Form.subst, ↓reduceIte, tagT_subst, tup4_subst, push7T_subst,
    snoc7_subst _ _ _ hv6 (Or.inl (by decide)), paid7_subst _ _ _ _ hv6 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free m hv6 mid (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free d hv6 mid (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv6 mid (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free q1 hv6 mid (termBelow_not_mem hq1 (by omega)),
    term_subst_of_not_free q2 hv6 mid (termBelow_not_mem hq2 (by omega)),
    term_subst_of_not_free qrot hv6 mid (termBelow_not_mem hqr (by omega))]
  exact andI (andI (eqRefl _) (andI hpos hlt)) (andI hRot (andI hP hOut))

/-- Reusable elimination helper: any `tagT 1` branch is impossible when `t = tagT 0 a`. -/
private theorem paid7_tag1_absurd {Γ : List Form} {a : Term} {G : Form}
    (ha : TermBelow 800 a) (hΓ : ∀ u, 800 ≤ u → u ≤ 806 → FreshInCtx u Γ)
    (hG : ∀ u, 800 ≤ u → u ≤ 806 → u ∉ G.freeVars)
    (h : Prov Γ (.or (.ex hv0 (.eq (tagT 0 a) (tagT 1 (tup4 .zero (.var hv0) (.var hv0) .zero))))
                (.or (.ex hv0 (.eq (tagT 0 a) (tagT 1 (tup4 (.succ (.var hv0)) .zero .zero .zero))))
                     (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6
                        (.and (.and (.eq (tagT 0 a) (tagT 1 (tup4 (.succ (.var hv0)) (push7T (.var hv1) (.var hv2)) (.var hv3) (.var hv4))))
                                    (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix)))
                              (.and (Snoc7 (.var hv2) (.var hv1) (.var hv5))
                              (.and (Paid7 (.var hv0) (.var hv5) (.var hv3) (.var hv6))
                                    (Snoc7 (.var hv6) (.var hv1) (.var hv4))))))))))))))) :
    Prov Γ G := by
  have hNF0 : ∀ u, 800 ≤ u → u ≤ 806 →
      u ∉ (Form.ex hv0 (.eq (tagT 0 a) (tagT 1 (tup4 (.succ (.var hv0)) .zero .zero .zero)))).freeVars := fun u _ _ => by
    by_cases h0 : u = hv0
    · subst h0; exact not_mem_freeVars_ex_self hv0 _
    · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_eq_pair (not_mem_tagT_vars (termBelow_not_mem ha (by omega)))
        (not_mem_tagT_vars (not_mem_tup4_vars (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))))
  have hNF7 : ∀ u, 800 ≤ u → u ≤ 806 →
      u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6
        (.and (.and (.eq (tagT 0 a) (tagT 1 (tup4 (.succ (.var hv0)) (push7T (.var hv1) (.var hv2)) (.var hv3) (.var hv4))))
                    (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix)))
              (.and (Snoc7 (.var hv2) (.var hv1) (.var hv5))
              (.and (Paid7 (.var hv0) (.var hv5) (.var hv3) (.var hv6))
                    (Snoc7 (.var hv6) (.var hv1) (.var hv4)))))))))))).freeVars := fun u _ _ => by
    by_cases h0 : u = hv0
    · subst h0; exact not_mem_freeVars_ex_self hv0 _
    · by_cases h1 : u = hv1
      · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
      · by_cases h2 : u = hv2
        · subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
        · by_cases h3 : u = hv3
          · subst h3; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))
          · by_cases h4 : u = hv4
            · subst h4; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _))))))))
            · by_cases h5 : u = hv5
              · subst h5; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv5 _))))))))))
              · have h6 : u = hv6 := by omega
                subst h6; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv6 _))))))))))))
  refine orE h ?_ (orE assumeHead ?_ ?_)
  · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hΓ hv0 (by omega) (by omega))) (hG hv0 (by omega) (by omega)) assumeHead ?_
    exact botE (negE (tagT_ne_of_ne (by decide)) assumeHead)
  · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _)
      (freshInCtx_cons (not_mem_freeVars_or (hNF0 hv0 (by omega) (by omega)) (hNF7 hv0 (by omega) (by omega))) (hΓ hv0 (by omega) (by omega))))
      (hG hv0 (by omega) (by omega)) assumeHead ?_
    exact botE (negE (tagT_ne_of_ne (by decide)) assumeHead)
  · refine exE7 hv0 hv1 hv2 hv3 hv4 hv5 hv6
      (freshInCtx_cons (hNF7 hv0 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF0 hv0 (by omega) (by omega)) (hNF7 hv0 (by omega) (by omega))) (hΓ hv0 (by omega) (by omega))))
      (freshInCtx_cons (hNF7 hv1 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF0 hv1 (by omega) (by omega)) (hNF7 hv1 (by omega) (by omega))) (hΓ hv1 (by omega) (by omega))))
      (freshInCtx_cons (hNF7 hv2 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF0 hv2 (by omega) (by omega)) (hNF7 hv2 (by omega) (by omega))) (hΓ hv2 (by omega) (by omega))))
      (freshInCtx_cons (hNF7 hv3 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF0 hv3 (by omega) (by omega)) (hNF7 hv3 (by omega) (by omega))) (hΓ hv3 (by omega) (by omega))))
      (freshInCtx_cons (hNF7 hv4 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF0 hv4 (by omega) (by omega)) (hNF7 hv4 (by omega) (by omega))) (hΓ hv4 (by omega) (by omega))))
      (freshInCtx_cons (hNF7 hv5 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF0 hv5 (by omega) (by omega)) (hNF7 hv5 (by omega) (by omega))) (hΓ hv5 (by omega) (by omega))))
      (freshInCtx_cons (hNF7 hv6 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF0 hv6 (by omega) (by omega)) (hNF7 hv6 (by omega) (by omega))) (hΓ hv6 (by omega) (by omega))))
      (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega))
      (hG hv3 (by omega) (by omega)) (hG hv4 (by omega) (by omega)) (hG hv5 (by omega) (by omega)) (hG hv6 (by omega) (by omega)) assumeHead ?_
    exact botE (negE (tagT_ne_of_ne (by decide)) (andEL (andEL assumeHead)))

/-- Reusable elimination helper: any `tagT 0` branch is impossible when `t = tagT 1 a`. -/
private theorem paid7_tag0_absurd {Γ : List Form} {a : Term} {G : Form}
    (ha : TermBelow 800 a) (hΓ : ∀ u, 800 ≤ u → u ≤ 803 → FreshInCtx u Γ)
    (hG : ∀ u, 800 ≤ u → u ≤ 803 → u ∉ G.freeVars)
    (h : Prov Γ (.or (.ex hv0 (.and (.eq (tagT 1 a) (tagT 0 (tup3 .zero (.var hv0) (push7T (.var hv0) .zero))))
                                    (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix))))
                     (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
                        (.and (.and (.eq (tagT 1 a) (tagT 0 (tup3 (push7T (.var hv0) (.var hv1)) (.var hv2) (push7T (.var hv0) (.var hv3)))))
                                    (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix)))
                              (Snoc7 (.var hv1) (.var hv2) (.var hv3))))))))) :
    Prov Γ G := by
  have _ := ha
  have hNF4 : ∀ u, 800 ≤ u → u ≤ 803 →
      u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (.and (.eq (tagT 1 a) (tagT 0 (tup3 (push7T (.var hv0) (.var hv1)) (.var hv2) (push7T (.var hv0) (.var hv3)))))
                    (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix)))
              (Snoc7 (.var hv1) (.var hv2) (.var hv3))))))).freeVars := fun u _ _ => by
    by_cases h0 : u = hv0
    · subst h0; exact not_mem_freeVars_ex_self hv0 _
    · by_cases h1 : u = hv1
      · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
      · by_cases h2 : u = hv2
        · subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
        · have h3 : u = hv3 := by omega
          subst h3; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))
  refine orE h ?_ ?_
  · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hΓ hv0 (by omega) (by omega))) (hG hv0 (by omega) (by omega)) assumeHead ?_
    exact botE (negE (tagT_ne_of_ne (by decide)) (andEL assumeHead))
  · refine exE4 hv0 hv1 hv2 hv3
      (freshInCtx_cons (hNF4 hv0 (by omega) (by omega)) (hΓ hv0 (by omega) (by omega)))
      (freshInCtx_cons (hNF4 hv1 (by omega) (by omega)) (hΓ hv1 (by omega) (by omega)))
      (freshInCtx_cons (hNF4 hv2 (by omega) (by omega)) (hΓ hv2 (by omega) (by omega)))
      (freshInCtx_cons (hNF4 hv3 (by omega) (by omega)) (hΓ hv3 (by omega) (by omega)))
      (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) (hG hv3 (by omega) (by omega)) assumeHead ?_
    exact botE (negE (tagT_ne_of_ne (by decide)) (andEL (andEL assumeHead)))

theorem snoc7_elim_nil {Γ : List Form} {d out : Term}
    (hd : TermBelow 800 d) (ho : TermBelow 800 out)
    (h : Prov Γ (Snoc7 .zero d out)) : Prov Γ (.eq out (push7T d .zero)) := by
  have hClosed : Prov [] (.imp (Snoc7 .zero d out) (.eq out (push7T d .zero))) := by
    refine impI ?_
    have he : Prov [Snoc7 .zero d out] _ := horn_elim paid7Body_valid (termBelow_tagT 0 (termBelow_tup3 tb0 hd ho)) assumeHead
    rw [paid7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 806 → FreshInCtx u [Snoc7 .zero d out] := fun u _ _ =>
      freshInCtx_cons (snoc7_not_free (by simp [Term.vars]) (termBelow_not_mem hd (by omega)) (termBelow_not_mem ho (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 806 → u ∉ (Form.eq out (push7T d .zero)).freeVars := fun u _ _ =>
      not_mem_freeVars_eq_pair (termBelow_not_mem ho (by omega)) (not_mem_push7T (termBelow_not_mem hd (by omega)) (by simp [Term.vars]))
    have hNF0 : ∀ u, 800 ≤ u → u ≤ 803 →
        u ∉ (Form.ex hv0 (.and (.eq (tagT 0 (tup3 .zero d out)) (tagT 0 (tup3 .zero (.var hv0) (push7T (.var hv0) .zero))))
          (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix)))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (not_mem_tagT_vars (not_mem_tup3_vars (by simp [Term.vars]) (termBelow_not_mem hd (by omega)) (termBelow_not_mem ho (by omega))))
            (not_mem_tagT_vars (not_mem_tup3_vars (by simp [Term.vars]) (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars])))))
          (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
            (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp)))))
    have hNF4 : ∀ u, 800 ≤ u → u ≤ 803 →
        u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.and (.eq (tagT 0 (tup3 .zero d out)) (tagT 0 (tup3 (push7T (.var hv0) (.var hv1)) (.var hv2) (push7T (.var hv0) (.var hv3)))))
                      (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix)))
                (Snoc7 (.var hv1) (.var hv2) (.var hv3))))))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · by_cases h2 : u = hv2
          · subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
          · have h3 : u = hv3 := by omega
            subst h3; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))
    refine orE he (orE assumeHead ?_ ?_) (paid7_tag1_absurd (termBelow_tup3 tb0 hd ho)
      (fun u h1 h2 => freshInCtx_cons (by
        intro hm; simp only [Form.or, Form.ex, Form.and, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hm
        rcases hm with ⟨ha, hne⟩ | ⟨hb, hne⟩ | ⟨⟨⟨⟨⟨⟨⟨hc, h6⟩, h5⟩, h4⟩, h3⟩, h2'⟩, h1'⟩, h0⟩
        · rcases ha with h' | h'
          · exact not_mem_tagT_vars (not_mem_tup3_vars (by simp [Term.vars]) (termBelow_not_mem hd (by omega)) (termBelow_not_mem ho (by omega))) h'
          · exact not_mem_tagT_vars (not_mem_tup4_vars (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars])) h'
        · rcases hb with h' | h'
          · exact not_mem_tagT_vars (not_mem_tup3_vars (by simp [Term.vars]) (termBelow_not_mem hd (by omega)) (termBelow_not_mem ho (by omega))) h'
          · exact not_mem_tagT_vars (not_mem_tup4_vars (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) h'
        · omega) (hFr u h1 h2)) hG assumeHead)
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _)
        (freshInCtx_cons (not_mem_freeVars_or (hNF0 hv0 (by omega) (by omega)) (hNF4 hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact eqTrans (andER (andER (tup3_inj (tagT_inj_same (andEL assumeHead)))))
        (push7T_congr (eqSymm (andEL (andER (tup3_inj (tagT_inj_same (andEL assumeHead)))))) (eqRefl .zero))
    · refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (hNF4 hv0 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF0 hv0 (by omega) (by omega)) (hNF4 hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (hNF4 hv1 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF0 hv1 (by omega) (by omega)) (hNF4 hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (freshInCtx_cons (hNF4 hv2 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF0 hv2 (by omega) (by omega)) (hNF4 hv2 (by omega) (by omega))) (hFr hv2 (by omega) (by omega))))
        (freshInCtx_cons (hNF4 hv3 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF0 hv3 (by omega) (by omega)) (hNF4 hv3 (by omega) (by omega))) (hFr hv3 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) (hG hv3 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7T_ne_zero (andEL (andER (andEL assumeHead)))) (eqSymm (andEL (tup3_inj (tagT_inj_same (andEL (andEL assumeHead)))))))
  exact impE (ofDerives hClosed) h

theorem snoc7_elim_cons {Γ : List Form} (rV : Nat) {a t d out : Term}
    (hrV : rV < 800) (ha : TermBelow 800 a) (ht : TermBelow 800 t) (hd : TermBelow 800 d) (ho : TermBelow 800 out)
    (hr_nf : rV ∉ a.vars ∧ rV ∉ t.vars ∧ rV ∉ d.vars ∧ rV ∉ out.vars)
    (hpos : Prov Γ (.lt .zero a)) (hlt : Prov Γ (.lt a radix))
    (h : Prov Γ (Snoc7 (push7T a t) d out)) :
    Prov Γ (.ex rV (.and (.eq out (push7T a (.var rV))) (Snoc7 t d (.var rV)))) := by
  let Q := Form.ex rV (.and (.eq out (push7T a (.var rV))) (Snoc7 t d (.var rV)))
  have hClosed : Prov [] (.imp (.lt .zero a) (.imp (.lt a radix) (.imp (Snoc7 (push7T a t) d out) Q))) := by
    refine impI (impI (impI ?_))
    let Δ0 := [Snoc7 (push7T a t) d out, .lt a radix, .lt .zero a]
    have he : Prov Δ0 _ := horn_elim paid7Body_valid (termBelow_tagT 0 (termBelow_tup3 (termBelow_push7T ha ht) hd ho)) assumeHead
    rw [paid7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 806 → FreshInCtx u Δ0 := fun u _ _ =>
      freshInCtx_cons (snoc7_not_free (not_mem_push7T (termBelow_not_mem ha (by omega)) (termBelow_not_mem ht (by omega)))
          (termBelow_not_mem hd (by omega)) (termBelow_not_mem ho (by omega)))
        (freshInCtx_cons (not_mem_freeVars_lt (termBelow_not_mem ha (by omega)) (by rw [radix, term_vars_num]; simp))
          (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (termBelow_not_mem ha (by omega))) (freshInCtx_nil _)))
    have hG : ∀ u, 800 ≤ u → u ≤ 806 → u ∉ Q.freeVars := fun u _ _ =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (termBelow_not_mem ho (by omega)) (not_mem_push7T (termBelow_not_mem ha (by omega)) (by simp [Term.vars]; omega)))
        (snoc7_not_free (termBelow_not_mem ht (by omega)) (termBelow_not_mem hd (by omega)) (by simp [Term.vars]; omega))))
    have hNF0 : ∀ u, 800 ≤ u → u ≤ 803 →
        u ∉ (Form.ex hv0 (.and (.eq (tagT 0 (tup3 (push7T a t) d out)) (tagT 0 (tup3 .zero (.var hv0) (push7T (.var hv0) .zero))))
          (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix)))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (not_mem_tagT_vars (not_mem_tup3_vars (not_mem_push7T (termBelow_not_mem ha (by omega)) (termBelow_not_mem ht (by omega))) (termBelow_not_mem hd (by omega)) (termBelow_not_mem ho (by omega))))
            (not_mem_tagT_vars (not_mem_tup3_vars (by simp [Term.vars]) (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars])))))
          (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
            (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp)))))
    have hNF4 : ∀ u, 800 ≤ u → u ≤ 803 →
        u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.and (.eq (tagT 0 (tup3 (push7T a t) d out)) (tagT 0 (tup3 (push7T (.var hv0) (.var hv1)) (.var hv2) (push7T (.var hv0) (.var hv3)))))
                      (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix)))
                (Snoc7 (.var hv1) (.var hv2) (.var hv3))))))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · by_cases h2 : u = hv2
          · subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
          · have h3 : u = hv3 := by omega
            subst h3; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))
    refine orE he (orE assumeHead ?_ ?_) (paid7_tag1_absurd (termBelow_tup3 (termBelow_push7T ha ht) hd ho)
      (fun u h1 h2 => freshInCtx_cons (by
        intro hm; simp only [Form.or, Form.ex, Form.and, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hm
        rcases hm with ⟨ha', hne⟩ | ⟨hb', hne⟩ | ⟨⟨⟨⟨⟨⟨⟨hc', h6⟩, h5⟩, h4⟩, h3⟩, h2'⟩, h1'⟩, h0⟩
        · rcases ha' with h' | h'
          · exact not_mem_tagT_vars (not_mem_tup3_vars (not_mem_push7T (termBelow_not_mem ha (by omega)) (termBelow_not_mem ht (by omega))) (termBelow_not_mem hd (by omega)) (termBelow_not_mem ho (by omega))) h'
          · exact not_mem_tagT_vars (not_mem_tup4_vars (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars])) h'
        · rcases hb' with h' | h'
          · exact not_mem_tagT_vars (not_mem_tup3_vars (not_mem_push7T (termBelow_not_mem ha (by omega)) (termBelow_not_mem ht (by omega))) (termBelow_not_mem hd (by omega)) (termBelow_not_mem ho (by omega))) h'
          · exact not_mem_tagT_vars (not_mem_tup4_vars (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) h'
        · omega) (hFr u h1 h2)) hG assumeHead)
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _)
        (freshInCtx_cons (not_mem_freeVars_or (hNF0 hv0 (by omega) (by omega)) (hNF4 hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7T_ne_zero (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (andEL (tup3_inj (tagT_inj_same (andEL assumeHead)))))
    · refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (hNF4 hv0 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF0 hv0 (by omega) (by omega)) (hNF4 hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (hNF4 hv1 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF0 hv1 (by omega) (by omega)) (hNF4 hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (freshInCtx_cons (hNF4 hv2 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF0 hv2 (by omega) (by omega)) (hNF4 hv2 (by omega) (by omega))) (hFr hv2 (by omega) (by omega))))
        (freshInCtx_cons (hNF4 hv3 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF0 hv3 (by omega) (by omega)) (hNF4 hv3 (by omega) (by omega))) (hFr hv3 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) (hG hv3 (by omega) (by omega)) assumeHead ?_
      let b0 := Form.and (.eq (tagT 0 (tup3 (push7T a t) d out)) (tagT 0 (tup3 .zero (.var hv0) (push7T (.var hv0) .zero))))
        (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix))
      let b1 := Form.and (.and (.eq (tagT 0 (tup3 (push7T a t) d out)) (tagT 0 (tup3 (push7T (.var hv0) (.var hv1)) (.var hv2) (push7T (.var hv0) (.var hv3)))))
        (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix))) (Snoc7 (.var hv1) (.var hv2) (.var hv3))
      have hb0 : rV ∉ b0.freeVars := not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (not_mem_tagT_vars (not_mem_tup3_vars (not_mem_push7T hr_nf.1 hr_nf.2.1) hr_nf.2.2.1 hr_nf.2.2.2))
          (not_mem_tagT_vars (not_mem_tup3_vars (by simp [Term.vars]) (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars])))))
        (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega)) (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp)))
      have hb1 : rV ∉ b1.freeVars := not_mem_freeVars_and (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (not_mem_tagT_vars (not_mem_tup3_vars (not_mem_push7T hr_nf.1 hr_nf.2.1) hr_nf.2.2.1 hr_nf.2.2.2))
          (not_mem_tagT_vars (not_mem_tup3_vars (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))
        (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega)) (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp))))
        (snoc7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      have hFrR : FreshInCtx rV (b1 :: .ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 b1))) ::
          .or (.ex hv0 b0) (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 b1)))) :: Δ0) :=
        freshInCtx_cons hb1 (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hb1))))))))
          (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr hb0))
              (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hb1)))))))))
            (freshInCtx_cons (snoc7_not_free (not_mem_push7T hr_nf.1 hr_nf.2.1) hr_nf.2.2.1 hr_nf.2.2.2)
              (freshInCtx_cons (not_mem_freeVars_lt hr_nf.1 (by rw [radix, term_vars_num]; simp))
                (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) hr_nf.1) (freshInCtx_nil _))))))
      refine exE rV hFrR (not_mem_freeVars_ex_self rV _) (ex_eq_var rV (.var hv3) (by simp [Term.vars]; omega)) ?_
      let Δ1 := Form.eq (.var rV) (.var hv3) :: b1 :: .ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 b1))) ::
        .or (.ex hv0 b0) (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 b1)))) :: Δ0
      have hT : Prov Δ1 _ := tup3_inj (tagT_inj_same (andEL (andEL (weakHead assumeHead))))
      have hInj : Prov Δ1 _ := push7T_inj (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        (andER (andER (andEL (weakHead assumeHead)))) (andEL hT)
      exact exI_self rV _ (andI (eqTrans (andER (andER hT)) (push7T_congr (eqSymm (andEL hInj)) (eqSymm assumeHead)))
        (snoc7_congr (to900v hv1) (to900v hv2) (to900v hv3) (to900 ht) (to900 hd) (to900 (termBelow_var hrV))
          (eqSymm (andER hInj)) (eqSymm (andEL (andER hT))) (eqSymm assumeHead) (andER (weakHead assumeHead))))
  exact impE (impE (impE (ofDerives hClosed) hpos) hlt) h

theorem snoc7_of_push7 {Γ : List Form} {xs d out : Term}
    (hxs : TermBelow 800 xs) (hd : TermBelow 800 d) (ho : TermBelow 800 out)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (hNz : Prov Γ (Nz7 xs)) (hP : Prov Γ (Push7 xs (push7T d .zero) out)) :
    Prov Γ (Snoc7 xs d out) := by
  let F (x' d' o' : Term) : Form :=
    .imp (.lt .zero d') (.imp (.lt d' radix) (.imp (Nz7 x') (.imp (Push7 x' (push7T d' .zero) o') (Snoc7 x' d' o'))))
  have hFB : ∀ x' d' o', AllBoundIn 800 906 (F x' d' o') := fun _ _ _ =>
    allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (allBoundIn_lt _ _ _ _)
      (allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (push7_boundIn _ _ _) (snoc7_boundIn _ _ _))))
  have hFFV : ∀ x' d' o' z, z ∈ (F x' d' o').freeVars → z ∈ x'.vars ∨ z ∈ d'.vars ∨ z ∈ o'.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3 | h4 | h5
    · rcases h1 with h1a | h1b; simp [Term.vars] at h1a; exact Or.inr (Or.inl h1b)
    · rcases h2 with h2a | h2b; exact Or.inr (Or.inl h2a); rw [radix, term_vars_num] at h2b; exact nomatch h2b
    · exact Or.inl (nz7_freeVars _ z h3)
    · rcases push7_freeVars _ _ _ z h4 with h | h | h
      · exact Or.inl h
      · simp [push7T, radix, Term.vars, term_vars_num] at h; exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · exact snoc7_freeVars _ _ _ z h5
  have hFSub : ∀ x' d' o' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x' d' o').subst v s = F (x'.subst v s) (d'.subst v s) (o'.subst v s) :=
    fun _ _ _ v hv _ => by
      simp only [F, Form.subst, radix, term_subst_num, push7T_subst, nz7_subst _ v (by omega),
        push7_subst_form _ _ _ v (by omega), snoc7_subst _ _ _ v (by omega), Term.subst]
  have hAll := strong_ind_fn2 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI (impI (impI ?_)))
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (F (.var 709) (.var 710) (.var 711))))
    let Δ0 := [Push7 (.var 700) (push7T (.var 710) .zero) (.var 711), Nz7 (.var 700), .lt (.var 710) radix, .lt .zero (.var 710), IH]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
        (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp))
            (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
              (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, by
                intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                rcases hFFV _ _ _ u hm.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega⟩)) (freshInCtx_nil _)))))
    have hG : ∀ u, u < 700 → u ∉ (Snoc7 (.var 700) (.var 710) (.var 711)).freeVars := fun u hu =>
      snoc7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine nz7_cases 600 601 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr 600 (by omega)) (hFr 601 (by omega)) (hG 600 (by omega)) (hG 601 (by omega)) (weakHead assumeHead) ?_ ?_
    · have hP0 : Prov (Form.eq (.var 700) .zero :: Δ0) (Push7 .zero (push7T (.var 710) .zero) (.var 711)) :=
        push7_form_congr (to900v 700) (to900 (termBelow_push7T (tbv 710) tb0)) (to900v 711)
          (to900 tb0) (to900 (termBelow_push7T (tbv 710) tb0)) (to900v 711) assumeHead (eqRefl _) (eqRefl _) (weakHead assumeHead)
      have hEq : Prov (Form.eq (.var 700) .zero :: Δ0) (.eq (.var 711) (push7T (.var 710) .zero)) :=
        push7_elim_nil (termBelow_push7T (tbv 710) tb0) (tbv 711) hP0
      exact snoc7_congr (to900 tb0) (to900v 710) (to900 (termBelow_push7T (tbv 710) tb0)) (to900v 700) (to900v 710) (to900v 711)
        (eqSymm assumeHead) (eqRefl _) (eqSymm hEq) (snoc7_nil (tbv 710) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead (weakHead assumeHead))))
    · let bC := Form.and (.and (.eq (.var 700) (push7T (.var 600) (.var 601))) (.and (.lt .zero (.var 600)) (.lt (.var 600) radix))) (Nz7 (.var 601))
      let Δ1 := bC :: Δ0
      have hPc : Prov Δ1 (Push7 (push7T (.var 600) (.var 601)) (push7T (.var 710) .zero) (.var 711)) :=
        push7_form_congr (to900v 700) (to900 (termBelow_push7T (tbv 710) tb0)) (to900v 711)
          (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900 (termBelow_push7T (tbv 710) tb0)) (to900v 711)
          (andEL (andEL assumeHead)) (eqRefl _) (eqRefl _) (weakHead assumeHead)
      have hEP : Prov Δ1 _ := push7_elim_cons 602 (by decide) (tbv 600) (tbv 601) (termBelow_push7T (tbv 710) tb0) (tbv 711)
        ⟨by simp [Term.vars], by simp [Term.vars], not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars]), by simp [Term.vars]⟩
        (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead))) hPc
      refine exE 602 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
        (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]))
          (not_mem_freeVars_lt (by simp [Term.vars]) (by rw [radix, term_vars_num]; simp)))) (nz7_not_free (by simp [Term.vars])))
        (hFr 602 (by omega))) (hG 602 (by omega)) hEP ?_
      let Δ2 := Form.and (.eq (.var 711) (push7T (.var 600) (.var 602))) (Push7 (.var 601) (push7T (.var 710) .zero) (.var 602)) :: Δ1
      have hlt : Prov Δ2 (.lt (.var 601) (.var 700)) :=
        ltRwR (.var 601) (eqSymm (andEL (andEL (weakHead assumeHead)))) (tail_lt_push7T (andEL (andER (andEL (weakHead assumeHead)))))
      have hIH : Prov Δ2 (F (.var 601) (.var 710) (.var 602)) :=
        inst_ball_fn2 F hFB hFFV (fun _ _ _ v hv s => hFSub _ _ _ v (by omega) s) (tbv 601) (tbv 710) (tbv 602)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) hlt
      have hSn602 : Prov Δ2 (Snoc7 (.var 601) (.var 710) (.var 602)) :=
        impE (impE (impE (impE hIH (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
          (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andER (weakHead assumeHead))) (andER assumeHead)
      exact snoc7_congr (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900v 710) (to900 (termBelow_push7T (tbv 600) (tbv 602)))
        (to900v 700) (to900v 710) (to900v 711)
        (eqSymm (andEL (andEL (weakHead assumeHead)))) (eqRefl _) (eqSymm (andEL assumeHead))
        (snoc7_cons (tbv 600) (tbv 601) (tbv 710) (tbv 602)
          (andEL (andER (andEL (weakHead assumeHead)))) (andER (andER (andEL (weakHead assumeHead)))) hSn602)) hxs hd ho
  exact impE (impE (impE (impE hAll hpos) hlt) hNz) hP

theorem snoc7_to_push7 {Γ : List Form} {xs d out : Term}
    (hxs : TermBelow 800 xs) (hd : TermBelow 800 d) (ho : TermBelow 800 out)
    (hNz : Prov Γ (Nz7 xs)) (hS : Prov Γ (Snoc7 xs d out)) :
    Prov Γ (Push7 xs (push7T d .zero) out) := by
  let F (x' d' o' : Term) : Form :=
    .imp (Nz7 x') (.imp (Snoc7 x' d' o') (Push7 x' (push7T d' .zero) o'))
  have hFB : ∀ x' d' o', AllBoundIn 800 906 (F x' d' o') := fun _ _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (snoc7_boundIn _ _ _) (push7_boundIn _ _ _))
  have hFFV : ∀ x' d' o' z, z ∈ (F x' d' o').freeVars → z ∈ x'.vars ∨ z ∈ d'.vars ∨ z ∈ o'.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3
    · exact Or.inl (nz7_freeVars _ z h1)
    · exact snoc7_freeVars _ _ _ z h2
    · rcases push7_freeVars _ _ _ z h3 with h | h | h
      · exact Or.inl h
      · simp [push7T, radix, Term.vars, term_vars_num] at h; exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have hFSub : ∀ x' d' o' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x' d' o').subst v s = F (x'.subst v s) (d'.subst v s) (o'.subst v s) :=
    fun _ _ _ v hv _ => by
      simp only [F, Form.subst, push7T_subst, nz7_subst _ v (by omega), snoc7_subst _ _ _ v (by omega),
        push7_subst_form _ _ _ v (by omega), Term.subst]
  have hAll := strong_ind_fn2 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI ?_)
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (F (.var 709) (.var 710) (.var 711))))
    let Δ0 := [Snoc7 (.var 700) (.var 710) (.var 711), Nz7 (.var 700), IH]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (snoc7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, by
            intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
            rcases hFFV _ _ _ u hm.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega⟩)) (freshInCtx_nil _)))
    have hG : ∀ u, u < 700 → u ∉ (Push7 (.var 700) (push7T (.var 710) .zero) (.var 711)).freeVars := fun u hu =>
      push7_not_free (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega)
    refine nz7_cases 600 601 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr 600 (by omega)) (hFr 601 (by omega)) (hG 600 (by omega)) (hG 601 (by omega)) (weakHead assumeHead) ?_ ?_
    · have hS0 : Prov (Form.eq (.var 700) .zero :: Δ0) (Snoc7 .zero (.var 710) (.var 711)) :=
        snoc7_congr (to900v 700) (to900v 710) (to900v 711) (to900 tb0) (to900v 710) (to900v 711) assumeHead (eqRefl _) (eqRefl _) (weakHead assumeHead)
      have hEq : Prov (Form.eq (.var 700) .zero :: Δ0) (.eq (.var 711) (push7T (.var 710) .zero)) :=
        snoc7_elim_nil (tbv 710) (tbv 711) hS0
      exact push7_form_congr (to900 tb0) (to900 (termBelow_push7T (tbv 710) tb0)) (to900 (termBelow_push7T (tbv 710) tb0))
        (to900v 700) (to900 (termBelow_push7T (tbv 710) tb0)) (to900v 711)
        (eqSymm assumeHead) (eqRefl _) (eqSymm hEq) (push7_nil (termBelow_push7T (tbv 710) tb0))
    · let bC := Form.and (.and (.eq (.var 700) (push7T (.var 600) (.var 601))) (.and (.lt .zero (.var 600)) (.lt (.var 600) radix))) (Nz7 (.var 601))
      let Δ1 := bC :: Δ0
      have hSc : Prov Δ1 (Snoc7 (push7T (.var 600) (.var 601)) (.var 710) (.var 711)) :=
        snoc7_congr (to900v 700) (to900v 710) (to900v 711) (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900v 710) (to900v 711)
          (andEL (andEL assumeHead)) (eqRefl _) (eqRefl _) (weakHead assumeHead)
      have hES : Prov Δ1 _ := snoc7_elim_cons 602 (by decide) (tbv 600) (tbv 601) (tbv 710) (tbv 711)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead))) hSc
      refine exE 602 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
        (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]))
          (not_mem_freeVars_lt (by simp [Term.vars]) (by rw [radix, term_vars_num]; simp)))) (nz7_not_free (by simp [Term.vars])))
        (hFr 602 (by omega))) (hG 602 (by omega)) hES ?_
      let Δ2 := Form.and (.eq (.var 711) (push7T (.var 600) (.var 602))) (Snoc7 (.var 601) (.var 710) (.var 602)) :: Δ1
      have hlt : Prov Δ2 (.lt (.var 601) (.var 700)) :=
        ltRwR (.var 601) (eqSymm (andEL (andEL (weakHead assumeHead)))) (tail_lt_push7T (andEL (andER (andEL (weakHead assumeHead)))))
      have hIH : Prov Δ2 (F (.var 601) (.var 710) (.var 602)) :=
        inst_ball_fn2 F hFB hFFV (fun _ _ _ v hv s => hFSub _ _ _ v (by omega) s) (tbv 601) (tbv 710) (tbv 602)
          (weakHead (weakHead (weakHead (weakHead assumeHead)))) hlt
      have hP602 : Prov Δ2 (Push7 (.var 601) (push7T (.var 710) .zero) (.var 602)) :=
        impE (impE hIH (andER (weakHead assumeHead))) (andER assumeHead)
      exact push7_form_congr (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900 (termBelow_push7T (tbv 710) tb0)) (to900 (termBelow_push7T (tbv 600) (tbv 602)))
        (to900v 700) (to900 (termBelow_push7T (tbv 710) tb0)) (to900v 711)
        (eqSymm (andEL (andEL (weakHead assumeHead)))) (eqRefl _) (eqSymm (andEL assumeHead))
        (push7_cons (tbv 600) (tbv 601) (termBelow_push7T (tbv 710) tb0) (tbv 602)
          (andEL (andER (andEL (weakHead assumeHead)))) (andER (andER (andEL (weakHead assumeHead)))) hP602)) hxs hd ho
  exact impE (impE hAll hNz) hS

theorem paid7_succ_cons {Γ : List Form} {m d t q1 q2 qrot mid : Term}
    (hm : TermBelow 800 m) (hd : TermBelow 800 d) (ht : TermBelow 800 t)
    (hq1 : TermBelow 800 q1) (hq2 : TermBelow 800 q2) (hqr : TermBelow 800 qrot) (hmid : TermBelow 800 mid)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (hNzT : Prov Γ (Nz7 t)) (hNzM : Prov Γ (Nz7 mid))
    (hRot : Prov Γ (Push7 t (push7T d .zero) qrot)) (hP : Prov Γ (Paid7 m qrot q1 mid)) (hOut : Prov Γ (Push7 mid (push7T d .zero) q2)) :
    Prov Γ (Paid7 (.succ m) (push7T d t) q1 q2) :=
  paid7_succ_cons_raw hm hd ht hq1 hq2 hqr hmid hpos hlt
    (snoc7_of_push7 ht hd hqr hpos hlt hNzT hRot) hP (snoc7_of_push7 hmid hd hq2 hpos hlt hNzM hOut)

theorem paid7_elim_zero {Γ : List Form} {q q1 q2 : Term}
    (hq : TermBelow 800 q) (hq1 : TermBelow 800 q1) (hq2 : TermBelow 800 q2)
    (h : Prov Γ (Paid7 .zero q q1 q2)) : Prov Γ (.and (.eq q1 q) (.eq q2 .zero)) := by
  have hClosed : Prov [] (.imp (Paid7 .zero q q1 q2) (.and (.eq q1 q) (.eq q2 .zero))) := by
    refine impI ?_
    have he : Prov [Paid7 .zero q q1 q2] _ := horn_elim paid7Body_valid (termBelow_tagT 1 (termBelow_tup4 tb0 hq hq1 hq2)) assumeHead
    rw [paid7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 806 → FreshInCtx u [Paid7 .zero q q1 q2] := fun u _ _ =>
      freshInCtx_cons (paid7_not_free (by simp [Term.vars]) (termBelow_not_mem hq (by omega)) (termBelow_not_mem hq1 (by omega)) (termBelow_not_mem hq2 (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 806 → u ∉ (Form.and (.eq q1 q) (.eq q2 .zero)).freeVars := fun u _ _ =>
      not_mem_freeVars_and (not_mem_freeVars_eq_pair (termBelow_not_mem hq1 (by omega)) (termBelow_not_mem hq (by omega)))
        (not_mem_freeVars_eq_pair (termBelow_not_mem hq2 (by omega)) (by simp [Term.vars]))
    have hNF_nil : ∀ u, 800 ≤ u → u ≤ 806 → u ∉ (Form.ex hv0 (.eq (tagT 1 (tup4 .zero q q1 q2)) (tagT 1 (tup4 (.succ (.var hv0)) .zero .zero .zero)))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_eq_pair (not_mem_tagT_vars (not_mem_tup4_vars (by simp [Term.vars]) (termBelow_not_mem hq (by omega)) (termBelow_not_mem hq1 (by omega)) (termBelow_not_mem hq2 (by omega))))
          (not_mem_tagT_vars (not_mem_tup4_vars (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))))
    have hNF7 : ∀ u, 800 ≤ u → u ≤ 806 →
        u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6
          (.and (.and (.eq (tagT 1 (tup4 .zero q q1 q2)) (tagT 1 (tup4 (.succ (.var hv0)) (push7T (.var hv1) (.var hv2)) (.var hv3) (.var hv4))))
                      (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix)))
                (.and (Snoc7 (.var hv2) (.var hv1) (.var hv5))
                (.and (Paid7 (.var hv0) (.var hv5) (.var hv3) (.var hv6))
                      (Snoc7 (.var hv6) (.var hv1) (.var hv4)))))))))))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · by_cases h2 : u = hv2
          · subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
          · by_cases h3 : u = hv3
            · subst h3; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))
            · by_cases h4 : u = hv4
              · subst h4; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _))))))))
              · by_cases h5 : u = hv5
                · subst h5; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv5 _))))))))))
                · have h6 : u = hv6 := by omega
                  subst h6; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv6 _))))))))))))
    have hNF_zero : ∀ u, 800 ≤ u → u ≤ 806 → u ∉ (Form.ex hv0 (.eq (tagT 1 (tup4 .zero q q1 q2)) (tagT 1 (tup4 .zero (.var hv0) (.var hv0) .zero)))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_eq_pair (not_mem_tagT_vars (not_mem_tup4_vars (by simp [Term.vars]) (termBelow_not_mem hq (by omega)) (termBelow_not_mem hq1 (by omega)) (termBelow_not_mem hq2 (by omega))))
          (not_mem_tagT_vars (not_mem_tup4_vars (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars])))))
    refine orE he (paid7_tag0_absurd (termBelow_tup4 tb0 hq hq1 hq2)
      (fun u h1 h2 => freshInCtx_cons (by
        intro hm; simp only [Form.or, Form.ex, Form.and, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hm
        rcases hm with ⟨ha, _⟩ | ⟨⟨⟨⟨hb, _⟩, _⟩, _⟩, _⟩
        · rcases ha with (h' | h') | (h' | h')
          · exact not_mem_tagT_vars (not_mem_tup4_vars (by simp [Term.vars]) (termBelow_not_mem hq (by omega)) (termBelow_not_mem hq1 (by omega)) (termBelow_not_mem hq2 (by omega))) h'
          · exact not_mem_tagT_vars (not_mem_tup3_vars (by simp [Term.vars]) (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]))) h'
          · simp [Term.vars] at h'; omega
          · rw [radix, term_vars_num] at h'; simp [Term.vars] at h'; omega
        · omega) (hFr u h1 (by omega))) (fun u h1 h2 => hG u h1 (by omega)) assumeHead)
      (orE assumeHead ?_ (orE assumeHead ?_ ?_))
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _)
        (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv0 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv0 (by omega) (by omega)) (hNF7 hv0 (by omega) (by omega))))
          (hFr hv0 (by omega) (by omega)))) (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact andI (eqTrans (andEL (andER (andER (tup4_inj (tagT_inj_same assumeHead)))))
          (eqSymm (andEL (andER (tup4_inj (tagT_inj_same assumeHead))))))
        (andER (andER (andER (tup4_inj (tagT_inj_same assumeHead)))))
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _)
        (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv0 (by omega) (by omega)) (hNF7 hv0 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv0 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv0 (by omega) (by omega)) (hNF7 hv0 (by omega) (by omega))))
            (hFr hv0 (by omega) (by omega))))) (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (succNeZero (.var hv0)) (eqSymm (andEL (tup4_inj (tagT_inj_same assumeHead)))))
    · refine exE7 hv0 hv1 hv2 hv3 hv4 hv5 hv6
        (freshInCtx_cons (hNF7 hv0 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv0 (by omega) (by omega)) (hNF7 hv0 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv0 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv0 (by omega) (by omega)) (hNF7 hv0 (by omega) (by omega)))) (hFr hv0 (by omega) (by omega)))))
        (freshInCtx_cons (hNF7 hv1 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv1 (by omega) (by omega)) (hNF7 hv1 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv1 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv1 (by omega) (by omega)) (hNF7 hv1 (by omega) (by omega)))) (hFr hv1 (by omega) (by omega)))))
        (freshInCtx_cons (hNF7 hv2 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv2 (by omega) (by omega)) (hNF7 hv2 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv2 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv2 (by omega) (by omega)) (hNF7 hv2 (by omega) (by omega)))) (hFr hv2 (by omega) (by omega)))))
        (freshInCtx_cons (hNF7 hv3 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv3 (by omega) (by omega)) (hNF7 hv3 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv3 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv3 (by omega) (by omega)) (hNF7 hv3 (by omega) (by omega)))) (hFr hv3 (by omega) (by omega)))))
        (freshInCtx_cons (hNF7 hv4 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv4 (by omega) (by omega)) (hNF7 hv4 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv4 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv4 (by omega) (by omega)) (hNF7 hv4 (by omega) (by omega)))) (hFr hv4 (by omega) (by omega)))))
        (freshInCtx_cons (hNF7 hv5 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv5 (by omega) (by omega)) (hNF7 hv5 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv5 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv5 (by omega) (by omega)) (hNF7 hv5 (by omega) (by omega)))) (hFr hv5 (by omega) (by omega)))))
        (freshInCtx_cons (hNF7 hv6 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv6 (by omega) (by omega)) (hNF7 hv6 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv6 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv6 (by omega) (by omega)) (hNF7 hv6 (by omega) (by omega)))) (hFr hv6 (by omega) (by omega)))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega))
        (hG hv3 (by omega) (by omega)) (hG hv4 (by omega) (by omega)) (hG hv5 (by omega) (by omega)) (hG hv6 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (succNeZero (.var hv0)) (eqSymm (andEL (tup4_inj (tagT_inj_same (andEL (andEL assumeHead)))))))
  exact impE (ofDerives hClosed) h

theorem paid7_elim_succ_nil {Γ : List Form} {m q1 q2 : Term}
    (hm : TermBelow 800 m) (hq1 : TermBelow 800 q1) (hq2 : TermBelow 800 q2)
    (h : Prov Γ (Paid7 (.succ m) .zero q1 q2)) : Prov Γ (.and (.eq q1 .zero) (.eq q2 .zero)) := by
  have hClosed : Prov [] (.imp (Paid7 (.succ m) .zero q1 q2) (.and (.eq q1 .zero) (.eq q2 .zero))) := by
    refine impI ?_
    have he : Prov [Paid7 (.succ m) .zero q1 q2] _ := horn_elim paid7Body_valid (termBelow_tagT 1 (termBelow_tup4 (termBelow_succ hm) tb0 hq1 hq2)) assumeHead
    rw [paid7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 806 → FreshInCtx u [Paid7 (.succ m) .zero q1 q2] := fun u _ _ =>
      freshInCtx_cons (paid7_not_free (termBelow_not_mem hm (by omega)) (by simp [Term.vars]) (termBelow_not_mem hq1 (by omega)) (termBelow_not_mem hq2 (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 806 → u ∉ (Form.and (.eq q1 .zero) (.eq q2 .zero)).freeVars := fun u _ _ =>
      not_mem_freeVars_and (not_mem_freeVars_eq_pair (termBelow_not_mem hq1 (by omega)) (by simp [Term.vars]))
        (not_mem_freeVars_eq_pair (termBelow_not_mem hq2 (by omega)) (by simp [Term.vars]))
    have hNF_zero : ∀ u, 800 ≤ u → u ≤ 806 → u ∉ (Form.ex hv0 (.eq (tagT 1 (tup4 (.succ m) .zero q1 q2)) (tagT 1 (tup4 .zero (.var hv0) (.var hv0) .zero)))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_eq_pair (not_mem_tagT_vars (not_mem_tup4_vars (termBelow_not_mem hm (by omega)) (by simp [Term.vars]) (termBelow_not_mem hq1 (by omega)) (termBelow_not_mem hq2 (by omega))))
          (not_mem_tagT_vars (not_mem_tup4_vars (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars])))))
    have hNF_nil : ∀ u, 800 ≤ u → u ≤ 806 → u ∉ (Form.ex hv0 (.eq (tagT 1 (tup4 (.succ m) .zero q1 q2)) (tagT 1 (tup4 (.succ (.var hv0)) .zero .zero .zero)))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_eq_pair (not_mem_tagT_vars (not_mem_tup4_vars (termBelow_not_mem hm (by omega)) (by simp [Term.vars]) (termBelow_not_mem hq1 (by omega)) (termBelow_not_mem hq2 (by omega))))
          (not_mem_tagT_vars (not_mem_tup4_vars (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))))
    have hNF7 : ∀ u, 800 ≤ u → u ≤ 806 →
        u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6
          (.and (.and (.eq (tagT 1 (tup4 (.succ m) .zero q1 q2)) (tagT 1 (tup4 (.succ (.var hv0)) (push7T (.var hv1) (.var hv2)) (.var hv3) (.var hv4))))
                      (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix)))
                (.and (Snoc7 (.var hv2) (.var hv1) (.var hv5))
                (.and (Paid7 (.var hv0) (.var hv5) (.var hv3) (.var hv6))
                      (Snoc7 (.var hv6) (.var hv1) (.var hv4)))))))))))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · by_cases h2 : u = hv2
          · subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
          · by_cases h3 : u = hv3
            · subst h3; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))
            · by_cases h4 : u = hv4
              · subst h4; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _))))))))
              · by_cases h5 : u = hv5
                · subst h5; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv5 _))))))))))
                · have h6 : u = hv6 := by omega
                  subst h6; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv6 _))))))))))))
    refine orE he (paid7_tag0_absurd (termBelow_tup4 (termBelow_succ hm) tb0 hq1 hq2)
      (fun u h1 h2 => freshInCtx_cons (by
        intro hm'; simp only [Form.or, Form.ex, Form.and, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hm'
        rcases hm' with ⟨ha, _⟩ | ⟨⟨⟨⟨hb, _⟩, _⟩, _⟩, _⟩
        · rcases ha with (h' | h') | (h' | h')
          · exact not_mem_tagT_vars (not_mem_tup4_vars (termBelow_not_mem hm (by omega)) (by simp [Term.vars]) (termBelow_not_mem hq1 (by omega)) (termBelow_not_mem hq2 (by omega))) h'
          · exact not_mem_tagT_vars (not_mem_tup3_vars (by simp [Term.vars]) (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]))) h'
          · simp [Term.vars] at h'; omega
          · rw [radix, term_vars_num] at h'; simp [Term.vars] at h'; omega
        · omega) (hFr u h1 (by omega))) (fun u h1 h2 => hG u h1 (by omega)) assumeHead)
      (orE assumeHead ?_ (orE assumeHead ?_ ?_))
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _)
        (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv0 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv0 (by omega) (by omega)) (hNF7 hv0 (by omega) (by omega))))
          (hFr hv0 (by omega) (by omega)))) (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (succNeZero m) (andEL (tup4_inj (tagT_inj_same assumeHead))))
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _)
        (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv0 (by omega) (by omega)) (hNF7 hv0 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv0 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv0 (by omega) (by omega)) (hNF7 hv0 (by omega) (by omega))))
            (hFr hv0 (by omega) (by omega))))) (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact andI (andEL (andER (andER (tup4_inj (tagT_inj_same assumeHead)))))
        (andER (andER (andER (tup4_inj (tagT_inj_same assumeHead)))))
    · refine exE7 hv0 hv1 hv2 hv3 hv4 hv5 hv6
        (freshInCtx_cons (hNF7 hv0 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv0 (by omega) (by omega)) (hNF7 hv0 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv0 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv0 (by omega) (by omega)) (hNF7 hv0 (by omega) (by omega)))) (hFr hv0 (by omega) (by omega)))))
        (freshInCtx_cons (hNF7 hv1 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv1 (by omega) (by omega)) (hNF7 hv1 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv1 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv1 (by omega) (by omega)) (hNF7 hv1 (by omega) (by omega)))) (hFr hv1 (by omega) (by omega)))))
        (freshInCtx_cons (hNF7 hv2 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv2 (by omega) (by omega)) (hNF7 hv2 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv2 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv2 (by omega) (by omega)) (hNF7 hv2 (by omega) (by omega)))) (hFr hv2 (by omega) (by omega)))))
        (freshInCtx_cons (hNF7 hv3 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv3 (by omega) (by omega)) (hNF7 hv3 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv3 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv3 (by omega) (by omega)) (hNF7 hv3 (by omega) (by omega)))) (hFr hv3 (by omega) (by omega)))))
        (freshInCtx_cons (hNF7 hv4 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv4 (by omega) (by omega)) (hNF7 hv4 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv4 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv4 (by omega) (by omega)) (hNF7 hv4 (by omega) (by omega)))) (hFr hv4 (by omega) (by omega)))))
        (freshInCtx_cons (hNF7 hv5 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv5 (by omega) (by omega)) (hNF7 hv5 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv5 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv5 (by omega) (by omega)) (hNF7 hv5 (by omega) (by omega)))) (hFr hv5 (by omega) (by omega)))))
        (freshInCtx_cons (hNF7 hv6 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv6 (by omega) (by omega)) (hNF7 hv6 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv6 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv6 (by omega) (by omega)) (hNF7 hv6 (by omega) (by omega)))) (hFr hv6 (by omega) (by omega)))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega))
        (hG hv3 (by omega) (by omega)) (hG hv4 (by omega) (by omega)) (hG hv5 (by omega) (by omega)) (hG hv6 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7T_ne_zero (andEL (andER (andEL assumeHead)))) (eqSymm (andEL (andER (tup4_inj (tagT_inj_same (andEL (andEL assumeHead))))))))
  exact impE (ofDerives hClosed) h

private theorem paid7_elim_succ_cons_raw {Γ : List Form} (qrV midV : Nat) {m d t q1 q2 : Term}
    (hqrV : qrV < 800) (hmidV : midV < 800) (hne : qrV ≠ midV)
    (hm : TermBelow 800 m) (hd : TermBelow 800 d) (ht : TermBelow 800 t) (hq1 : TermBelow 800 q1) (hq2 : TermBelow 800 q2)
    (hqr_nf : qrV ∉ m.vars ∧ qrV ∉ d.vars ∧ qrV ∉ t.vars ∧ qrV ∉ q1.vars ∧ qrV ∉ q2.vars)
    (hmid_nf : midV ∉ m.vars ∧ midV ∉ d.vars ∧ midV ∉ t.vars ∧ midV ∉ q1.vars ∧ midV ∉ q2.vars)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (h : Prov Γ (Paid7 (.succ m) (push7T d t) q1 q2)) :
    Prov Γ (.ex qrV (.ex midV (.and (Snoc7 t d (.var qrV)) (.and (Paid7 m (.var qrV) q1 (.var midV)) (Snoc7 (.var midV) d q2))))) := by
  let Q := Form.ex qrV (.ex midV (.and (Snoc7 t d (.var qrV)) (.and (Paid7 m (.var qrV) q1 (.var midV)) (Snoc7 (.var midV) d q2))))
  have hClosed : Prov [] (.imp (.lt .zero d) (.imp (.lt d radix) (.imp (Paid7 (.succ m) (push7T d t) q1 q2) Q))) := by
    refine impI (impI (impI ?_))
    let Δ0 := [Paid7 (.succ m) (push7T d t) q1 q2, .lt d radix, .lt .zero d]
    have he : Prov Δ0 _ := horn_elim paid7Body_valid (termBelow_tagT 1 (termBelow_tup4 (termBelow_succ hm) (termBelow_push7T hd ht) hq1 hq2)) assumeHead
    rw [paid7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 806 → FreshInCtx u Δ0 := fun u _ _ =>
      freshInCtx_cons (paid7_not_free (termBelow_not_mem hm (by omega)) (not_mem_push7T (termBelow_not_mem hd (by omega)) (termBelow_not_mem ht (by omega)))
          (termBelow_not_mem hq1 (by omega)) (termBelow_not_mem hq2 (by omega)))
        (freshInCtx_cons (not_mem_freeVars_lt (termBelow_not_mem hd (by omega)) (by rw [radix, term_vars_num]; simp))
          (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (termBelow_not_mem hd (by omega))) (freshInCtx_nil _)))
    have hG : ∀ u, 800 ≤ u → u ≤ 806 → u ∉ Q.freeVars := fun u _ _ =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (snoc7_not_free (termBelow_not_mem ht (by omega)) (termBelow_not_mem hd (by omega)) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (paid7_not_free (termBelow_not_mem hm (by omega)) (by simp [Term.vars]; omega) (termBelow_not_mem hq1 (by omega)) (by simp [Term.vars]; omega))
          (snoc7_not_free (by simp [Term.vars]; omega) (termBelow_not_mem hd (by omega)) (termBelow_not_mem hq2 (by omega))))))))
    have hNF_zero : ∀ u, 800 ≤ u → u ≤ 806 → u ∉ (Form.ex hv0 (.eq (tagT 1 (tup4 (.succ m) (push7T d t) q1 q2)) (tagT 1 (tup4 .zero (.var hv0) (.var hv0) .zero)))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_eq_pair
          (not_mem_tagT_vars (not_mem_tup4_vars (termBelow_not_mem hm (by omega)) (not_mem_push7T (termBelow_not_mem hd (by omega)) (termBelow_not_mem ht (by omega))) (termBelow_not_mem hq1 (by omega)) (termBelow_not_mem hq2 (by omega))))
          (not_mem_tagT_vars (not_mem_tup4_vars (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars])))))
    have hNF_nil : ∀ u, 800 ≤ u → u ≤ 806 → u ∉ (Form.ex hv0 (.eq (tagT 1 (tup4 (.succ m) (push7T d t) q1 q2)) (tagT 1 (tup4 (.succ (.var hv0)) .zero .zero .zero)))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_eq_pair
          (not_mem_tagT_vars (not_mem_tup4_vars (termBelow_not_mem hm (by omega)) (not_mem_push7T (termBelow_not_mem hd (by omega)) (termBelow_not_mem ht (by omega))) (termBelow_not_mem hq1 (by omega)) (termBelow_not_mem hq2 (by omega))))
          (not_mem_tagT_vars (not_mem_tup4_vars (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))))
    have hNF7 : ∀ u, 800 ≤ u → u ≤ 806 →
        u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6
          (.and (.and (.eq (tagT 1 (tup4 (.succ m) (push7T d t) q1 q2)) (tagT 1 (tup4 (.succ (.var hv0)) (push7T (.var hv1) (.var hv2)) (.var hv3) (.var hv4))))
                      (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix)))
                (.and (Snoc7 (.var hv2) (.var hv1) (.var hv5))
                (.and (Paid7 (.var hv0) (.var hv5) (.var hv3) (.var hv6))
                      (Snoc7 (.var hv6) (.var hv1) (.var hv4)))))))))))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · by_cases h2 : u = hv2
          · subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
          · by_cases h3 : u = hv3
            · subst h3; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))
            · by_cases h4 : u = hv4
              · subst h4; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _))))))))
              · by_cases h5 : u = hv5
                · subst h5; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv5 _))))))))))
                · have h6 : u = hv6 := by omega
                  subst h6; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv6 _))))))))))))
    refine orE he (paid7_tag0_absurd (termBelow_tup4 (termBelow_succ hm) (termBelow_push7T hd ht) hq1 hq2)
      (fun u h1 h2 => freshInCtx_cons (by
        intro hm'; simp only [Form.or, Form.ex, Form.and, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hm'
        rcases hm' with ⟨ha, _⟩ | ⟨⟨⟨⟨hb, _⟩, _⟩, _⟩, _⟩
        · rcases ha with (h' | h') | (h' | h')
          · exact not_mem_tagT_vars (not_mem_tup4_vars (termBelow_not_mem hm (by omega)) (not_mem_push7T (termBelow_not_mem hd (by omega)) (termBelow_not_mem ht (by omega))) (termBelow_not_mem hq1 (by omega)) (termBelow_not_mem hq2 (by omega))) h'
          · exact not_mem_tagT_vars (not_mem_tup3_vars (by simp [Term.vars]) (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]))) h'
          · simp [Term.vars] at h'; omega
          · rw [radix, term_vars_num] at h'; simp [Term.vars] at h'; omega
        · omega) (hFr u h1 (by omega))) (fun u h1 h2 => hG u h1 (by omega)) assumeHead)
      (orE assumeHead ?_ (orE assumeHead ?_ ?_))
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _)
        (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv0 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv0 (by omega) (by omega)) (hNF7 hv0 (by omega) (by omega))))
          (hFr hv0 (by omega) (by omega)))) (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (succNeZero m) (andEL (tup4_inj (tagT_inj_same assumeHead))))
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _)
        (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv0 (by omega) (by omega)) (hNF7 hv0 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv0 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv0 (by omega) (by omega)) (hNF7 hv0 (by omega) (by omega))))
            (hFr hv0 (by omega) (by omega))))) (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7T_ne_zero (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (andEL (andER (tup4_inj (tagT_inj_same assumeHead)))))
    · refine exE7 hv0 hv1 hv2 hv3 hv4 hv5 hv6
        (freshInCtx_cons (hNF7 hv0 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv0 (by omega) (by omega)) (hNF7 hv0 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv0 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv0 (by omega) (by omega)) (hNF7 hv0 (by omega) (by omega)))) (hFr hv0 (by omega) (by omega)))))
        (freshInCtx_cons (hNF7 hv1 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv1 (by omega) (by omega)) (hNF7 hv1 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv1 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv1 (by omega) (by omega)) (hNF7 hv1 (by omega) (by omega)))) (hFr hv1 (by omega) (by omega)))))
        (freshInCtx_cons (hNF7 hv2 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv2 (by omega) (by omega)) (hNF7 hv2 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv2 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv2 (by omega) (by omega)) (hNF7 hv2 (by omega) (by omega)))) (hFr hv2 (by omega) (by omega)))))
        (freshInCtx_cons (hNF7 hv3 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv3 (by omega) (by omega)) (hNF7 hv3 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv3 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv3 (by omega) (by omega)) (hNF7 hv3 (by omega) (by omega)))) (hFr hv3 (by omega) (by omega)))))
        (freshInCtx_cons (hNF7 hv4 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv4 (by omega) (by omega)) (hNF7 hv4 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv4 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv4 (by omega) (by omega)) (hNF7 hv4 (by omega) (by omega)))) (hFr hv4 (by omega) (by omega)))))
        (freshInCtx_cons (hNF7 hv5 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv5 (by omega) (by omega)) (hNF7 hv5 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv5 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv5 (by omega) (by omega)) (hNF7 hv5 (by omega) (by omega)))) (hFr hv5 (by omega) (by omega)))))
        (freshInCtx_cons (hNF7 hv6 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNF_nil hv6 (by omega) (by omega)) (hNF7 hv6 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNF_zero hv6 (by omega) (by omega)) (not_mem_freeVars_or (hNF_nil hv6 (by omega) (by omega)) (hNF7 hv6 (by omega) (by omega)))) (hFr hv6 (by omega) (by omega)))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega))
        (hG hv3 (by omega) (by omega)) (hG hv4 (by omega) (by omega)) (hG hv5 (by omega) (by omega)) (hG hv6 (by omega) (by omega)) assumeHead ?_
      let b0 := Form.eq (tagT 1 (tup4 (.succ m) (push7T d t) q1 q2)) (tagT 1 (tup4 .zero (.var hv0) (.var hv0) .zero))
      let b1 := Form.eq (tagT 1 (tup4 (.succ m) (push7T d t) q1 q2)) (tagT 1 (tup4 (.succ (.var hv0)) .zero .zero .zero))
      let b2 := Form.and (.and (.eq (tagT 1 (tup4 (.succ m) (push7T d t) q1 q2)) (tagT 1 (tup4 (.succ (.var hv0)) (push7T (.var hv1) (.var hv2)) (.var hv3) (.var hv4))))
        (.and (.lt .zero (.var hv1)) (.lt (.var hv1) radix)))
        (.and (Snoc7 (.var hv2) (.var hv1) (.var hv5)) (.and (Paid7 (.var hv0) (.var hv5) (.var hv3) (.var hv6)) (Snoc7 (.var hv6) (.var hv1) (.var hv4))))
      have hFreshLow : ∀ v, v < 800 → (v ∉ m.vars ∧ v ∉ d.vars ∧ v ∉ t.vars ∧ v ∉ q1.vars ∧ v ∉ q2.vars) →
          FreshInCtx v (b2 :: .ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 b2)))))) ::
            .or (.ex hv0 b1) (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 b2))))))) ::
            .or (.ex hv0 b0) (.or (.ex hv0 b1) (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 b2)))))))) :: Δ0) := fun v hv hnf => by
        have hb0 : v ∉ b0.freeVars := not_mem_freeVars_eq_pair
          (not_mem_tagT_vars (not_mem_tup4_vars hnf.1 (not_mem_push7T hnf.2.1 hnf.2.2.1) hnf.2.2.2.1 hnf.2.2.2.2))
          (not_mem_tagT_vars (not_mem_tup4_vars (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars])))
        have hb1 : v ∉ b1.freeVars := not_mem_freeVars_eq_pair
          (not_mem_tagT_vars (not_mem_tup4_vars hnf.1 (not_mem_push7T hnf.2.1 hnf.2.2.1) hnf.2.2.2.1 hnf.2.2.2.2))
          (not_mem_tagT_vars (not_mem_tup4_vars (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))
        have hb2 : v ∉ b2.freeVars := not_mem_freeVars_and (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (not_mem_tagT_vars (not_mem_tup4_vars hnf.1 (not_mem_push7T hnf.2.1 hnf.2.2.1) hnf.2.2.2.1 hnf.2.2.2.2))
            (not_mem_tagT_vars (not_mem_tup4_vars (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
          (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega)) (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp))))
          (not_mem_freeVars_and (snoc7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (not_mem_freeVars_and (paid7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (snoc7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
        have hex7 : v ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 b2))))))).freeVars :=
          not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hb2)))))))))))))
        exact freshInCtx_cons hb2 (freshInCtx_cons hex7 (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr hb1)) hex7)
          (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr hb0)) (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr hb1)) hex7))
            (freshInCtx_cons (paid7_not_free hnf.1 (not_mem_push7T hnf.2.1 hnf.2.2.1) hnf.2.2.2.1 hnf.2.2.2.2)
              (freshInCtx_cons (not_mem_freeVars_lt hnf.2.1 (by rw [radix, term_vars_num]; simp))
                (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) hnf.2.1) (freshInCtx_nil _)))))))
      refine exE qrV (hFreshLow qrV hqrV hqr_nf) (not_mem_freeVars_ex_self qrV _) (ex_eq_var qrV (.var hv5) (by simp [Term.vars]; omega)) ?_
      refine exE midV (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFreshLow midV hmidV hmid_nf))
        (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self midV _))) (ex_eq_var midV (.var hv6) (by simp [Term.vars]; omega)) ?_
      let Δ1 := Form.eq (.var midV) (.var hv6) :: Form.eq (.var qrV) (.var hv5) :: b2 ::
        .ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 b2)))))) ::
        .or (.ex hv0 b1) (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 b2))))))) ::
        .or (.ex hv0 b0) (.or (.ex hv0 b1) (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.ex hv6 b2)))))))) :: Δ0
      have hB : Prov Δ1 b2 := weakHead (weakHead assumeHead)
      have hT : Prov Δ1 _ := tup4_inj (tagT_inj_same (andEL (andEL hB)))
      have hInj : Prov Δ1 _ := push7T_inj (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        (andER (andER (andEL hB))) (andEL (andER hT))
      have hSn1 : Prov Δ1 (Snoc7 t d (.var qrV)) :=
        snoc7_congr (to900v hv2) (to900v hv1) (to900v hv5) (to900 ht) (to900 hd) (to900 (termBelow_var hqrV))
          (eqSymm (andER hInj)) (eqSymm (andEL hInj)) (eqSymm (weakHead assumeHead)) (andEL (andER hB))
      have hPm : Prov Δ1 (Paid7 m (.var qrV) q1 (.var midV)) :=
        paid7_congr (to900v hv0) (to900v hv5) (to900v hv3) (to900v hv6) (to900 hm) (to900 (termBelow_var hqrV)) (to900 hq1) (to900 (termBelow_var hmidV))
          (eqSymm (succInj (andEL hT))) (eqSymm (weakHead assumeHead)) (eqSymm (andEL (andER (andER hT)))) (eqSymm assumeHead) (andEL (andER (andER hB)))
      have hSn2 : Prov Δ1 (Snoc7 (.var midV) d q2) :=
        snoc7_congr (to900v hv6) (to900v hv1) (to900v hv4) (to900 (termBelow_var hmidV)) (to900 hd) (to900 hq2)
          (eqSymm assumeHead) (eqSymm (andEL hInj)) (eqSymm (andER (andER (andER hT)))) (andER (andER (andER hB)))
      exact exI_self qrV _ (exI_self midV _ (andI hSn1 (andI hPm hSn2)))
  exact impE (impE (impE (ofDerives hClosed) hpos) hlt) h

theorem paid7_nz7 {Γ : List Form} {n q q1 q2 : Term}
    (hn : TermBelow 800 n) (hq : TermBelow 800 q) (hq1 : TermBelow 800 q1) (hq2 : TermBelow 800 q2)
    (hNz : Prov Γ (Nz7 q)) (hP : Prov Γ (Paid7 n q q1 q2)) :
    Prov Γ (.and (Nz7 q1) (Nz7 q2)) := by
  let F (n' q' a' b' : Term) : Form := .imp (Nz7 q') (.imp (Paid7 n' q' a' b') (.and (Nz7 a') (Nz7 b')))
  have hFB : ∀ n' q' a' b', AllBoundIn 800 906 (F n' q' a' b') := fun _ _ _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (paid7_boundIn _ _ _ _) (allBoundIn_and (nz7_boundIn _) (nz7_boundIn _)))
  have hFFV : ∀ n' q' a' b' z, z ∈ (F n' q' a' b').freeVars → z ∈ n'.vars ∨ z ∈ q'.vars ∨ z ∈ a'.vars ∨ z ∈ b'.vars :=
    fun _ _ _ _ z hz => by
      simp only [F, Form.and, Form.freeVars, List.mem_append] at hz
      rcases hz with h1 | h2 | h3 | h4
      · exact Or.inr (Or.inl (nz7_freeVars _ z h1))
      · exact paid7_freeVars _ _ _ _ z h2
      · exact Or.inr (Or.inr (Or.inl (nz7_freeVars _ z h3)))
      · exact Or.inr (Or.inr (Or.inr (nz7_freeVars _ z h4)))
  have hFSub : ∀ n' q' a' b' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F n' q' a' b').subst v s = F (n'.subst v s) (q'.subst v s) (a'.subst v s) (b'.subst v s) :=
    fun _ _ _ _ v hv _ => by simp only [F, Form.and, Form.subst, nz7_subst _ v (by omega), paid7_subst _ _ _ _ v (by omega)]
  have hAll := nat_ind_fn3 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI ?_)
    have hE : Prov [Paid7 .zero (.var 710) (.var 711) (.var 712), Nz7 (.var 710)] _ :=
      paid7_elim_zero (tbv 710) (tbv 711) (tbv 712) assumeHead
    exact andI (nz7_congr (to900v 710) (to900v 711) (eqSymm (andEL hE)) (weakHead assumeHead))
      (nz7_congr (to900 tb0) (to900v 712) (eqSymm (andER hE)) nz7_nil)) (by
    refine impI (impI ?_)
    let IH := Form.all 710 (.all 711 (.all 712 (F (.var 700) (.var 710) (.var 711) (.var 712))))
    let Δ0 := [Paid7 (.succ (.var 700)) (.var 710) (.var 711) (.var 712), Nz7 (.var 710), IH]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (paid7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
          (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                               rcases hFFV _ _ _ _ u hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)))
    have hG : ∀ u, u < 700 → u ∉ (Form.and (Nz7 (.var 711)) (Nz7 (.var 712))).freeVars := fun u hu =>
      not_mem_freeVars_and (nz7_not_free (by simp [Term.vars]; omega)) (nz7_not_free (by simp [Term.vars]; omega))
    refine nz7_cases 600 601 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr 600 (by omega)) (hFr 601 (by omega)) (hG 600 (by omega)) (hG 601 (by omega)) (weakHead assumeHead) ?_ ?_
    · have hP0 : Prov (Form.eq (.var 710) .zero :: Δ0) (Paid7 (.succ (.var 700)) .zero (.var 711) (.var 712)) :=
        paid7_congr (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900v 711) (to900v 712)
          (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v 711) (to900v 712) (eqRefl _) assumeHead (eqRefl _) (eqRefl _) (weakHead assumeHead)
      have hE : Prov (Form.eq (.var 710) .zero :: Δ0) _ := paid7_elim_succ_nil (tbv 700) (tbv 711) (tbv 712) hP0
      exact andI (nz7_congr (to900 tb0) (to900v 711) (eqSymm (andEL hE)) nz7_nil) (nz7_congr (to900 tb0) (to900v 712) (eqSymm (andER hE)) nz7_nil)
    · let bC := Form.and (.and (.eq (.var 710) (push7T (.var 600) (.var 601))) (.and (.lt .zero (.var 600)) (.lt (.var 600) radix))) (Nz7 (.var 601))
      let Δ1 := bC :: Δ0
      have hFr1 : ∀ u, 602 ≤ u → u ≤ 603 → FreshInCtx u Δ1 := fun u _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
            (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp)))) (nz7_not_free (by simp [Term.vars]; omega)))
          (hFr u (by omega))
      have hPc : Prov Δ1 (Paid7 (.succ (.var 700)) (push7T (.var 600) (.var 601)) (.var 711) (.var 712)) :=
        paid7_congr (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900v 711) (to900v 712)
          (to900 (termBelow_succ (tbv 700))) (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900v 711) (to900v 712)
          (eqRefl _) (andEL (andEL assumeHead)) (eqRefl _) (eqRefl _) (weakHead assumeHead)
      have hE : Prov Δ1 _ := paid7_elim_succ_cons_raw 602 603 (by decide) (by decide) (by decide)
        (tbv 700) (tbv 600) (tbv 601) (tbv 711) (tbv 712)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead))) hPc
      refine exE2 602 603 (hFr1 602 (by omega) (by omega)) (hFr1 603 (by omega) (by omega)) (hG 602 (by omega)) (hG 603 (by omega)) hE ?_
      let Δ2 := Form.and (Snoc7 (.var 601) (.var 600) (.var 602))
        (.and (Paid7 (.var 700) (.var 602) (.var 711) (.var 603)) (Snoc7 (.var 603) (.var 600) (.var 712))) :: Δ1
      have hPos : Prov Δ2 (.lt .zero (.var 600)) := andEL (andER (andEL (weakHead assumeHead)))
      have hLt : Prov Δ2 (.lt (.var 600) radix) := andER (andER (andEL (weakHead assumeHead)))
      have hNzT : Prov Δ2 (Nz7 (.var 601)) := andER (weakHead assumeHead)
      have hRotP : Prov Δ2 (Push7 (.var 601) (push7T (.var 600) .zero) (.var 602)) :=
        snoc7_to_push7 (tbv 601) (tbv 600) (tbv 602) hNzT (andEL assumeHead)
      have hNzQr : Prov Δ2 (Nz7 (.var 602)) :=
        push7_nz7 (tbv 601) (termBelow_push7T (tbv 600) tb0) (tbv 602) hNzT (nz7_cons (tbv 600) tb0 hPos hLt nz7_nil) hRotP
      have hIH : Prov Δ2 (F (.var 700) (.var 602) (.var 711) (.var 603)) :=
        inst_all_fn3 (fun q' a' b' => F (.var 700) q' a' b') (fun _ _ _ => hFB _ _ _ _)
          (fun z hz => by rcases hFFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ _ v hv s => by rw [hFSub _ _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
          (tbv 602) (tbv 711) (tbv 603) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hNzPair : Prov Δ2 (.and (Nz7 (.var 711)) (Nz7 (.var 603))) := impE (impE hIH hNzQr) (andEL (andER assumeHead))
      have hOutP : Prov Δ2 (Push7 (.var 603) (push7T (.var 600) .zero) (.var 712)) :=
        snoc7_to_push7 (tbv 603) (tbv 600) (tbv 712) (andER hNzPair) (andER (andER assumeHead))
      have hNzQ2 : Prov Δ2 (Nz7 (.var 712)) :=
        push7_nz7 (tbv 603) (termBelow_push7T (tbv 600) tb0) (tbv 712) (andER hNzPair) (nz7_cons (tbv 600) tb0 hPos hLt nz7_nil) hOutP
      exact andI (andEL hNzPair) hNzQ2) hn hq hq1 hq2
  exact impE (impE hAll hNz) hP

theorem paid7_elim_succ_cons {Γ : List Form} (qrV midV : Nat) {m d t q1 q2 : Term}
    (hqrV : qrV < 800) (hmidV : midV < 800) (hne : qrV ≠ midV)
    (hm : TermBelow 800 m) (hd : TermBelow 800 d) (ht : TermBelow 800 t) (hq1 : TermBelow 800 q1) (hq2 : TermBelow 800 q2)
    (hqr_nf : qrV ∉ m.vars ∧ qrV ∉ d.vars ∧ qrV ∉ t.vars ∧ qrV ∉ q1.vars ∧ qrV ∉ q2.vars)
    (hmid_nf : midV ∉ m.vars ∧ midV ∉ d.vars ∧ midV ∉ t.vars ∧ midV ∉ q1.vars ∧ midV ∉ q2.vars)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix)) (hNzT : Prov Γ (Nz7 t))
    (h : Prov Γ (Paid7 (.succ m) (push7T d t) q1 q2)) :
    Prov Γ (.ex qrV (.ex midV (.and (Push7 t (push7T d .zero) (.var qrV))
      (.and (Paid7 m (.var qrV) q1 (.var midV)) (Push7 (.var midV) (push7T d .zero) q2))))) := by
  let Q := Form.ex qrV (.ex midV (.and (Push7 t (push7T d .zero) (.var qrV))
    (.and (Paid7 m (.var qrV) q1 (.var midV)) (Push7 (.var midV) (push7T d .zero) q2))))
  have hClosed : Prov [] (.imp (.lt .zero d) (.imp (.lt d radix) (.imp (Nz7 t) (.imp (Paid7 (.succ m) (push7T d t) q1 q2) Q)))) := by
    refine impI (impI (impI (impI ?_)))
    let Δ0 := [Paid7 (.succ m) (push7T d t) q1 q2, Nz7 t, .lt d radix, .lt .zero d]
    have hRaw : Prov Δ0 _ := paid7_elim_succ_cons_raw qrV midV hqrV hmidV hne hm hd ht hq1 hq2 hqr_nf hmid_nf
      (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead assumeHead)) assumeHead
    have hFr : ∀ v, (v ∉ m.vars ∧ v ∉ d.vars ∧ v ∉ t.vars ∧ v ∉ q1.vars ∧ v ∉ q2.vars) → FreshInCtx v Δ0 := fun v hnf =>
      freshInCtx_cons (paid7_not_free hnf.1 (not_mem_push7T hnf.2.1 hnf.2.2.1) hnf.2.2.2.1 hnf.2.2.2.2)
        (freshInCtx_cons (nz7_not_free hnf.2.2.1)
          (freshInCtx_cons (not_mem_freeVars_lt hnf.2.1 (by rw [radix, term_vars_num]; simp))
            (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) hnf.2.1) (freshInCtx_nil _))))
    refine exE2 qrV midV (hFr qrV hqr_nf) (hFr midV hmid_nf)
      (not_mem_freeVars_ex_self qrV _) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self midV _))) hRaw ?_
    let Δ1 := Form.and (Snoc7 t d (.var qrV)) (.and (Paid7 m (.var qrV) q1 (.var midV)) (Snoc7 (.var midV) d q2)) :: Δ0
    have hRotP : Prov Δ1 (Push7 t (push7T d .zero) (.var qrV)) :=
      snoc7_to_push7 ht hd (termBelow_var hqrV) (weakHead (weakHead assumeHead)) (andEL assumeHead)
    have hNzQr : Prov Δ1 (Nz7 (.var qrV)) :=
      push7_nz7 ht (termBelow_push7T hd tb0) (termBelow_var hqrV) (weakHead (weakHead assumeHead))
        (nz7_cons hd tb0 (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead (weakHead assumeHead))) nz7_nil) hRotP
    have hNzMid : Prov Δ1 (Nz7 (.var midV)) :=
      andER (paid7_nz7 hm (termBelow_var hqrV) hq1 (termBelow_var hmidV) hNzQr (andEL (andER assumeHead)))
    have hOutP : Prov Δ1 (Push7 (.var midV) (push7T d .zero) q2) :=
      snoc7_to_push7 (termBelow_var hmidV) hd hq2 hNzMid (andER (andER assumeHead))
    exact exI_self qrV _ (exI_self midV _ (andI hRotP (andI (andEL (andER assumeHead)) hOutP)))
  exact impE (impE (impE (impE (ofDerives hClosed) hpos) hlt) hNzT) h

theorem paid7_total {Γ : List Form} (q1V q2V : Nat) {n q : Term}
    (hq1V : q1V < 800) (hq2V : q2V < 800) (hne : q1V ≠ q2V)
    (hn : TermBelow 800 n) (hq : TermBelow 800 q)
    (hq1_nf : q1V ∉ n.vars ∧ q1V ∉ q.vars) (hq2_nf : q2V ∉ n.vars ∧ q2V ∉ q.vars)
    (hNz : Prov Γ (Nz7 q)) : Prov Γ (.ex q1V (.ex q2V (Paid7 n q (.var q1V) (.var q2V)))) := by
  let F (n' q' : Term) : Form := .imp (Nz7 q') (.ex hv0 (.ex hv1 (Paid7 n' q' (.var hv0) (.var hv1))))
  have hFB : ∀ n' q', AllBoundIn 800 906 (F n' q') := fun _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (paid7_boundIn _ _ _ _)))
  have hFSub : ∀ n' q' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n' q').subst v s = F (n'.subst v s) (q'.subst v s) :=
    fun _ _ v hv _ => by
      simp only [F, Form.ex, Form.subst, show hv0 ≠ v by omega, show hv1 ≠ v by omega, ↓reduceIte,
        nz7_subst _ v (by omega), paid7_subst _ _ _ _ v (by omega), Term.subst]
  have hEx800 := impE (nat_ind_fn1 (Γ := Γ) F hFB hFSub (by
    refine impI ?_
    refine exI_below hv0 (.var 710) _ (allBoundIn_ex (by omega) (by omega) (paid7_boundIn _ _ _ _)) (tbv 710) ?_
    simp only [Form.ex, Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte, paid7_subst _ _ _ _ hv0 (Or.inl (by decide)),
      Term.subst, show (710 : Nat) ≠ hv0 by decide]
    refine exI_below hv1 .zero _ (paid7_boundIn _ _ _ _) tb0 ?_
    simp only [paid7_subst _ _ _ _ hv1 (Or.inl (by decide)), Term.subst, show (710 : Nat) ≠ hv1 by decide, ↓reduceIte]
    exact paid7_zero (tbv 710)) (by
    refine impI ?_
    let IH := Form.all 710 (F (.var 700) (.var 710))
    let Δ0 := [Nz7 (.var 710), IH]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp (nz7_not_free (by simp [Term.vars]; omega))
          (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (paid7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))) (freshInCtx_nil _))
    have hG : ∀ u, (u < 700 ∨ (800 ≤ u ∧ u ≤ 801)) → u ∉ (Form.ex hv0 (.ex hv1 (Paid7 (.succ (.var 700)) (.var 710) (.var hv0) (.var hv1)))).freeVars := fun u hu => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (paid7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))
    refine nz7_cases 600 601 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr 600 (by omega)) (hFr 601 (by omega)) (hG 600 (Or.inl (by omega))) (hG 601 (Or.inl (by omega))) assumeHead ?_ ?_
    · refine exI_below hv0 .zero _ (allBoundIn_ex (by omega) (by omega) (paid7_boundIn _ _ _ _)) tb0 ?_
      simp only [Form.ex, Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte, paid7_subst _ _ _ _ hv0 (Or.inl (by decide)),
        Term.subst, show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide]
      refine exI_below hv1 .zero _ (paid7_boundIn _ _ _ _) tb0 ?_
      simp only [paid7_subst _ _ _ _ hv1 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ hv1 by decide, show (710 : Nat) ≠ hv1 by decide, ↓reduceIte]
      exact paid7_congr (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900 tb0) (to900 tb0)
        (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900 tb0) (to900 tb0) (eqRefl _) (eqSymm assumeHead) (eqRefl _) (eqRefl _) (paid7_succ_nil (tbv 700))
    · let bC := Form.and (.and (.eq (.var 710) (push7T (.var 600) (.var 601))) (.and (.lt .zero (.var 600)) (.lt (.var 600) radix))) (Nz7 (.var 601))
      let Δ1 := bC :: Δ0
      have hFr1 : ∀ u, (602 ≤ u ∧ u ≤ 605) ∨ (800 ≤ u ∧ u ≤ 801) → FreshInCtx u Δ1 := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
            (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp)))) (nz7_not_free (by simp [Term.vars]; omega)))
          (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
            (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp (nz7_not_free (by simp [Term.vars]; omega))
              (by by_cases h0 : u = hv0
                  · subst h0; exact not_mem_freeVars_ex_self hv0 _
                  · by_cases h1 : u = hv1
                    · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
                    · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (paid7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))) (freshInCtx_nil _)))
      have hRotEx : Prov Δ1 _ := push7_total 602 (by decide) (tbv 601) (termBelow_push7T (tbv 600) tb0)
        ⟨by simp [Term.vars], not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])⟩ (andER assumeHead)
      refine exE 602 (hFr1 602 (Or.inl ⟨by omega, by omega⟩)) (hG 602 (Or.inl (by omega))) hRotEx ?_
      let Δ2 := Push7 (.var 601) (push7T (.var 600) .zero) (.var 602) :: Δ1
      have hNzQr : Prov Δ2 (Nz7 (.var 602)) :=
        push7_nz7 (tbv 601) (termBelow_push7T (tbv 600) tb0) (tbv 602) (andER (weakHead assumeHead))
          (nz7_cons (tbv 600) tb0 (andEL (andER (andEL (weakHead assumeHead)))) (andER (andER (andEL (weakHead assumeHead)))) nz7_nil) assumeHead
      have hIH : Prov Δ2 (F (.var 700) (.var 602)) :=
        inst_all_fn1 (fun q' => F (.var 700) q') (fun _ => hFB _ _)
          (fun _ v hv s => by rw [hFSub _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
          (tbv 602) (weakHead (weakHead (weakHead assumeHead)))
      have hExM : Prov Δ2 (.ex hv0 (.ex hv1 (Paid7 (.var 700) (.var 602) (.var hv0) (.var hv1)))) := impE hIH hNzQr
      have hFr2 : ∀ u, (603 ≤ u ∧ u ≤ 605) ∨ (800 ≤ u ∧ u ≤ 801) → FreshInCtx u Δ2 := fun u hu =>
        freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
          (hFr1 u (by omega))
      refine exE2 hv0 hv1 (hFr2 hv0 (Or.inr ⟨by omega, by omega⟩)) (hFr2 hv1 (Or.inr ⟨by omega, by omega⟩))
        (hG hv0 (Or.inr ⟨by omega, by omega⟩)) (hG hv1 (Or.inr ⟨by omega, by omega⟩)) hExM ?_
      let Δ3 := Paid7 (.var 700) (.var 602) (.var hv0) (.var hv1) :: Δ2
      have hFr3 : ∀ u, 603 ≤ u → u ≤ 605 → FreshInCtx u Δ3 := fun u _ _ =>
        freshInCtx_cons (paid7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (hFr2 u (Or.inl ⟨by omega, by omega⟩))
      refine exE 603 (hFr3 603 (by omega) (by omega)) (hG 603 (Or.inl (by omega))) (ex_eq_var 603 (.var hv0) (by simp [Term.vars])) ?_
      refine exE 604 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr3 604 (by omega) (by omega)))
        (hG 604 (Or.inl (by omega))) (ex_eq_var 604 (.var hv1) (by simp [Term.vars])) ?_
      let Δ4 := Form.eq (.var 604) (.var hv1) :: Form.eq (.var 603) (.var hv0) :: Δ3
      have hPm : Prov Δ4 (Paid7 (.var 700) (.var 602) (.var 603) (.var 604)) :=
        paid7_congr (to900v 700) (to900v 602) (to900v hv0) (to900v hv1) (to900v 700) (to900v 602) (to900v 603) (to900v 604)
          (eqRefl _) (eqRefl _) (eqSymm (weakHead assumeHead)) (eqSymm assumeHead) (weakHead (weakHead assumeHead))
      have hNz604 : Prov Δ4 (Nz7 (.var 604)) :=
        andER (paid7_nz7 (tbv 700) (tbv 602) (tbv 603) (tbv 604) (weakHead (weakHead (weakHead hNzQr))) hPm)
      have hOutEx : Prov Δ4 _ := push7_total 605 (by decide) (tbv 604) (termBelow_push7T (tbv 600) tb0)
        ⟨by simp [Term.vars], not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])⟩ hNz604
      refine exE 605 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr3 605 (by omega) (by omega))))
        (hG 605 (Or.inl (by omega))) hOutEx ?_
      let Δ5 := Push7 (.var 604) (push7T (.var 600) .zero) (.var 605) :: Δ4
      have hPS : Prov Δ5 (Paid7 (.succ (.var 700)) (.var 710) (.var 603) (.var 605)) :=
        paid7_congr (to900 (termBelow_succ (tbv 700))) (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900v 603) (to900v 605)
          (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900v 603) (to900v 605)
          (eqRefl _) (eqSymm (andEL (andEL (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) (eqRefl _) (eqRefl _)
          (paid7_succ_cons (tbv 700) (tbv 600) (tbv 601) (tbv 603) (tbv 605) (tbv 602) (tbv 604)
            (andEL (andER (andEL (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
            (andER (andER (andEL (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
            (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (weakHead hNz604)
            (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead hPm) assumeHead)
      refine exI_below hv0 (.var 603) _ (allBoundIn_ex (by omega) (by omega) (paid7_boundIn _ _ _ _)) (tbv 603) ?_
      simp only [Form.ex, Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte, paid7_subst _ _ _ _ hv0 (Or.inl (by decide)),
        Term.subst, show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide]
      refine exI_below hv1 (.var 605) _ (paid7_boundIn _ _ _ _) (tbv 605) ?_
      simp only [paid7_subst _ _ _ _ hv1 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ hv1 by decide,
        show (710 : Nat) ≠ hv1 by decide, show (603 : Nat) ≠ hv1 by decide, ↓reduceIte]
      exact hPS) hn hq) hNz
  have hRen : Prov [] (.imp (.ex hv0 (.ex hv1 (Paid7 n q (.var hv0) (.var hv1)))) (.ex q1V (.ex q2V (Paid7 n q (.var q1V) (.var q2V))))) := by
    refine impI ?_
    refine exE2 hv0 hv1 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_nil _))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (paid7_not_free (termBelow_not_mem hn (by omega)) (termBelow_not_mem hq (by omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (paid7_not_free (termBelow_not_mem hn (by omega)) (termBelow_not_mem hq (by omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))
      assumeHead ?_
    refine exE q1V (freshInCtx_cons (paid7_not_free hq1_nf.1 hq1_nf.2 (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (paid7_not_free hq1_nf.1 hq1_nf.2 (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))) (freshInCtx_nil _)))
      (not_mem_freeVars_ex_self q1V _) (ex_eq_var q1V (.var hv0) (by simp [Term.vars]; omega)) ?_
    refine exE q2V (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (paid7_not_free hq2_nf.1 hq2_nf.2 (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (paid7_not_free hq2_nf.1 hq2_nf.2 (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))) (freshInCtx_nil _))))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self q2V _))) (ex_eq_var q2V (.var hv1) (by simp [Term.vars]; omega)) ?_
    exact exI_self q1V _ (exI_self q2V _ (paid7_congr (to900 hn) (to900 hq) (to900v hv0) (to900v hv1)
      (to900 hn) (to900 hq) (to900 (termBelow_var hq1V)) (to900 (termBelow_var hq2V))
      (eqRefl _) (eqRefl _) (eqSymm (weakHead assumeHead)) (eqSymm assumeHead) (weakHead (weakHead assumeHead))))
  exact impE (ofDerives hRen) hEx800

theorem paid7_data7 {Γ : List Form} {n q q1 q2 : Term}
    (hn : TermBelow 800 n) (hq : TermBelow 800 q) (hq1 : TermBelow 800 q1) (hq2 : TermBelow 800 q2)
    (hD : Prov Γ (Data7 q)) (hP : Prov Γ (Paid7 n q q1 q2)) :
    Prov Γ (.and (Data7 q1) (Data7 q2)) := by
  let F (n' q' a' b' : Term) : Form := .imp (Data7 q') (.imp (Paid7 n' q' a' b') (.and (Data7 a') (Data7 b')))
  have hFB : ∀ n' q' a' b', AllBoundIn 800 906 (F n' q' a' b') := fun _ _ _ _ =>
    allBoundIn_imp (data7_boundIn _) (allBoundIn_imp (paid7_boundIn _ _ _ _) (allBoundIn_and (data7_boundIn _) (data7_boundIn _)))
  have hFFV : ∀ n' q' a' b' z, z ∈ (F n' q' a' b').freeVars → z ∈ n'.vars ∨ z ∈ q'.vars ∨ z ∈ a'.vars ∨ z ∈ b'.vars :=
    fun _ _ _ _ z hz => by
      simp only [F, Form.and, Form.freeVars, List.mem_append] at hz
      rcases hz with h1 | h2 | h3 | h4
      · exact Or.inr (Or.inl (data7_freeVars _ z h1))
      · exact paid7_freeVars _ _ _ _ z h2
      · exact Or.inr (Or.inr (Or.inl (data7_freeVars _ z h3)))
      · exact Or.inr (Or.inr (Or.inr (data7_freeVars _ z h4)))
  have hFSub : ∀ n' q' a' b' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F n' q' a' b').subst v s = F (n'.subst v s) (q'.subst v s) (a'.subst v s) (b'.subst v s) :=
    fun _ _ _ _ v hv _ => by simp only [F, Form.and, Form.subst, data7_subst _ v (by omega), paid7_subst _ _ _ _ v (by omega)]
  have hAll := nat_ind_fn3 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI ?_)
    have hE : Prov [Paid7 .zero (.var 710) (.var 711) (.var 712), Data7 (.var 710)] _ :=
      paid7_elim_zero (tbv 710) (tbv 711) (tbv 712) assumeHead
    exact andI (data7_congr (to900v 710) (to900v 711) (eqSymm (andEL hE)) (weakHead assumeHead))
      (data7_congr (to900 tb0) (to900v 712) (eqSymm (andER hE)) data7_nil)) (by
    refine impI (impI ?_)
    let IH := Form.all 710 (.all 711 (.all 712 (F (.var 700) (.var 710) (.var 711) (.var 712))))
    let Δ0 := [Paid7 (.succ (.var 700)) (.var 710) (.var 711) (.var 712), Data7 (.var 710), IH]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (paid7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (data7_not_free (by simp [Term.vars]; omega))
          (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                               rcases hFFV _ _ _ _ u hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)))
    have hG : ∀ u, u < 700 → u ∉ (Form.and (Data7 (.var 711)) (Data7 (.var 712))).freeVars := fun u hu =>
      not_mem_freeVars_and (data7_not_free (by simp [Term.vars]; omega)) (data7_not_free (by simp [Term.vars]; omega))
    have hStepD : ∀ (d : Nat), (0 < d ∧ d < 7) → Prov [] (Data7 (push7 d .zero)) →
        Prov (Form.and (.eq (.var 710) (push7 d (.var 600))) (Data7 (.var 600)) :: Δ0) (.and (Data7 (.var 711)) (Data7 (.var 712))) := fun d hd hDd => by
      let Δ1 := Form.and (.eq (.var 710) (push7 d (.var 600))) (Data7 (.var 600)) :: Δ0
      have hPc : Prov Δ1 (Paid7 (.succ (.var 700)) (push7 d (.var 600)) (.var 711) (.var 712)) :=
        paid7_congr (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900v 711) (to900v 712)
          (to900 (termBelow_succ (tbv 700))) (to900 (termBelow_push7 d (tbv 600))) (to900v 711) (to900v 712)
          (eqRefl _) (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead assumeHead)
      have hE : Prov Δ1 _ := paid7_elim_succ_cons 601 602 (by decide) (by decide) (by decide)
        (tbv 700) (termBelow_num 800 d) (tbv 600) (tbv 711) (tbv 712)
        ⟨by simp [Term.vars], by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (zero_lt_num hd.1) (num_lt_radix hd.2) (data7_to_nz7 (tbv 600) (andER assumeHead)) hPc
      have hFr1 : ∀ u, 601 ≤ u → u ≤ 602 → FreshInCtx u Δ1 := fun u _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (data7_not_free (by simp [Term.vars]; omega))) (hFr u (by omega))
      refine exE2 601 602 (hFr1 601 (by omega) (by omega)) (hFr1 602 (by omega) (by omega)) (hG 601 (by omega)) (hG 602 (by omega)) hE ?_
      let Δ2 := Form.and (Push7 (.var 600) (push7 d .zero) (.var 601))
        (.and (Paid7 (.var 700) (.var 601) (.var 711) (.var 602)) (Push7 (.var 602) (push7 d .zero) (.var 712))) :: Δ1
      have hDQr : Prov Δ2 (Data7 (.var 601)) :=
        push7_data7 (tbv 600) (termBelow_push7 d tb0) (tbv 601) (andER (weakHead assumeHead)) (ofDerives hDd) (andEL assumeHead)
      have hIH : Prov Δ2 (F (.var 700) (.var 601) (.var 711) (.var 602)) :=
        inst_all_fn3 (fun q' a' b' => F (.var 700) q' a' b') (fun _ _ _ => hFB _ _ _ _)
          (fun z hz => by rcases hFFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ _ v hv s => by rw [hFSub _ _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
          (tbv 601) (tbv 711) (tbv 602) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hDPair : Prov Δ2 (.and (Data7 (.var 711)) (Data7 (.var 602))) := impE (impE hIH hDQr) (andEL (andER assumeHead))
      have hDQ2 : Prov Δ2 (Data7 (.var 712)) :=
        push7_data7 (tbv 602) (termBelow_push7 d tb0) (tbv 712) (andER hDPair) (ofDerives hDd) (andER (andER assumeHead))
      exact andI (andEL hDPair) hDQ2
    refine data7_cases 600 (by decide) (tbv 710) (by simp [Term.vars]) (hFr 600 (by omega)) (hG 600 (by omega)) (weakHead assumeHead) ?_ ?_ ?_
    · have hP0 : Prov (Form.eq (.var 710) .zero :: Δ0) (Paid7 (.succ (.var 700)) .zero (.var 711) (.var 712)) :=
        paid7_congr (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900v 711) (to900v 712)
          (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v 711) (to900v 712) (eqRefl _) assumeHead (eqRefl _) (eqRefl _) (weakHead assumeHead)
      have hE : Prov (Form.eq (.var 710) .zero :: Δ0) _ := paid7_elim_succ_nil (tbv 700) (tbv 711) (tbv 712) hP0
      exact andI (data7_congr (to900 tb0) (to900v 711) (eqSymm (andEL hE)) data7_nil) (data7_congr (to900 tb0) (to900v 712) (eqSymm (andER hE)) data7_nil)
    · exact hStepD dX ⟨by decide, by decide⟩ (data7_cons_X tb0 data7_nil)
    · exact hStepD dP ⟨by decide, by decide⟩ (data7_cons_P tb0 data7_nil)) hn hq hq1 hq2
  exact impE (impE hAll hD) hP

/-- Paid rotations preserve the number of `dX` digits: `XCount7 q c → XCount7 q1 c`. -/
theorem paid7_xcount7 {Γ : List Form} {n q q1 q2 c : Term}
    (hn : TermBelow 800 n) (hq : TermBelow 800 q) (hq1 : TermBelow 800 q1) (hq2 : TermBelow 800 q2) (hc : TermBelow 800 c)
    (hD : Prov Γ (Data7 q)) (hP : Prov Γ (Paid7 n q q1 q2)) (hX : Prov Γ (XCount7 q c)) :
    Prov Γ (XCount7 q1 c) := by
  let F (n' q' a' b' : Term) : Form :=
    .imp (Data7 q') (.imp (Paid7 n' q' a' b') (.all hv0 (.imp (XCount7 q' (.var hv0)) (XCount7 a' (.var hv0)))))
  have hFB : ∀ n' q' a' b', AllBoundIn 800 906 (F n' q' a' b') := fun _ _ _ _ =>
    allBoundIn_imp (data7_boundIn _) (allBoundIn_imp (paid7_boundIn _ _ _ _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (xCount7_boundIn _ _) (xCount7_boundIn _ _))))
  have hFFV : ∀ n' q' a' b' z, z ∈ (F n' q' a' b').freeVars → z ∈ n'.vars ∨ z ∈ q'.vars ∨ z ∈ a'.vars ∨ z ∈ b'.vars :=
    fun _ _ _ _ z hz => by
      simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
      rcases hz with h1 | h2 | ⟨h3, hne⟩
      · exact Or.inr (Or.inl (data7_freeVars _ z h1))
      · exact paid7_freeVars _ _ _ _ z h2
      · rcases h3 with h3a | h3b
        · rcases xCount7_freeVars _ _ z h3a with h | h; exact Or.inr (Or.inl h); simp [Term.vars] at h; omega
        · rcases xCount7_freeVars _ _ z h3b with h | h; exact Or.inr (Or.inr (Or.inl h)); simp [Term.vars] at h; omega
  have hFSub : ∀ n' q' a' b' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F n' q' a' b').subst v s = F (n'.subst v s) (q'.subst v s) (a'.subst v s) (b'.subst v s) :=
    fun _ _ _ _ v hv _ => by
      simp only [F, Form.subst, show hv0 ≠ v by omega, ↓reduceIte, data7_subst _ v (by omega),
        paid7_subst _ _ _ _ v (by omega), xCount7_subst _ _ v (by omega), Term.subst]
  have hAll := nat_ind_fn3 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI (impI (allI hv0 (freshInCtx_cons (paid7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (data7_not_free (by simp [Term.vars])) (freshInCtx_nil _))) (impI ?_)))
    have hE : Prov [XCount7 (.var 710) (.var hv0), Paid7 .zero (.var 710) (.var 711) (.var 712), Data7 (.var 710)] _ :=
      paid7_elim_zero (tbv 710) (tbv 711) (tbv 712) (weakHead assumeHead)
    exact xCount7_congr (to900v 710) (to900v hv0) (to900v 711) (to900v hv0) (eqSymm (andEL hE)) (eqRefl _) assumeHead) (by
    refine impI (impI (allI hv0 (freshInCtx_cons (paid7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (data7_not_free (by simp [Term.vars]))
        (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                             rcases hFFV _ _ _ _ hv0 hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h) (freshInCtx_nil _)))) (impI ?_)))
    let IH := Form.all 710 (.all 711 (.all 712 (F (.var 700) (.var 710) (.var 711) (.var 712))))
    let Δ0 := [XCount7 (.var 710) (.var hv0), Paid7 (.succ (.var 700)) (.var 710) (.var 711) (.var 712), Data7 (.var 710), IH]
    have hFr : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (paid7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (data7_not_free (by simp [Term.vars]; omega))
            (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                 rcases hFFV _ _ _ _ u hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _))))
    have hG : ∀ u, u < 700 → u ∉ (XCount7 (.var 711) (.var hv0)).freeVars := fun u hu =>
      xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE 600 (hFr 600 (by omega)) (hG 600 (by omega)) (ex_eq_var 600 (.var hv0) (by simp [Term.vars])) ?_
    let Δ1 := Form.eq (.var 600) (.var hv0) :: Δ0
    have hFr1 : ∀ u, 601 ≤ u → u ≤ 605 → FreshInCtx u Δ1 := fun u _ _ =>
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr u (by omega))
    refine data7_cases 601 (by decide) (tbv 710) (by simp [Term.vars]) (hFr1 601 (by omega) (by omega)) (hG 601 (by omega)) (weakHead (weakHead (weakHead assumeHead))) ?_ ?_ ?_
    · have hP0 : Prov (Form.eq (.var 710) .zero :: Δ1) (Paid7 (.succ (.var 700)) .zero (.var 711) (.var 712)) :=
        paid7_congr (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900v 711) (to900v 712)
          (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v 711) (to900v 712) (eqRefl _) assumeHead (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead)))
      have hE : Prov (Form.eq (.var 710) .zero :: Δ1) _ := paid7_elim_succ_nil (tbv 700) (tbv 711) (tbv 712) hP0
      exact xCount7_congr (to900v 710) (to900v hv0) (to900v 711) (to900v hv0) (eqTrans assumeHead (eqSymm (andEL hE))) (eqRefl _) (weakHead (weakHead assumeHead))
    · -- `710 = push7 dX 601`: `XCount7 601 = 604` with `600 = succ 604`; `XCount7 (601 ++ [X]) = 604 + 1 = succ 604 = 600`!
      let Δ2 := Form.and (.eq (.var 710) (push7 dX (.var 601))) (Data7 (.var 601)) :: Δ1
      have hFr2 : ∀ u, 602 ≤ u → u ≤ 605 → FreshInCtx u Δ2 := fun u _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (data7_not_free (by simp [Term.vars]; omega))) (hFr1 u (by omega) (by omega))
      have hPc : Prov Δ2 (Paid7 (.succ (.var 700)) (push7 dX (.var 601)) (.var 711) (.var 712)) :=
        paid7_congr (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900v 711) (to900v 712)
          (to900 (termBelow_succ (tbv 700))) (to900 (termBelow_push7 dX (tbv 601))) (to900v 711) (to900v 712)
          (eqRefl _) (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead)))
      have hEP : Prov Δ2 _ := paid7_elim_succ_cons 602 603 (by decide) (by decide) (by decide)
        (tbv 700) (termBelow_num 800 dX) (tbv 601) (tbv 711) (tbv 712)
        ⟨by simp [Term.vars], by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (zero_lt_num (by decide)) (num_lt_radix (by decide)) (data7_to_nz7 (tbv 601) (andER assumeHead)) hPc
      refine exE2 602 603 (hFr2 602 (by omega) (by omega)) (hFr2 603 (by omega) (by omega)) (hG 602 (by omega)) (hG 603 (by omega)) hEP ?_
      let Δ3 := Form.and (Push7 (.var 601) (push7 dX .zero) (.var 602))
        (.and (Paid7 (.var 700) (.var 602) (.var 711) (.var 603)) (Push7 (.var 603) (push7 dX .zero) (.var 712))) :: Δ2
      have hXc : Prov Δ3 (XCount7 (push7 dX (.var 601)) (.var 600)) :=
        xCount7_congr (to900v 710) (to900v hv0) (to900 (termBelow_push7 dX (tbv 601))) (to900v 600)
          (andEL (weakHead assumeHead)) (eqSymm (weakHead (weakHead assumeHead))) (weakHead (weakHead (weakHead assumeHead)))
      have hEX : Prov Δ3 _ := xCount7_elim_cons_X 604 (by decide) (tbv 601) (tbv 600) ⟨by simp [Term.vars], by simp [Term.vars]⟩ hXc
      refine exE 604 (freshInCtx_cons (not_mem_freeVars_and (push7_not_free (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]))
        (not_mem_freeVars_and (paid7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (push7_not_free (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars])))) (hFr2 604 (by omega) (by omega)))
        (hG 604 (by omega)) hEX ?_
      let Δ4 := Form.and (.eq (.var 600) (.succ (.var 604))) (XCount7 (.var 601) (.var 604)) :: Δ3
      have hXOne : Prov Δ4 (XCount7 (push7 dX .zero) (.succ .zero)) := xCount7_cons_X tb0 tb0 xCount7_nil
      have hXQr : Prov Δ4 (XCount7 (.var 602) (.add (.var 604) (.succ .zero))) :=
        xCount7_push7 (tbv 601) (termBelow_push7 dX tb0) (tbv 602) (tbv 604) (termBelow_succ tb0)
          (andER (weakHead (weakHead assumeHead))) (andEL (weakHead assumeHead)) (andER assumeHead) hXOne
      have hXQr600 : Prov Δ4 (XCount7 (.var 602) (.var 600)) :=
        xCount7_congr (to900v 602) (to900 (termBelow_add (tbv 604) (termBelow_succ tb0))) (to900v 602) (to900v 600)
          (eqRefl _) (eqTrans (addSucc (.var 604) .zero) (eqTrans (congrSucc (addZero (.var 604))) (eqSymm (andEL assumeHead)))) hXQr
      have hDQr : Prov Δ4 (Data7 (.var 602)) :=
        push7_data7 (tbv 601) (termBelow_push7 dX tb0) (tbv 602) (andER (weakHead (weakHead assumeHead))) (data7_cons_X tb0 data7_nil) (andEL (weakHead assumeHead))
      have hIH : Prov Δ4 (F (.var 700) (.var 602) (.var 711) (.var 603)) :=
        inst_all_fn3 (fun q' a' b' => F (.var 700) q' a' b') (fun _ _ _ => hFB _ _ _ _)
          (fun z hz => by rcases hFFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ _ v hv s => by rw [hFSub _ _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
          (tbv 602) (tbv 711) (tbv 603) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      have hIHAll := impE (impE hIH hDQr) (andEL (andER (weakHead assumeHead)))
      have hInst := allE_below (lo := 800) (hi := 906) hv0 (.var 600) _ (allBoundIn_imp (xCount7_boundIn _ _) (xCount7_boundIn _ _)) (tbv 600) hIHAll
      simp only [Form.subst, xCount7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, show (602 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide, ↓reduceIte] at hInst
      exact xCount7_congr (to900v 711) (to900v 600) (to900v 711) (to900v hv0) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))) (impE hInst hXQr600)
    · -- `710 = push7 dP 601`: `XCount7 601 = 600`, `XCount7 (601 ++ [P]) = 600 + 0 = 600`!
      let Δ2 := Form.and (.eq (.var 710) (push7 dP (.var 601))) (Data7 (.var 601)) :: Δ1
      have hFr2 : ∀ u, 602 ≤ u → u ≤ 603 → FreshInCtx u Δ2 := fun u _ _ =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (data7_not_free (by simp [Term.vars]; omega))) (hFr1 u (by omega) (by omega))
      have hPc : Prov Δ2 (Paid7 (.succ (.var 700)) (push7 dP (.var 601)) (.var 711) (.var 712)) :=
        paid7_congr (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900v 711) (to900v 712)
          (to900 (termBelow_succ (tbv 700))) (to900 (termBelow_push7 dP (tbv 601))) (to900v 711) (to900v 712)
          (eqRefl _) (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead)))
      have hEP : Prov Δ2 _ := paid7_elim_succ_cons 602 603 (by decide) (by decide) (by decide)
        (tbv 700) (termBelow_num 800 dP) (tbv 601) (tbv 711) (tbv 712)
        ⟨by simp [Term.vars], by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (zero_lt_num (by decide)) (num_lt_radix (by decide)) (data7_to_nz7 (tbv 601) (andER assumeHead)) hPc
      refine exE2 602 603 (hFr2 602 (by omega) (by omega)) (hFr2 603 (by omega) (by omega)) (hG 602 (by omega)) (hG 603 (by omega)) hEP ?_
      let Δ3 := Form.and (Push7 (.var 601) (push7 dP .zero) (.var 602))
        (.and (Paid7 (.var 700) (.var 602) (.var 711) (.var 603)) (Push7 (.var 603) (push7 dP .zero) (.var 712))) :: Δ2
      have hXc : Prov Δ3 (XCount7 (push7 dP (.var 601)) (.var 600)) :=
        xCount7_congr (to900v 710) (to900v hv0) (to900 (termBelow_push7 dP (tbv 601))) (to900v 600)
          (andEL (weakHead assumeHead)) (eqSymm (weakHead (weakHead assumeHead))) (weakHead (weakHead (weakHead assumeHead)))
      have hX601 : Prov Δ3 (XCount7 (.var 601) (.var 600)) := xCount7_elim_cons_P (tbv 601) (tbv 600) hXc
      have hXQr : Prov Δ3 (XCount7 (.var 602) (.var 600)) :=
        xCount7_congr (to900v 602) (to900 (termBelow_add (tbv 600) tb0)) (to900v 602) (to900v 600) (eqRefl _) (addZero (.var 600))
          (xCount7_push7 (tbv 601) (termBelow_push7 dP tb0) (tbv 602) (tbv 600) tb0
            (andER (weakHead assumeHead)) (andEL assumeHead) hX601 (xCount7_cons_P tb0 tb0 xCount7_nil))
      have hDQr : Prov Δ3 (Data7 (.var 602)) :=
        push7_data7 (tbv 601) (termBelow_push7 dP tb0) (tbv 602) (andER (weakHead assumeHead)) (data7_cons_P tb0 data7_nil) (andEL assumeHead)
      have hIH : Prov Δ3 (F (.var 700) (.var 602) (.var 711) (.var 603)) :=
        inst_all_fn3 (fun q' a' b' => F (.var 700) q' a' b') (fun _ _ _ => hFB _ _ _ _)
          (fun z hz => by rcases hFFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ _ v hv s => by rw [hFSub _ _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
          (tbv 602) (tbv 711) (tbv 603) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      have hIHAll := impE (impE hIH hDQr) (andEL (andER assumeHead))
      have hInst := allE_below (lo := 800) (hi := 906) hv0 (.var 600) _ (allBoundIn_imp (xCount7_boundIn _ _) (xCount7_boundIn _ _)) (tbv 600) hIHAll
      simp only [Form.subst, xCount7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, show (602 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide, ↓reduceIte] at hInst
      exact xCount7_congr (to900v 711) (to900v 600) (to900v 711) (to900v hv0) (eqRefl _) (weakHead (weakHead assumeHead)) (impE hInst hXQr)) hn hq hq1 hq2
  have hS := impE (impE hAll hD) hP
  have hInst := allE_below (lo := 800) (hi := 906) hv0 c _ (allBoundIn_imp (xCount7_boundIn _ _) (xCount7_boundIn _ _)) hc hS
  simp only [Form.subst, xCount7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free q hv0 c (termBelow_not_mem hq (by omega)),
    term_subst_of_not_free q1 hv0 c (termBelow_not_mem hq1 (by omega))] at hInst
  exact impE hInst hX

/-- Tape identity for `Paid7`: `Push7 (Rev7 q1) q2 = Push7 q2 (Rev7 q)`. -/
theorem paid7_tape {Γ : List Form} {n q q1 q2 rq rq1 out : Term}
    (hn : TermBelow 800 n) (hq : TermBelow 800 q) (hq1 : TermBelow 800 q1) (hq2 : TermBelow 800 q2)
    (hrq : TermBelow 800 rq) (hrq1 : TermBelow 800 rq1) (ho : TermBelow 800 out)
    (hNz : Prov Γ (Nz7 q)) (hP : Prov Γ (Paid7 n q q1 q2))
    (hRq : Prov Γ (Rev7 q rq)) (hRq1 : Prov Γ (Rev7 q1 rq1)) (hLHS : Prov Γ (Push7 rq1 q2 out)) :
    Prov Γ (Push7 q2 rq out) := by
  let F (n' q' a' b' : Term) : Form :=
    .imp (Nz7 q') (.imp (Paid7 n' q' a' b')
      (.ex hv0 (.ex hv1 (.ex hv2 (.and (Rev7 q' (.var hv0)) (.and (Rev7 a' (.var hv1))
        (.and (Push7 (.var hv1) b' (.var hv2)) (Push7 b' (.var hv0) (.var hv2)))))))))
  have hFB : ∀ n' q' a' b', AllBoundIn 800 906 (F n' q' a' b') := fun _ _ _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (paid7_boundIn _ _ _ _)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _))))))))
  have hFFV : ∀ n' q' a' b' z, z ∈ (F n' q' a' b').freeVars → z ∈ n'.vars ∨ z ∈ q'.vars ∨ z ∈ a'.vars ∨ z ∈ b'.vars :=
    fun _ _ _ _ z hz => by
      simp only [F, Form.ex, Form.and, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
      rcases hz with h1 | h2 | ⟨⟨⟨h3, hn2⟩, hn1⟩, hn0⟩
      · exact Or.inr (Or.inl (nz7_freeVars _ z h1))
      · exact paid7_freeVars _ _ _ _ z h2
      · rcases h3 with ha | hb | hc | hd
        · rcases rev7_freeVars _ _ z ha with h | h; exact Or.inr (Or.inl h); simp [Term.vars] at h; omega
        · rcases rev7_freeVars _ _ z hb with h | h; exact Or.inr (Or.inr (Or.inl h)); simp [Term.vars] at h; omega
        · rcases push7_freeVars _ _ _ z hc with h | h | h
          · simp [Term.vars] at h; omega
          · exact Or.inr (Or.inr (Or.inr h))
          · simp [Term.vars] at h; omega
        · rcases push7_freeVars _ _ _ z hd with h | h | h
          · exact Or.inr (Or.inr (Or.inr h))
          · simp [Term.vars] at h; omega
          · simp [Term.vars] at h; omega
  have hFSub : ∀ n' q' a' b' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F n' q' a' b').subst v s = F (n'.subst v s) (q'.subst v s) (a'.subst v s) (b'.subst v s) :=
    fun _ _ _ _ v hv _ => by
      simp only [F, Form.ex, Form.and, Form.subst, show hv0 ≠ v by omega, show hv1 ≠ v by omega, show hv2 ≠ v by omega, ↓reduceIte,
        nz7_subst _ v (by omega), paid7_subst _ _ _ _ v (by omega), rev7_subst _ _ v (by omega), push7_subst_form _ _ _ v (by omega), Term.subst]
  have hEx0 : Prov Γ (.ex hv0 (.ex hv1 (.ex hv2 (.and (Rev7 q (.var hv0)) (.and (Rev7 q1 (.var hv1))
      (.and (Push7 (.var hv1) q2 (.var hv2)) (Push7 q2 (.var hv0) (.var hv2)))))))) :=
    impE (impE (nat_ind_fn3 (Γ := Γ) F hFB hFFV hFSub (by
      refine impI (impI ?_)
      let Δ0 := [Paid7 .zero (.var 710) (.var 711) (.var 712), Nz7 (.var 710)]
      have hExR : Prov Δ0 _ := rev7_total 600 (by decide) (tbv 710) (by simp [Term.vars]) (weakHead assumeHead)
      have hFr : FreshInCtx 600 Δ0 :=
        freshInCtx_cons (paid7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (nz7_not_free (by simp [Term.vars])) (freshInCtx_nil _))
      have hG : 600 ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.and (Rev7 (.var 710) (.var hv0)) (.and (Rev7 (.var 711) (.var hv1))
          (.and (Push7 (.var hv1) (.var 712) (.var hv2)) (Push7 (.var 712) (.var hv0) (.var hv2)))))))).freeVars := by
        intro hm; rcases hFFV .zero (.var 710) (.var 711) (.var 712) 600
          (by simp only [F, Form.freeVars, List.mem_append]; exact Or.inr (Or.inr hm)) with h | h | h | h <;> simp [Term.vars] at h
      refine exE 600 hFr hG hExR ?_
      let Δ1 := Rev7 (.var 710) (.var 600) :: Δ0
      have hE : Prov Δ1 _ := paid7_elim_zero (tbv 710) (tbv 711) (tbv 712) (weakHead assumeHead)
      have hNz600 : Prov Δ1 (Nz7 (.var 600)) := rev7_nz7 (tbv 710) (tbv 600) (weakHead (weakHead assumeHead)) assumeHead
      refine exI_below hv0 (.var 600) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _)))))) (tbv 600) ?_
      simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
        rev7_subst _ _ hv0 (Or.inl (by decide)), push7_subst_form _ _ _ hv0 (Or.inl (by decide)), Term.subst,
        show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide, show (712 : Nat) ≠ hv0 by decide]
      refine exI_below hv1 (.var 600) _ (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _))))) (tbv 600) ?_
      simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte, rev7_subst _ _ hv1 (Or.inl (by decide)),
        push7_subst_form _ _ _ hv1 (Or.inl (by decide)), Term.subst, show (710 : Nat) ≠ hv1 by decide,
        show (711 : Nat) ≠ hv1 by decide, show (712 : Nat) ≠ hv1 by decide, show (600 : Nat) ≠ hv1 by decide]
      refine exI_below hv2 (.var 600) _
        (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _)))) (tbv 600) ?_
      simp only [Form.subst, rev7_subst _ _ hv2 (Or.inl (by decide)), push7_subst_form _ _ _ hv2 (Or.inl (by decide)), Term.subst,
        show (710 : Nat) ≠ hv2 by decide, show (711 : Nat) ≠ hv2 by decide, show (712 : Nat) ≠ hv2 by decide, show (600 : Nat) ≠ hv2 by decide, ↓reduceIte]
      exact andI assumeHead (andI (rev7_congr (to900v 710) (to900v 600) (to900v 711) (to900v 600) (eqSymm (andEL hE)) (eqRefl _) assumeHead)
        (andI (push7_form_congr (to900v 600) (to900 tb0) (to900v 600) (to900v 600) (to900v 712) (to900v 600) (eqRefl _) (eqSymm (andER hE)) (eqRefl _) (push7_zero_right (tbv 600) hNz600))
          (push7_form_congr (to900 tb0) (to900v 600) (to900v 600) (to900v 712) (to900v 600) (to900v 600) (eqSymm (andER hE)) (eqRefl _) (eqRefl _) (push7_nil (tbv 600)))))) (by
      refine impI (impI ?_)
      let IH := Form.all 710 (.all 711 (.all 712 (F (.var 700) (.var 710) (.var 711) (.var 712))))
      let Δ0 := [Paid7 (.succ (.var 700)) (.var 710) (.var 711) (.var 712), Nz7 (.var 710), IH]
      have hFr : ∀ u, (u < 700) ∨ (800 ≤ u ∧ u ≤ 802) → FreshInCtx u Δ0 := fun u hu =>
        freshInCtx_cons (paid7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
            (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                 rcases hFFV _ _ _ _ u hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)))
      have hG : ∀ u, (u < 700) ∨ (800 ≤ u ∧ u ≤ 802) →
          u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.and (Rev7 (.var 710) (.var hv0)) (.and (Rev7 (.var 711) (.var hv1))
            (.and (Push7 (.var hv1) (.var 712) (.var hv2)) (Push7 (.var 712) (.var hv0) (.var hv2)))))))).freeVars := fun u hu hm => by
        rcases hFFV (.succ (.var 700)) (.var 710) (.var 711) (.var 712) u
          (by simp only [F, Form.freeVars, List.mem_append]; exact Or.inr (Or.inr hm)) with h | h | h | h <;> simp [Term.vars] at h <;> omega
      refine nz7_cases 600 601 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr 600 (Or.inl (by omega))) (hFr 601 (Or.inl (by omega))) (hG 600 (Or.inl (by omega))) (hG 601 (Or.inl (by omega))) (weakHead assumeHead) ?_ ?_
      · have hP0 : Prov (Form.eq (.var 710) .zero :: Δ0) (Paid7 (.succ (.var 700)) .zero (.var 711) (.var 712)) :=
          paid7_congr (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900v 711) (to900v 712)
            (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v 711) (to900v 712) (eqRefl _) assumeHead (eqRefl _) (eqRefl _) (weakHead assumeHead)
        have hE : Prov (Form.eq (.var 710) .zero :: Δ0) _ := paid7_elim_succ_nil (tbv 700) (tbv 711) (tbv 712) hP0
        refine exI_below hv0 .zero _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _)))))) tb0 ?_
        simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
          rev7_subst _ _ hv0 (Or.inl (by decide)), push7_subst_form _ _ _ hv0 (Or.inl (by decide)), Term.subst,
          show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide, show (712 : Nat) ≠ hv0 by decide]
        refine exI_below hv1 .zero _ (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _))))) tb0 ?_
        simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte, rev7_subst _ _ hv1 (Or.inl (by decide)),
          push7_subst_form _ _ _ hv1 (Or.inl (by decide)), Term.subst, show (710 : Nat) ≠ hv1 by decide, show (711 : Nat) ≠ hv1 by decide, show (712 : Nat) ≠ hv1 by decide]
        refine exI_below hv2 .zero _
          (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _)))) tb0 ?_
        simp only [Form.subst, rev7_subst _ _ hv2 (Or.inl (by decide)), push7_subst_form _ _ _ hv2 (Or.inl (by decide)), Term.subst,
          show (710 : Nat) ≠ hv2 by decide, show (711 : Nat) ≠ hv2 by decide, show (712 : Nat) ≠ hv2 by decide, ↓reduceIte]
        exact andI (rev7_congr (to900 tb0) (to900 tb0) (to900v 710) (to900 tb0) (eqSymm assumeHead) (eqRefl _) rev7_nil)
          (andI (rev7_congr (to900 tb0) (to900 tb0) (to900v 711) (to900 tb0) (eqSymm (andEL hE)) (eqRefl _) rev7_nil)
            (andI (push7_form_congr (to900 tb0) (to900 tb0) (to900 tb0) (to900 tb0) (to900v 712) (to900 tb0) (eqRefl _) (eqSymm (andER hE)) (eqRefl _) (push7_nil tb0))
              (push7_form_congr (to900 tb0) (to900 tb0) (to900 tb0) (to900v 712) (to900 tb0) (to900 tb0) (eqSymm (andER hE)) (eqRefl _) (eqRefl _) (push7_nil tb0))))
      · let bC := Form.and (.and (.eq (.var 710) (push7T (.var 600) (.var 601))) (.and (.lt .zero (.var 600)) (.lt (.var 600) radix))) (Nz7 (.var 601))
        let Δ1 := bC :: Δ0
        have hFr1 : ∀ u, (602 ≤ u ∧ u ≤ 609) ∨ (800 ≤ u ∧ u ≤ 802) → FreshInCtx u Δ1 := fun u hu =>
          freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
            (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
            (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
              (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp)))) (nz7_not_free (by simp [Term.vars]; omega)))
            (hFr u (by omega))
        have hPc : Prov Δ1 (Paid7 (.succ (.var 700)) (push7T (.var 600) (.var 601)) (.var 711) (.var 712)) :=
          paid7_congr (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900v 711) (to900v 712)
            (to900 (termBelow_succ (tbv 700))) (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900v 711) (to900v 712)
            (eqRefl _) (andEL (andEL assumeHead)) (eqRefl _) (eqRefl _) (weakHead assumeHead)
        have hEP : Prov Δ1 _ := paid7_elim_succ_cons 602 603 (by decide) (by decide) (by decide)
          (tbv 700) (tbv 600) (tbv 601) (tbv 711) (tbv 712)
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead))) (andER assumeHead) hPc
        refine exE2 602 603 (hFr1 602 (Or.inl ⟨by omega, by omega⟩)) (hFr1 603 (Or.inl ⟨by omega, by omega⟩))
          (hG 602 (Or.inl (by omega))) (hG 603 (Or.inl (by omega))) hEP ?_
        let bP := Form.and (Push7 (.var 601) (push7T (.var 600) .zero) (.var 602))
          (.and (Paid7 (.var 700) (.var 602) (.var 711) (.var 603)) (Push7 (.var 603) (push7T (.var 600) .zero) (.var 712)))
        let Δ2 := bP :: Δ1
        have hFr2 : ∀ u, (604 ≤ u ∧ u ≤ 609) ∨ (800 ≤ u ∧ u ≤ 802) → FreshInCtx u Δ2 := fun u hu =>
          freshInCtx_cons (not_mem_freeVars_and (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
            (not_mem_freeVars_and (paid7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))))
            (hFr1 u (by omega))
        have hPos2 : Prov Δ2 (.lt .zero (.var 600)) := andEL (andER (andEL (weakHead assumeHead)))
        have hLt2 : Prov Δ2 (.lt (.var 600) radix) := andER (andER (andEL (weakHead assumeHead)))
        have hNzT2 : Prov Δ2 (Nz7 (.var 601)) := andER (weakHead assumeHead)
        have hNzQr : Prov Δ2 (Nz7 (.var 602)) :=
          push7_nz7 (tbv 601) (termBelow_push7T (tbv 600) tb0) (tbv 602) hNzT2 (nz7_cons (tbv 600) tb0 hPos2 hLt2 nz7_nil) (andEL assumeHead)
        have hIH : Prov Δ2 (F (.var 700) (.var 602) (.var 711) (.var 603)) :=
          inst_all_fn3 (fun q' a' b' => F (.var 700) q' a' b') (fun _ _ _ => hFB _ _ _ _)
            (fun z hz => by rcases hFFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
            (fun _ _ _ v hv s => by rw [hFSub _ _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
            (tbv 602) (tbv 711) (tbv 603) (weakHead (weakHead (weakHead (weakHead assumeHead))))
        have hExIH : Prov Δ2 _ := impE (impE hIH hNzQr) (andEL (andER assumeHead))
        refine exE3 hv0 hv1 hv2 (hFr2 hv0 (Or.inr ⟨by omega, by omega⟩)) (hFr2 hv1 (Or.inr ⟨by omega, by omega⟩)) (hFr2 hv2 (Or.inr ⟨by omega, by omega⟩))
          (hG hv0 (Or.inr ⟨by omega, by omega⟩)) (hG hv1 (Or.inr ⟨by omega, by omega⟩)) (hG hv2 (Or.inr ⟨by omega, by omega⟩)) hExIH ?_
        let bIH := Form.and (Rev7 (.var 602) (.var hv0)) (.and (Rev7 (.var 711) (.var hv1))
          (.and (Push7 (.var hv1) (.var 603) (.var hv2)) (Push7 (.var 603) (.var hv0) (.var hv2))))
        let Δ3 := bIH :: Δ2
        have hFr3 : ∀ u, 604 ≤ u → u ≤ 609 → FreshInCtx u Δ3 := fun u _ _ =>
          freshInCtx_cons (not_mem_freeVars_and (rev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (not_mem_freeVars_and (rev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (not_mem_freeVars_and (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))
            (hFr2 u (Or.inl ⟨by omega, by omega⟩))
        -- 604 = rqr, 605 = rq1, 606 = m0 (`rq1++mid = m0 = mid++rqr`)
        -- 607 = rt (`Rev7 t rt`), 608 = rq (`Push7 rt [d] rq`, so `Rev7 (d::t) rq`!), 609 = m1 (`Push7 m0 [d] m1`)
        refine exE 604 (hFr3 604 (by omega) (by omega)) (hG 604 (Or.inl (by omega))) (ex_eq_var 604 (.var hv0) (by simp [Term.vars])) ?_
        refine exE 605 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr3 605 (by omega) (by omega)))
          (hG 605 (Or.inl (by omega))) (ex_eq_var 605 (.var hv1) (by simp [Term.vars])) ?_
        refine exE 606 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr3 606 (by omega) (by omega))))
          (hG 606 (Or.inl (by omega))) (ex_eq_var 606 (.var hv2) (by simp [Term.vars])) ?_
        let Δ4 := Form.eq (.var 606) (.var hv2) :: Form.eq (.var 605) (.var hv1) :: Form.eq (.var 604) (.var hv0) :: Δ3
        have hFr4 : ∀ u, 607 ≤ u → u ≤ 609 → FreshInCtx u Δ4 := fun u _ _ =>
          freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr3 u (by omega) (by omega))))
        have hNzT4 : Prov Δ4 (Nz7 (.var 601)) := weakHead (weakHead (weakHead (weakHead hNzT2)))
        refine exE 607 (hFr4 607 (by omega) (by omega)) (hG 607 (Or.inl (by omega))) (rev7_total 607 (by decide) (tbv 601) (by simp [Term.vars]) hNzT4) ?_
        let Δ5 := Rev7 (.var 601) (.var 607) :: Δ4
        have hNz607 : Prov Δ5 (Nz7 (.var 607)) := rev7_nz7 (tbv 601) (tbv 607) (weakHead hNzT4) assumeHead
        refine exE 608 (freshInCtx_cons (rev7_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFr4 608 (by omega) (by omega)))
          (hG 608 (Or.inl (by omega))) (push7_total 608 (by decide) (tbv 607) (termBelow_push7T (tbv 600) tb0)
            ⟨by simp [Term.vars], not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])⟩ hNz607) ?_
        let Δ6 := Push7 (.var 607) (push7T (.var 600) .zero) (.var 608) :: Δ5
        have hNzMid6 : Prov Δ6 (Nz7 (.var 603)) :=
          andER (paid7_nz7 (tbv 700) (tbv 602) (tbv 711) (tbv 603)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hNzQr))))))
            (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
        have hNzRq1 : Prov Δ6 (Nz7 (.var 605)) :=
          rev7_nz7 (tbv 711) (tbv 605)
            (andEL (paid7_nz7 (tbv 700) (tbv 602) (tbv 711) (tbv 603)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hNzQr))))))
              (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
            (rev7_congr (to900v 711) (to900v hv1) (to900v 711) (to900v 605) (eqRefl _) (eqSymm (weakHead (weakHead (weakHead assumeHead))))
              (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        have hP605 : Prov Δ6 (Push7 (.var 605) (.var 603) (.var 606)) :=
          push7_form_congr (to900v hv1) (to900v 603) (to900v hv2) (to900v 605) (to900v 603) (to900v 606)
            (eqSymm (weakHead (weakHead (weakHead assumeHead)))) (eqRefl _) (eqSymm (weakHead (weakHead assumeHead)))
            (andEL (andER (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        have hNz606 : Prov Δ6 (Nz7 (.var 606)) := push7_nz7 (tbv 605) (tbv 603) (tbv 606) hNzRq1 hNzMid6 hP605
        refine exE 609 (freshInCtx_cons (push7_not_free (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
          (freshInCtx_cons (rev7_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFr4 609 (by omega) (by omega))))
          (hG 609 (Or.inl (by omega))) (push7_total 609 (by decide) (tbv 606) (termBelow_push7T (tbv 600) tb0)
            ⟨by simp [Term.vars], not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])⟩ hNz606) ?_
        let Δ7 := Push7 (.var 606) (push7T (.var 600) .zero) (.var 609) :: Δ6
        have hPos7 : Prov Δ7 (.lt .zero (.var 600)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hPos2))))))
        have hLt7 : Prov Δ7 (.lt (.var 600) radix) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hLt2))))))
        have hNzT7 : Prov Δ7 (Nz7 (.var 601)) := weakHead (weakHead (weakHead hNzT4))
        have hNzD7 : Prov Δ7 (Nz7 (push7T (.var 600) .zero)) := nz7_cons (tbv 600) tb0 hPos7 hLt7 nz7_nil
        have hP605_7 : Prov Δ7 (Push7 (.var 605) (.var 603) (.var 606)) := weakHead hP605
        have hP603_7 : Prov Δ7 (Push7 (.var 603) (.var 604) (.var 606)) :=
          push7_form_congr (to900v 603) (to900v hv0) (to900v hv2) (to900v 603) (to900v 604) (to900v 606)
            (eqRefl _) (eqSymm (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (eqSymm (weakHead (weakHead (weakHead assumeHead))))
            (andER (andER (andER (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
        have hOut7 : Prov Δ7 (Push7 (.var 603) (push7T (.var 600) .zero) (.var 712)) :=
          andER (andER (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        have hRot7 : Prov Δ7 (Push7 (.var 601) (push7T (.var 600) .zero) (.var 602)) :=
          andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        -- LHS: `Push7 rq1 q2 609` via `push7_assoc_rev` on `rq1, mid, [d]`!
        have hLHS7 : Prov Δ7 (Push7 (.var 605) (.var 712) (.var 609)) :=
          push7_assoc_rev (tbv 605) (tbv 603) (termBelow_push7T (tbv 600) tb0) (tbv 606) (tbv 712) (tbv 609)
            (weakHead hNzRq1) (weakHead hNzMid6) hP605_7 hOut7 assumeHead
        -- `rqr = push7T d rt` because `Rev7 (t ++ [d]) (d :: rt)`!
        have hRevD : Prov Δ7 (Rev7 (push7T (.var 600) .zero) (push7T (.var 600) .zero)) :=
          rev7_cons_push7 (tbv 600) tb0 tb0 (termBelow_push7T (tbv 600) tb0) hPos7 hLt7 nz7_nil rev7_nil (push7_nil (termBelow_push7T (tbv 600) tb0))
        have hRevQrD : Prov Δ7 (Rev7 (.var 602) (push7T (.var 600) (.var 607))) :=
          rev7_push7 (tbv 601) (termBelow_push7T (tbv 600) tb0) (tbv 602) (tbv 607) (termBelow_push7T (tbv 600) tb0) (termBelow_push7T (tbv 600) (tbv 607))
            hNzT7 hNzD7 hRot7 (weakHead (weakHead assumeHead)) hRevD
            (push7_cons (tbv 600) tb0 (tbv 607) (tbv 607) hPos7 hLt7 (push7_nil (tbv 607)))
        have hRevQr604 : Prov Δ7 (Rev7 (.var 602) (.var 604)) :=
          rev7_congr (to900v 602) (to900v hv0) (to900v 602) (to900v 604) (eqRefl _) (eqSymm (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
            (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        have hEq604 : Prov Δ7 (.eq (.var 604) (push7T (.var 600) (.var 607))) :=
          rev7_unique (tbv 602) (tbv 604) (termBelow_push7T (tbv 600) (tbv 607))
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hNzQr))))))) hRevQr604 hRevQrD
        have hPush604D : Prov Δ7 (Push7 (.var 604) (push7T (.var 600) .zero) (push7T (.var 600) (.var 608))) :=
          push7_form_congr (to900 (termBelow_push7T (tbv 600) (tbv 607))) (to900 (termBelow_push7T (tbv 600) tb0)) (to900 (termBelow_push7T (tbv 600) (tbv 608)))
            (to900v 604) (to900 (termBelow_push7T (tbv 600) tb0)) (to900 (termBelow_push7T (tbv 600) (tbv 608)))
            (eqSymm hEq604) (eqRefl _) (eqRefl _)
            (push7_cons (tbv 600) (tbv 607) (termBelow_push7T (tbv 600) tb0) (tbv 608) hPos7 hLt7 (weakHead assumeHead))
        have hNz604 : Prov Δ7 (Nz7 (.var 604)) :=
          nz7_congr (to900 (termBelow_push7T (tbv 600) (tbv 607))) (to900v 604) (eqSymm hEq604)
            (nz7_cons (tbv 600) (tbv 607) hPos7 hLt7 (weakHead (weakHead hNz607)))
        -- `Push7 mid (d :: rq) 609`, then `push7_assoc` on `mid, [d], rq` gives `Push7 q2 rq 609`!
        have hMidDRq : Prov Δ7 (Push7 (.var 603) (push7T (.var 600) (.var 608)) (.var 609)) :=
          push7_assoc_rev (tbv 603) (tbv 604) (termBelow_push7T (tbv 600) tb0) (tbv 606) (termBelow_push7T (tbv 600) (tbv 608)) (tbv 609)
            (weakHead hNzMid6) hNz604 hP603_7 hPush604D assumeHead
        have hRHS7 : Prov Δ7 (Push7 (.var 712) (.var 608) (.var 609)) :=
          push7_assoc (tbv 603) (termBelow_push7T (tbv 600) tb0) (tbv 608) (tbv 712) (termBelow_push7T (tbv 600) (tbv 608)) (tbv 609)
            (weakHead hNzMid6) hOut7 (push7_cons (tbv 600) tb0 (tbv 608) (tbv 608) hPos7 hLt7 (push7_nil (tbv 608))) hMidDRq
        have hRevQ : Prov Δ7 (Rev7 (.var 710) (.var 608)) :=
          rev7_congr (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900v 608) (to900v 710) (to900v 608)
            (eqSymm (andEL (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))) (eqRefl _)
            (rev7_cons_push7 (tbv 600) (tbv 601) (tbv 607) (tbv 608) hPos7 hLt7 hNzT7 (weakHead (weakHead assumeHead)) (weakHead assumeHead))
        have hRevQ1 : Prov Δ7 (Rev7 (.var 711) (.var 605)) :=
          rev7_congr (to900v 711) (to900v hv1) (to900v 711) (to900v 605) (eqRefl _) (eqSymm (weakHead (weakHead (weakHead (weakHead assumeHead)))))
            (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        refine exI_below hv0 (.var 608) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _)))))) (tbv 608) ?_
        simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
          rev7_subst _ _ hv0 (Or.inl (by decide)), push7_subst_form _ _ _ hv0 (Or.inl (by decide)), Term.subst,
          show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide, show (712 : Nat) ≠ hv0 by decide]
        refine exI_below hv1 (.var 605) _ (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _))))) (tbv 605) ?_
        simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte, rev7_subst _ _ hv1 (Or.inl (by decide)),
          push7_subst_form _ _ _ hv1 (Or.inl (by decide)), Term.subst, show (710 : Nat) ≠ hv1 by decide,
          show (711 : Nat) ≠ hv1 by decide, show (712 : Nat) ≠ hv1 by decide, show (608 : Nat) ≠ hv1 by decide]
        refine exI_below hv2 (.var 609) _
          (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _)))) (tbv 609) ?_
        simp only [Form.subst, rev7_subst _ _ hv2 (Or.inl (by decide)), push7_subst_form _ _ _ hv2 (Or.inl (by decide)), Term.subst,
          show (710 : Nat) ≠ hv2 by decide, show (711 : Nat) ≠ hv2 by decide, show (712 : Nat) ≠ hv2 by decide,
          show (608 : Nat) ≠ hv2 by decide, show (605 : Nat) ≠ hv2 by decide, ↓reduceIte]
        exact andI hRevQ (andI hRevQ1 (andI hLHS7 hRHS7))) hn hq hq1 hq2) hNz) hP
  -- Equate existential witnesses via `close_inst7`!
  have hClosed : Prov Γ (.imp (Nz7 q) (.imp (Paid7 n q q1 q2) (.imp (Rev7 q rq) (.imp (Rev7 q1 rq1) (.imp (Push7 rq1 q2 out)
      (.imp (.ex hv0 (.ex hv1 (.ex hv2 (.and (Rev7 q (.var hv0)) (.and (Rev7 q1 (.var hv1))
        (.and (Push7 (.var hv1) q2 (.var hv2)) (Push7 q2 (.var hv0) (.var hv2)))))))) (Push7 q2 rq out))))))) := by
    refine close_inst7 (Γ := Γ)
      (fun n' q' a' b' rq' ra' o' => .imp (Nz7 q') (.imp (Paid7 n' q' a' b') (.imp (Rev7 q' rq') (.imp (Rev7 a' ra') (.imp (Push7 ra' b' o')
        (.imp (.ex hv0 (.ex hv1 (.ex hv2 (.and (Rev7 q' (.var hv0)) (.and (Rev7 a' (.var hv1))
          (.and (Push7 (.var hv1) b' (.var hv2)) (Push7 b' (.var hv0) (.var hv2)))))))) (Push7 b' rq' o')))))))
      (fun _ _ _ _ _ _ _ => allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (paid7_boundIn _ _ _ _) (allBoundIn_imp (rev7_boundIn _ _)
        (allBoundIn_imp (rev7_boundIn _ _) (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
            (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _)))))))
          (push7_boundIn _ _ _)))))))
      (fun _ _ _ _ _ _ _ v hv s => by
        simp only [Form.ex, Form.and, Form.subst, show hv0 ≠ v by omega, show hv1 ≠ v by omega, show hv2 ≠ v by omega, ↓reduceIte,
          nz7_subst _ v (by omega), paid7_subst _ _ _ _ v (by omega), rev7_subst _ _ v (by omega), push7_subst_form _ _ _ v (by omega), Term.subst])
      hn hq hq1 hq2 hrq hrq1 ho ?_
    refine impI (impI (impI (impI (impI (impI ?_)))))
    let exW := Form.ex hv0 (.ex hv1 (.ex hv2 (.and (Rev7 (.var 701) (.var hv0)) (.and (Rev7 (.var 702) (.var hv1))
      (.and (Push7 (.var hv1) (.var 703) (.var hv2)) (Push7 (.var 703) (.var hv0) (.var hv2)))))))
    let Δ := [exW, Push7 (.var 705) (.var 703) (.var 706), Rev7 (.var 702) (.var 705), Rev7 (.var 701) (.var 704),
      Paid7 (.var 700) (.var 701) (.var 702) (.var 703), Nz7 (.var 701)]
    have hFr : ∀ u, (600 ≤ u ∧ u ≤ 603) ∨ (800 ≤ u ∧ u ≤ 802) → FreshInCtx u Δ := fun u hu =>
      freshInCtx_cons (by intro hm; rcases hFFV (.var 700) (.var 701) (.var 702) (.var 703) u
                            (by simp only [F, Form.freeVars, List.mem_append]; exact Or.inr (Or.inr hm)) with h | h | h | h <;> simp [Term.vars] at h <;> omega)
        (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (rev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (rev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (freshInCtx_cons (paid7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))))
    have hG : ∀ u, (600 ≤ u ∧ u ≤ 603) ∨ (800 ≤ u ∧ u ≤ 802) → u ∉ (Push7 (.var 703) (.var 704) (.var 706)).freeVars := fun u hu =>
      push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE3 hv0 hv1 hv2 (hFr hv0 (Or.inr ⟨by omega, by omega⟩)) (hFr hv1 (Or.inr ⟨by omega, by omega⟩)) (hFr hv2 (Or.inr ⟨by omega, by omega⟩))
      (hG hv0 (Or.inr ⟨by omega, by omega⟩)) (hG hv1 (Or.inr ⟨by omega, by omega⟩)) (hG hv2 (Or.inr ⟨by omega, by omega⟩)) assumeHead ?_
    let bW := Form.and (Rev7 (.var 701) (.var hv0)) (.and (Rev7 (.var 702) (.var hv1))
      (.and (Push7 (.var hv1) (.var 703) (.var hv2)) (Push7 (.var 703) (.var hv0) (.var hv2))))
    let Δ1 := bW :: Δ
    have hFr1 : ∀ u, 600 ≤ u → u ≤ 602 → FreshInCtx u Δ1 := fun u _ _ =>
      freshInCtx_cons (not_mem_freeVars_and (rev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (rev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))
        (hFr u (Or.inl ⟨by omega, by omega⟩))
    refine exE 600 (hFr1 600 (by omega) (by omega)) (hG 600 (Or.inl ⟨by omega, by omega⟩)) (ex_eq_var 600 (.var hv0) (by simp [Term.vars])) ?_
    refine exE 601 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr1 601 (by omega) (by omega)))
      (hG 601 (Or.inl ⟨by omega, by omega⟩)) (ex_eq_var 601 (.var hv1) (by simp [Term.vars])) ?_
    refine exE 602 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr1 602 (by omega) (by omega))))
      (hG 602 (Or.inl ⟨by omega, by omega⟩)) (ex_eq_var 602 (.var hv2) (by simp [Term.vars])) ?_
    let Δ2 := Form.eq (.var 602) (.var hv2) :: Form.eq (.var 601) (.var hv1) :: Form.eq (.var 600) (.var hv0) :: Δ1
    have hW : Prov Δ2 bW := weakHead (weakHead (weakHead assumeHead))
    have hNzQ : Prov Δ2 (Nz7 (.var 701)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
    have hPaid : Prov Δ2 (Paid7 (.var 700) (.var 701) (.var 702) (.var 703)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
    have hNzQ1 : Prov Δ2 (Nz7 (.var 702)) := andEL (paid7_nz7 (tbv 700) (tbv 701) (tbv 702) (tbv 703) hNzQ hPaid)
    have hRq0 : Prov Δ2 (Rev7 (.var 701) (.var 600)) :=
      rev7_congr (to900v 701) (to900v hv0) (to900v 701) (to900v 600) (eqRefl _) (eqSymm (weakHead (weakHead assumeHead))) (andEL hW)
    have hRq1_0 : Prov Δ2 (Rev7 (.var 702) (.var 601)) :=
      rev7_congr (to900v 702) (to900v hv1) (to900v 702) (to900v 601) (eqRefl _) (eqSymm (weakHead assumeHead)) (andEL (andER hW))
    have hL0 : Prov Δ2 (Push7 (.var 601) (.var 703) (.var 602)) :=
      push7_form_congr (to900v hv1) (to900v 703) (to900v hv2) (to900v 601) (to900v 703) (to900v 602)
        (eqSymm (weakHead assumeHead)) (eqRefl _) (eqSymm assumeHead) (andEL (andER (andER hW)))
    have hR0 : Prov Δ2 (Push7 (.var 703) (.var 600) (.var 602)) :=
      push7_form_congr (to900v 703) (to900v hv0) (to900v hv2) (to900v 703) (to900v 600) (to900v 602)
        (eqRefl _) (eqSymm (weakHead (weakHead assumeHead))) (eqSymm assumeHead) (andER (andER (andER hW)))
    have hEqRq : Prov Δ2 (.eq (.var 600) (.var 704)) :=
      rev7_unique (tbv 701) (tbv 600) (tbv 704) hNzQ hRq0 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
    have hEqRq1 : Prov Δ2 (.eq (.var 601) (.var 705)) :=
      rev7_unique (tbv 702) (tbv 601) (tbv 705) hNzQ1 hRq1_0 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    have hNzRq1 : Prov Δ2 (Nz7 (.var 705)) := rev7_nz7 (tbv 702) (tbv 705) hNzQ1 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    have hEqO : Prov Δ2 (.eq (.var 602) (.var 706)) :=
      push7_unique (tbv 705) (tbv 703) (tbv 602) (tbv 706) hNzRq1
        (push7_form_congr (to900v 601) (to900v 703) (to900v 602) (to900v 705) (to900v 703) (to900v 602) hEqRq1 (eqRefl _) (eqRefl _) hL0)
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    exact push7_form_congr (to900v 703) (to900v 600) (to900v 602) (to900v 703) (to900v 704) (to900v 706) (eqRefl _) hEqRq hEqO hR0
  exact impE (impE (impE (impE (impE (impE hClosed hNz) hP) hRq) hRq1) hLHS) hEx0

/-- Periodic law for `Paid7`: `q ≠ 0 → Rev7 q2 = Take7 n (Tile7 q n)`. -/
theorem paid7_periodic {Γ : List Form} {n q q1 q2 rq2 tq : Term}
    (hn : TermBelow 800 n) (hq : TermBelow 800 q) (hq1 : TermBelow 800 q1) (hq2 : TermBelow 800 q2)
    (hrq2 : TermBelow 800 rq2) (htq : TermBelow 800 tq)
    (hNz : Prov Γ (Nz7 q)) (hne : Prov Γ (.neg (.eq q .zero)))
    (hP : Prov Γ (Paid7 n q q1 q2)) (hR2 : Prov Γ (Rev7 q2 rq2)) (hT : Prov Γ (Tile7 q n tq)) :
    Prov Γ (Take7 n tq rq2) := by
  let F (n' q' a' b' : Term) : Form :=
    .imp (Nz7 q') (.imp (.neg (.eq q' .zero)) (.imp (Paid7 n' q' a' b')
      (.ex hv0 (.ex hv1 (.and (Rev7 b' (.var hv0)) (.and (Tile7 q' n' (.var hv1)) (Take7 n' (.var hv1) (.var hv0))))))))
  have hFB : ∀ n' q' a' b', AllBoundIn 800 906 (F n' q' a' b') := fun _ _ _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_imp (paid7_boundIn _ _ _ _)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (tile7_boundIn _ _ _) (take7_boundIn _ _ _)))))))
  have hFFV : ∀ n' q' a' b' z, z ∈ (F n' q' a' b').freeVars → z ∈ n'.vars ∨ z ∈ q'.vars ∨ z ∈ a'.vars ∨ z ∈ b'.vars :=
    fun _ _ _ _ z hz => by
      simp only [F, Form.ex, Form.and, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
      rcases hz with h1 | h2 | h3 | ⟨⟨h4, hn1⟩, hn0⟩
      · exact Or.inr (Or.inl (nz7_freeVars _ z h1))
      · rcases h2 with h2a | h2b; exact Or.inr (Or.inl h2a); simp [Term.vars] at h2b
      · exact paid7_freeVars _ _ _ _ z h3
      · rcases h4 with ha | hb | hc
        · rcases rev7_freeVars _ _ z ha with h | h; exact Or.inr (Or.inr (Or.inr h)); simp [Term.vars] at h; omega
        · rcases tile7_freeVars _ _ _ z hb with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; simp [Term.vars] at h; omega
        · rcases take7_freeVars _ _ _ z hc with h | h | h; exact Or.inl h; simp [Term.vars] at h; omega; simp [Term.vars] at h; omega
  have hFSub : ∀ n' q' a' b' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F n' q' a' b').subst v s = F (n'.subst v s) (q'.subst v s) (a'.subst v s) (b'.subst v s) :=
    fun _ _ _ _ v hv _ => by
      simp only [F, Form.ex, Form.and, Form.subst, show hv0 ≠ v by omega, show hv1 ≠ v by omega, ↓reduceIte,
        nz7_subst _ v (by omega), paid7_subst _ _ _ _ v (by omega), rev7_subst _ _ v (by omega),
        tile7_subst _ _ _ v (by omega), take7_subst _ _ _ v (by omega), Term.subst]
  have hEx0 : Prov Γ (.ex hv0 (.ex hv1 (.and (Rev7 q2 (.var hv0)) (.and (Tile7 q n (.var hv1)) (Take7 n (.var hv1) (.var hv0)))))) :=
    impE (impE (impE (nat_ind_fn3 (Γ := Γ) F hFB hFFV hFSub (by
      refine impI (impI (impI ?_))
      have hE : Prov [Paid7 .zero (.var 710) (.var 711) (.var 712), .neg (.eq (.var 710) .zero), Nz7 (.var 710)] _ :=
        paid7_elim_zero (tbv 710) (tbv 711) (tbv 712) assumeHead
      refine exI_below hv0 .zero _ (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (tile7_boundIn _ _ _) (take7_boundIn _ _ _)))) tb0 ?_
      simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte,
        rev7_subst _ _ hv0 (Or.inl (by decide)), tile7_subst _ _ _ hv0 (Or.inl (by decide)),
        take7_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst,
        show (710 : Nat) ≠ hv0 by decide, show (712 : Nat) ≠ hv0 by decide]
      refine exI_below hv1 .zero _
        (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (tile7_boundIn _ _ _) (take7_boundIn _ _ _))) tb0 ?_
      simp only [Form.subst, rev7_subst _ _ hv1 (Or.inl (by decide)), tile7_subst _ _ _ hv1 (Or.inl (by decide)),
        take7_subst _ _ _ hv1 (Or.inl (by decide)), Term.subst, show (710 : Nat) ≠ hv1 by decide, show (712 : Nat) ≠ hv1 by decide, ↓reduceIte]
      exact andI (rev7_congr (to900 tb0) (to900 tb0) (to900v 712) (to900 tb0) (eqSymm (andER hE)) (eqRefl _) rev7_nil)
        (andI (tile7_zero (tbv 710)) (take7_zero tb0))) (by
      refine impI (impI (impI ?_))
      let IH := Form.all 710 (.all 711 (.all 712 (F (.var 700) (.var 710) (.var 711) (.var 712))))
      let Δ0 := [Paid7 (.succ (.var 700)) (.var 710) (.var 711) (.var 712), .neg (.eq (.var 710) .zero), Nz7 (.var 710), IH]
      have hFr : ∀ u, (u < 700) ∨ (800 ≤ u ∧ u ≤ 801) → FreshInCtx u Δ0 := fun u hu =>
        freshInCtx_cons (paid7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])))
            (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
              (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                   rcases hFFV _ _ _ _ u hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _))))
      have hG : ∀ u, (u < 700) ∨ (800 ≤ u ∧ u ≤ 801) →
          u ∉ (Form.ex hv0 (.ex hv1 (.and (Rev7 (.var 712) (.var hv0)) (.and (Tile7 (.var 710) (.succ (.var 700)) (.var hv1))
            (Take7 (.succ (.var 700)) (.var hv1) (.var hv0)))))).freeVars := fun u hu hm => by
        rcases hFFV (.succ (.var 700)) (.var 710) (.var 711) (.var 712) u
          (by simp only [F, Form.freeVars, List.mem_append]; exact Or.inr (Or.inr (Or.inr hm))) with h | h | h | h <;> simp [Term.vars] at h <;> omega
      refine nz7_cases 600 601 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr 600 (Or.inl (by omega))) (hFr 601 (Or.inl (by omega))) (hG 600 (Or.inl (by omega))) (hG 601 (Or.inl (by omega))) (weakHead (weakHead assumeHead)) ?_ ?_
      · exact botE (negE (weakHead (weakHead assumeHead)) assumeHead)
      · let bC := Form.and (.and (.eq (.var 710) (push7T (.var 600) (.var 601))) (.and (.lt .zero (.var 600)) (.lt (.var 600) radix))) (Nz7 (.var 601))
        let Δ1 := bC :: Δ0
        have hFr1 : ∀ u, (602 ≤ u ∧ u ≤ 609) ∨ (800 ≤ u ∧ u ≤ 801) → FreshInCtx u Δ1 := fun u hu =>
          freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
            (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
            (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
              (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp)))) (nz7_not_free (by simp [Term.vars]; omega)))
            (hFr u (by omega))
        have hPc : Prov Δ1 (Paid7 (.succ (.var 700)) (push7T (.var 600) (.var 601)) (.var 711) (.var 712)) :=
          paid7_congr (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900v 711) (to900v 712)
            (to900 (termBelow_succ (tbv 700))) (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900v 711) (to900v 712)
            (eqRefl _) (andEL (andEL assumeHead)) (eqRefl _) (eqRefl _) (weakHead assumeHead)
        have hEP : Prov Δ1 _ := paid7_elim_succ_cons 602 603 (by decide) (by decide) (by decide)
          (tbv 700) (tbv 600) (tbv 601) (tbv 711) (tbv 712)
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead))) (andER assumeHead) hPc
        refine exE2 602 603 (hFr1 602 (Or.inl ⟨by omega, by omega⟩)) (hFr1 603 (Or.inl ⟨by omega, by omega⟩))
          (hG 602 (Or.inl (by omega))) (hG 603 (Or.inl (by omega))) hEP ?_
        let bP := Form.and (Push7 (.var 601) (push7T (.var 600) .zero) (.var 602))
          (.and (Paid7 (.var 700) (.var 602) (.var 711) (.var 603)) (Push7 (.var 603) (push7T (.var 600) .zero) (.var 712)))
        let Δ2 := bP :: Δ1
        have hFr2 : ∀ u, (604 ≤ u ∧ u ≤ 609) ∨ (800 ≤ u ∧ u ≤ 801) → FreshInCtx u Δ2 := fun u hu =>
          freshInCtx_cons (not_mem_freeVars_and (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
            (not_mem_freeVars_and (paid7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))))
            (hFr1 u (by omega))
        have hPos2 : Prov Δ2 (.lt .zero (.var 600)) := andEL (andER (andEL (weakHead assumeHead)))
        have hLt2 : Prov Δ2 (.lt (.var 600) radix) := andER (andER (andEL (weakHead assumeHead)))
        have hNzT2 : Prov Δ2 (Nz7 (.var 601)) := andER (weakHead assumeHead)
        have hNzQr : Prov Δ2 (Nz7 (.var 602)) :=
          push7_nz7 (tbv 601) (termBelow_push7T (tbv 600) tb0) (tbv 602) hNzT2 (nz7_cons (tbv 600) tb0 hPos2 hLt2 nz7_nil) (andEL assumeHead)
        -- Prove `qrot ≠ 0`: since `Push7 t [d] qrot`, `Len7 qrot = Len7 t + 1 > 0`!
        have hNeQr : Prov Δ2 (.neg (.eq (.var 602) .zero)) := by
          refine negI ?_
          have hExLt : Prov (Form.eq (.var 602) .zero :: Δ2) _ := len7_total 604 (by decide) (tbv 601) (by simp [Term.vars]) (weakHead hNzT2)
          refine exE 604 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr2 604 (Or.inl ⟨by omega, by omega⟩)))
            (by intro hm; simp [Form.bot, Form.freeVars, Term.vars] at hm) hExLt ?_
          let Δb := Len7 (.var 601) (.var 604) :: Form.eq (.var 602) .zero :: Δ2
          have hL1 : Prov Δb (Len7 (push7T (.var 600) .zero) (.succ .zero)) :=
            len7_cons (tbv 600) tb0 tb0 (weakHead (weakHead hPos2)) (weakHead (weakHead hLt2)) len7_nil
          have hLq : Prov Δb (Len7 (.var 602) (.add (.var 604) (.succ .zero))) :=
            len7_push7 (tbv 601) (termBelow_push7T (tbv 600) tb0) (tbv 602) (tbv 604) (termBelow_succ tb0)
              (weakHead (weakHead hNzT2)) (andEL (weakHead (weakHead assumeHead))) assumeHead hL1
          have hL0 : Prov Δb (Len7 .zero (.add (.var 604) (.succ .zero))) :=
            len7_congr (to900v 602) (to900 (termBelow_add (tbv 604) (termBelow_succ tb0))) (to900 tb0) (to900 (termBelow_add (tbv 604) (termBelow_succ tb0)))
              (weakHead assumeHead) (eqRefl _) hLq
          exact negE (succNeZero (.add (.var 604) .zero)) (eqTrans (eqSymm (addSucc (.var 604) .zero)) (len7_elim_nil (termBelow_add (tbv 604) (termBelow_succ tb0)) hL0))
        have hIH : Prov Δ2 (F (.var 700) (.var 602) (.var 711) (.var 603)) :=
          inst_all_fn3 (fun q' a' b' => F (.var 700) q' a' b') (fun _ _ _ => hFB _ _ _ _)
            (fun z hz => by rcases hFFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
            (fun _ _ _ v hv s => by rw [hFSub _ _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
            (tbv 602) (tbv 711) (tbv 603) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        have hExIH : Prov Δ2 _ := impE (impE (impE hIH hNzQr) hNeQr) (andEL (andER assumeHead))
        refine exE2 hv0 hv1 (hFr2 hv0 (Or.inr ⟨by omega, by omega⟩)) (hFr2 hv1 (Or.inr ⟨by omega, by omega⟩))
          (hG hv0 (Or.inr ⟨by omega, by omega⟩)) (hG hv1 (Or.inr ⟨by omega, by omega⟩)) hExIH ?_
        let bIH := Form.and (Rev7 (.var 603) (.var hv0)) (.and (Tile7 (.var 602) (.var 700) (.var hv1)) (Take7 (.var 700) (.var hv1) (.var hv0)))
        let Δ3 := bIH :: Δ2
        have hFr3 : ∀ u, 604 ≤ u → u ≤ 609 → FreshInCtx u Δ3 := fun u _ _ =>
          freshInCtx_cons (not_mem_freeVars_and (rev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (not_mem_freeVars_and (tile7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (take7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
            (hFr2 u (Or.inl ⟨by omega, by omega⟩))
        -- 604 = rmid, 605 = tqr (`Tile7 qrot n tqr`), 606 = tq0 (`Tile7 (d::t) n tq0`),
        -- 607 = lhs (`Push7 t tq0 lhs`), 608 = rhs (`Push7 tqr t rhs`), 609 = len (`Len7 tqr len`)
        refine exE 604 (hFr3 604 (by omega) (by omega)) (hG 604 (Or.inl (by omega))) (ex_eq_var 604 (.var hv0) (by simp [Term.vars])) ?_
        refine exE 605 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr3 605 (by omega) (by omega)))
          (hG 605 (Or.inl (by omega))) (ex_eq_var 605 (.var hv1) (by simp [Term.vars])) ?_
        let Δ4 := Form.eq (.var 605) (.var hv1) :: Form.eq (.var 604) (.var hv0) :: Δ3
        have hFr4 : ∀ u, 606 ≤ u → u ≤ 609 → FreshInCtx u Δ4 := fun u _ _ =>
          freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr3 u (by omega) (by omega)))
        have hNzDT4 : Prov Δ4 (Nz7 (push7T (.var 600) (.var 601))) :=
          nz7_cons (tbv 600) (tbv 601) (weakHead (weakHead (weakHead hPos2))) (weakHead (weakHead (weakHead hLt2))) (weakHead (weakHead (weakHead hNzT2)))
        refine exE 606 (hFr4 606 (by omega) (by omega)) (hG 606 (Or.inl (by omega)))
          (tile7_total 606 (by decide) (termBelow_push7T (tbv 600) (tbv 601)) (tbv 700)
            ⟨not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars]), by simp [Term.vars]⟩ hNzDT4) ?_
        let Δ5 := Tile7 (push7T (.var 600) (.var 601)) (.var 700) (.var 606) :: Δ4
        refine exE 607 (freshInCtx_cons (tile7_not_free (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars])) (hFr4 607 (by omega) (by omega)))
          (hG 607 (Or.inl (by omega))) (push7_total 607 (by decide) (tbv 601) (tbv 606) ⟨by simp [Term.vars], by simp [Term.vars]⟩ (weakHead (weakHead (weakHead (weakHead hNzT2))))) ?_
        let Δ6 := Push7 (.var 601) (.var 606) (.var 607) :: Δ5
        have hTqr6 : Prov Δ6 (Tile7 (.var 602) (.var 700) (.var 605)) :=
          tile7_congr (to900v 602) (to900v 700) (to900v hv1) (to900v 602) (to900v 700) (to900v 605)
            (eqRefl _) (eqRefl _) (eqSymm (weakHead (weakHead assumeHead))) (andEL (andER (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        have hNzTqr6 : Prov Δ6 (Nz7 (.var 605)) :=
          tile7_nz7 (tbv 602) (tbv 700) (tbv 605) (weakHead (weakHead (weakHead (weakHead (weakHead hNzQr))))) hTqr6
        refine exE 608 (freshInCtx_cons (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (tile7_not_free (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars])) (hFr4 608 (by omega) (by omega))))
          (hG 608 (Or.inl (by omega))) (push7_total 608 (by decide) (tbv 605) (tbv 601) ⟨by simp [Term.vars], by simp [Term.vars]⟩ hNzTqr6) ?_
        let Δ7 := Push7 (.var 605) (.var 601) (.var 608) :: Δ6
        refine exE 609 (freshInCtx_cons (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (tile7_not_free (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars])) (hFr4 609 (by omega) (by omega)))))
          (hG 609 (Or.inl (by omega))) (len7_total 609 (by decide) (tbv 605) (by simp [Term.vars]) (weakHead hNzTqr6)) ?_
        let Δ8 := Len7 (.var 605) (.var 609) :: Δ7
        have hPos8 : Prov Δ8 (.lt .zero (.var 600)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hPos2))))))
        have hLt8 : Prov Δ8 (.lt (.var 600) radix) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hLt2))))))
        have hNzT8 : Prov Δ8 (Nz7 (.var 601)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hNzT2))))))
        have hNzQr8 : Prov Δ8 (Nz7 (.var 602)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hNzQr))))))
        have hNeQr8 : Prov Δ8 (.neg (.eq (.var 602) .zero)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hNeQr))))))
        have hRot8 : Prov Δ8 (Push7 (.var 601) (push7T (.var 600) .zero) (.var 602)) :=
          andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        have hOut8 : Prov Δ8 (Push7 (.var 603) (push7T (.var 600) .zero) (.var 712)) :=
          andER (andER (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        have hRmid8 : Prov Δ8 (Rev7 (.var 603) (.var 604)) :=
          rev7_congr (to900v 603) (to900v hv0) (to900v 603) (to900v 604) (eqRefl _) (eqSymm (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
            (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        have hTake8 : Prov Δ8 (Take7 (.var 700) (.var 605) (.var 604)) :=
          take7_congr (to900v 700) (to900v hv1) (to900v hv0) (to900v 700) (to900v 605) (to900v 604)
            (eqRefl _) (eqSymm (weakHead (weakHead (weakHead (weakHead assumeHead))))) (eqSymm (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
            (andER (andER (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        -- 1. `Rev7 q2 (d :: rmid)` since `q2 = mid ++ [d]`!
        have hNzMid8 : Prov Δ8 (Nz7 (.var 603)) :=
          andER (paid7_nz7 (tbv 700) (tbv 602) (tbv 711) (tbv 603) hNzQr8
            (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
        have hRevD8 : Prov Δ8 (Rev7 (push7T (.var 600) .zero) (push7T (.var 600) .zero)) :=
          rev7_cons_push7 (tbv 600) tb0 tb0 (termBelow_push7T (tbv 600) tb0) hPos8 hLt8 nz7_nil rev7_nil (push7_nil (termBelow_push7T (tbv 600) tb0))
        have hRevQ2 : Prov Δ8 (Rev7 (.var 712) (push7T (.var 600) (.var 604))) :=
          rev7_push7 (tbv 603) (termBelow_push7T (tbv 600) tb0) (tbv 712) (tbv 604) (termBelow_push7T (tbv 600) tb0) (termBelow_push7T (tbv 600) (tbv 604))
            hNzMid8 (nz7_cons (tbv 600) tb0 hPos8 hLt8 nz7_nil) hOut8 hRmid8 hRevD8
            (push7_cons (tbv 600) tb0 (tbv 604) (tbv 604) hPos8 hLt8 (push7_nil (tbv 604)))
        -- 2. `Tile7 (d::t) (succ n) (d :: lhs)` where `lhs = t ++ tq0 = tqr ++ t = rhs`!
        have hTileS : Prov Δ8 (Tile7 (.var 710) (.succ (.var 700)) (push7T (.var 600) (.var 607))) :=
          tile7_congr (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900 (termBelow_succ (tbv 700))) (to900 (termBelow_push7T (tbv 600) (tbv 607)))
            (to900v 710) (to900 (termBelow_succ (tbv 700))) (to900 (termBelow_push7T (tbv 600) (tbv 607)))
            (eqSymm (andEL (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))) (eqRefl _) (eqRefl _)
            (tile7_succ (termBelow_push7T (tbv 600) (tbv 601)) (tbv 700) (tbv 606) (termBelow_push7T (tbv 600) (tbv 607))
              (weakHead (weakHead (weakHead (weakHead hNzDT4)))) (weakHead (weakHead (weakHead assumeHead)))
              (push7_cons (tbv 600) (tbv 601) (tbv 606) (tbv 607) hPos8 hLt8 (weakHead (weakHead assumeHead))))
        -- 3. `lhs = rhs` (`tile7_rotate`) & `n ≤ len` (`tile7_len7_ge`) & `Take7 n rhs rmid` (`take7_push7_of_le_len`)!
        have hEqLR : Prov Δ8 (.eq (.var 607) (.var 608)) :=
          tile7_rotate (tbv 600) (tbv 601) (tbv 700) (tbv 602) (tbv 606) (tbv 605) (tbv 607) (tbv 608)
            hPos8 hLt8 hNzT8 hRot8 (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead hTqr6))
            (weakHead (weakHead assumeHead)) (weakHead assumeHead)
        have hLe : Prov Δ8 (.le (.var 700) (.var 609)) :=
          tile7_len7_ge (tbv 602) (tbv 700) (tbv 605) (tbv 609) hNzQr8 hNeQr8 (weakHead (weakHead hTqr6)) assumeHead
        have hTakeRhs : Prov Δ8 (Take7 (.var 700) (.var 608) (.var 604)) :=
          take7_push7_of_le_len (tbv 700) (tbv 605) (tbv 601) (tbv 609) (tbv 608) (tbv 604)
            (weakHead (weakHead hNzTqr6)) assumeHead hLe (weakHead assumeHead) hTake8
        have hTakeLhs : Prov Δ8 (Take7 (.var 700) (.var 607) (.var 604)) :=
          take7_congr (to900v 700) (to900v 608) (to900v 604) (to900v 700) (to900v 607) (to900v 604) (eqRefl _) (eqSymm hEqLR) (eqRefl _) hTakeRhs
        have hTakeS : Prov Δ8 (Take7 (.succ (.var 700)) (push7T (.var 600) (.var 607)) (push7T (.var 600) (.var 604))) :=
          take7_succ_cons (tbv 700) (tbv 600) (tbv 607) (tbv 604) hPos8 hLt8 hTakeLhs
        refine exI_below hv0 (push7T (.var 600) (.var 604)) _ (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (tile7_boundIn _ _ _) (take7_boundIn _ _ _)))) (termBelow_push7T (tbv 600) (tbv 604)) ?_
        simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte,
          rev7_subst _ _ hv0 (Or.inl (by decide)), tile7_subst _ _ _ hv0 (Or.inl (by decide)),
          take7_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst,
          show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, show (712 : Nat) ≠ hv0 by decide]
        refine exI_below hv1 (push7T (.var 600) (.var 607)) _
          (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (tile7_boundIn _ _ _) (take7_boundIn _ _ _))) (termBelow_push7T (tbv 600) (tbv 607)) ?_
        simp only [Form.subst, rev7_subst _ _ hv1 (Or.inl (by decide)), tile7_subst _ _ _ hv1 (Or.inl (by decide)),
          take7_subst _ _ _ hv1 (Or.inl (by decide)), push7T_subst, Term.subst,
          show (700 : Nat) ≠ hv1 by decide, show (710 : Nat) ≠ hv1 by decide, show (712 : Nat) ≠ hv1 by decide,
          show (600 : Nat) ≠ hv1 by decide, show (604 : Nat) ≠ hv1 by decide, ↓reduceIte]
        exact andI hRevQ2 (andI hTileS hTakeS)) hn hq hq1 hq2) hNz) hne) hP
  -- Equate witnesses via `close_inst6`!
  have hClosed : Prov Γ (.imp (Nz7 q) (.imp (Paid7 n q q1 q2) (.imp (Rev7 q2 rq2) (.imp (Tile7 q n tq)
      (.imp (.ex hv0 (.ex hv1 (.and (Rev7 q2 (.var hv0)) (.and (Tile7 q n (.var hv1)) (Take7 n (.var hv1) (.var hv0)))))) (Take7 n tq rq2)))))) := by
    refine close_inst6 (Γ := Γ)
      (fun n' q' a' b' rb' tq' => .imp (Nz7 q') (.imp (Paid7 n' q' a' b') (.imp (Rev7 b' rb') (.imp (Tile7 q' n' tq')
        (.imp (.ex hv0 (.ex hv1 (.and (Rev7 b' (.var hv0)) (.and (Tile7 q' n' (.var hv1)) (Take7 n' (.var hv1) (.var hv0)))))) (Take7 n' tq' rb'))))))
      (fun _ _ _ _ _ _ => allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (paid7_boundIn _ _ _ _) (allBoundIn_imp (rev7_boundIn _ _)
        (allBoundIn_imp (tile7_boundIn _ _ _) (allBoundIn_imp
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
            (allBoundIn_and (rev7_boundIn _ _) (allBoundIn_and (tile7_boundIn _ _ _) (take7_boundIn _ _ _))))) (take7_boundIn _ _ _))))))
      (fun _ _ _ _ _ _ v hv s => by
        simp only [Form.ex, Form.and, Form.subst, show hv0 ≠ v by omega, show hv1 ≠ v by omega, ↓reduceIte,
          nz7_subst _ v (by omega), paid7_subst _ _ _ _ v (by omega), rev7_subst _ _ v (by omega),
          tile7_subst _ _ _ v (by omega), take7_subst _ _ _ v (by omega), Term.subst])
      hn hq hq1 hq2 hrq2 htq ?_
    refine impI (impI (impI (impI (impI ?_))))
    let exW := Form.ex hv0 (.ex hv1 (.and (Rev7 (.var 703) (.var hv0)) (.and (Tile7 (.var 701) (.var 700) (.var hv1)) (Take7 (.var 700) (.var hv1) (.var hv0)))))
    let Δ := [exW, Tile7 (.var 701) (.var 700) (.var 705), Rev7 (.var 703) (.var 704),
      Paid7 (.var 700) (.var 701) (.var 702) (.var 703), Nz7 (.var 701)]
    have hFr : ∀ u, (600 ≤ u ∧ u ≤ 602) ∨ (800 ≤ u ∧ u ≤ 801) → FreshInCtx u Δ := fun u hu =>
      freshInCtx_cons (by intro hm; rcases hFFV (.var 700) (.var 701) (.var 702) (.var 703) u
                            (by simp only [F, Form.freeVars, List.mem_append]; exact Or.inr (Or.inr (Or.inr hm))) with h | h | h | h <;> simp [Term.vars] at h <;> omega)
        (freshInCtx_cons (tile7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (rev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (paid7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))
    have hG : ∀ u, (600 ≤ u ∧ u ≤ 602) ∨ (800 ≤ u ∧ u ≤ 801) → u ∉ (Take7 (.var 700) (.var 705) (.var 704)).freeVars := fun u hu =>
      take7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE2 hv0 hv1 (hFr hv0 (Or.inr ⟨by omega, by omega⟩)) (hFr hv1 (Or.inr ⟨by omega, by omega⟩))
      (hG hv0 (Or.inr ⟨by omega, by omega⟩)) (hG hv1 (Or.inr ⟨by omega, by omega⟩)) assumeHead ?_
    let bW := Form.and (Rev7 (.var 703) (.var hv0)) (.and (Tile7 (.var 701) (.var 700) (.var hv1)) (Take7 (.var 700) (.var hv1) (.var hv0)))
    let Δ1 := bW :: Δ
    have hFr1 : ∀ u, 600 ≤ u → u ≤ 601 → FreshInCtx u Δ1 := fun u _ _ =>
      freshInCtx_cons (not_mem_freeVars_and (rev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (tile7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (take7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
        (hFr u (Or.inl ⟨by omega, by omega⟩))
    refine exE 600 (hFr1 600 (by omega) (by omega)) (hG 600 (Or.inl ⟨by omega, by omega⟩)) (ex_eq_var 600 (.var hv0) (by simp [Term.vars])) ?_
    refine exE 601 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr1 601 (by omega) (by omega)))
      (hG 601 (Or.inl ⟨by omega, by omega⟩)) (ex_eq_var 601 (.var hv1) (by simp [Term.vars])) ?_
    let Δ2 := Form.eq (.var 601) (.var hv1) :: Form.eq (.var 600) (.var hv0) :: Δ1
    have hW : Prov Δ2 bW := weakHead (weakHead assumeHead)
    have hNzQ : Prov Δ2 (Nz7 (.var 701)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    have hPaid : Prov Δ2 (Paid7 (.var 700) (.var 701) (.var 702) (.var 703)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    have hNzQ2 : Prov Δ2 (Nz7 (.var 703)) := andER (paid7_nz7 (tbv 700) (tbv 701) (tbv 702) (tbv 703) hNzQ hPaid)
    have hR0 : Prov Δ2 (Rev7 (.var 703) (.var 600)) :=
      rev7_congr (to900v 703) (to900v hv0) (to900v 703) (to900v 600) (eqRefl _) (eqSymm (weakHead assumeHead)) (andEL hW)
    have hT0 : Prov Δ2 (Tile7 (.var 701) (.var 700) (.var 601)) :=
      tile7_congr (to900v 701) (to900v 700) (to900v hv1) (to900v 701) (to900v 700) (to900v 601) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (andEL (andER hW))
    have hTk0 : Prov Δ2 (Take7 (.var 700) (.var 601) (.var 600)) :=
      take7_congr (to900v 700) (to900v hv1) (to900v hv0) (to900v 700) (to900v 601) (to900v 600) (eqRefl _) (eqSymm assumeHead) (eqSymm (weakHead assumeHead)) (andER (andER hW))
    have hEqR : Prov Δ2 (.eq (.var 600) (.var 704)) :=
      rev7_unique (tbv 703) (tbv 600) (tbv 704) hNzQ2 hR0 (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    have hEqT : Prov Δ2 (.eq (.var 601) (.var 705)) :=
      tile7_unique (tbv 701) (tbv 700) (tbv 601) (tbv 705) hNzQ hT0 (weakHead (weakHead (weakHead (weakHead assumeHead))))
    exact take7_congr (to900v 700) (to900v 601) (to900v 600) (to900v 700) (to900v 705) (to900v 704) (eqRefl _) hEqT hEqR hTk0
  exact impE (impE (impE (impE (impE hClosed hNz) hP) hR2) hT) hEx0

end Stair28ToHardy.PaidQueuePA
