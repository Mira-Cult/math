import Stair28ToHardy.PaidQueuePA

/-!
# Clipping Cycle and Canonical Positive-Cut Algebra Inside `BeeperPA.Spec.PA`

Formalizes the remaining pure algebraic bridge from `Stair28/Word.lean`:
1. `ExtendRev7 xs w out`: reverse radix-7 symbol interpreter on a nonempty word `w`
   (`0 ↦ w`, `dX::t` on `d::ds ↦ ExtendRev7 t ((d+1)::ds)`, `dP::t` on `w ↦ ExtendRev7 t (0::w)`),
   with `extendRev7_total`, `extendRev7_unique`, `extendRev7_isWord_ne`, `extendRev7_push7`,
   `extendRev7_pushRun_dX`, `extendRev7_blocks7`, and `extendRev7_retains`.
2. `clipping_cycle`: exact equivalence between `Rev (ExtendRev7 (Take7 j (Blocks7 cur ++ Tile7 (Blocks7 B0) k)) (0::old))`
   and `Rev old ++ TruncStreamCycle B0 cur j` for all `j ≤ Len7 (Blocks7 cur) + k`.
3. `positive_canonical_pa`: combines `plan_guarded_all`, `paid7_tape`, `paid7_periodic`,
   `blocks7_rev`, `extendRev7_retains`, `extendRev7_blocks7`, `blocks7_repZero`, `blocks7_app_out`,
   and `clipping_cycle` to turn the positive-cut output tape into a canonical next word
   `wNext` with `Rev wNext WNext ∧ CandStepWorm W WNext ∧ Blocks7 (wNext ++ [0]) posTape`.
-/
namespace Stair28ToHardy.ClippingPA

open BeeperPA.Spec.PA
open PAKit.ND PAKit.Code PAKit.Horn
open Stair28ToHardy.Radix7Tape Stair28ToHardy.GuardStepPA
open Stair28ToHardy.WormOpsPA Stair28ToHardy.BattleOpsPA
open Stair28ToHardy.PlanCyclePA Stair28ToHardy.CycleCandPA
open Stair28ToHardy.RadixOpsPA Stair28ToHardy.RadixOps2PA
open Stair28ToHardy.BlocksPaidPA Stair28ToHardy.PaidQueuePA
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## 0. Shared Arithmetic & Radix-7 Helpers -/

theorem not_mem_freeVars_le {v : Nat} {a b : Term} (ha : v ∉ a.vars) (hb : v ∉ b.vars) :
    v ∉ (Form.le a b).freeVars :=
  not_mem_freeVars_lt ha hb

theorem addLeCancelL {Γ : List Form} {c a b : Term} (h : Prov Γ (.le (.add c a) (.add c b))) :
    Prov Γ (.le a b) := by
  refine leOrGt a b assumeHead ?_
  have h1 : Prov (.lt b a :: Γ) (.le (.succ b) a) := succLeOfLt assumeHead
  have h2 : Prov (.lt b a :: Γ) (.le (.add c (.succ b)) (.add c a)) := addLeAddL c h1
  have h3 : Prov (.lt b a :: Γ) (.le (.succ (.add c b)) (.add c a)) := leRwL (.add c a) (addSucc c b) h2
  have h4 : Prov (.lt b a :: Γ) (.lt (.add c b) (.add c a)) := ltOfSuccLe h3
  have h5 : Prov (.lt b a :: Γ) (.lt (.add c b) (.add c b)) := ltLeTransCtx h4 (weakHead h)
  exact botE (negE (ltIrrefl (.add c b)) h5)

theorem pushRun_data7_dX {Γ : List Form} {n base out : Term}
    (hn : TermBelow 800 n) (hb : TermBelow 800 base) (ho : TermBelow 800 out)
    (hD : Prov Γ (Data7 base)) (hR : Prov Γ (PushRun (.num dX) n base out)) :
    Prov Γ (Data7 out) := by
  let F (n' b' o' : Term) : Form := .imp (Data7 b') (.imp (PushRun (.num dX) n' b' o') (Data7 o'))
  have hFB : ∀ n' b' o', AllBoundIn 800 906 (F n' b' o') := fun _ _ _ =>
    allBoundIn_imp (data7_boundIn _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (data7_boundIn _))
  have hFFV : ∀ n' b' o' z, z ∈ (F n' b' o').freeVars → z ∈ n'.vars ∨ z ∈ b'.vars ∨ z ∈ o'.vars :=
    fun _ _ _ z hz => by
      simp only [F, Form.freeVars, List.mem_append] at hz
      rcases hz with h1 | h2 | h3
      · exact Or.inr (Or.inl (data7_freeVars _ z h1))
      · rcases pushRun_freeVars _ _ _ _ z h2 with h' | h' | h' | h'
        · rw [term_vars_num] at h'; simp at h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')
      · exact Or.inr (Or.inr (data7_freeVars _ z h3))
  have hFSub : ∀ n' b' o' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F n' b' o').subst v s = F (n'.subst v s) (b'.subst v s) (o'.subst v s) :=
    fun _ _ _ v hv s => by
      simp only [F, Form.subst, data7_subst _ v (by omega), pushRun_subst _ _ _ _ v (by omega), term_subst_num]
  have hAll : Prov Γ (F n base out) := nat_ind_fn2 F hFB hFFV hFSub
    (by
      refine impI (impI ?_)
      have hEq : Prov [PushRun (.num dX) .zero (.var 710) (.var 711), Data7 (.var 710)] (.eq (.var 711) (.var 710)) :=
        pushRun_elim_zero (termBelow_num 800 dX) (tbv 710) (tbv 711) assumeHead
      exact data7_congr (to900v 710) (to900v 711) (eqSymm hEq) (weakHead assumeHead))
    (by
      refine impI (impI ?_)
      let Δ0 := [PushRun (.num dX) (.succ (.var 700)) (.var 710) (.var 711), Data7 (.var 710),
        .all 710 (.all 711 (F (.var 700) (.var 710) (.var 711)))]
      have hFr : FreshInCtx 600 Δ0 :=
        freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (data7_not_free (by simp [Term.vars]))
            (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                 rcases hFFV _ _ _ 600 hm.1.1 with h' | h' | h' <;> simp [Term.vars] at h') (freshInCtx_nil _)))
      have hE : Prov Δ0 (.ex 600 (.and (.eq (.var 711) (push7 dX (.var 600))) (PushRun (.num dX) (.var 700) (.var 710) (.var 600)))) :=
        pushRun_elim_succ 600 (by decide) (termBelow_num 800 dX) (tbv 700) (tbv 710) (tbv 711)
          ⟨by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead
      refine exE 600 hFr (data7_not_free (by simp [Term.vars])) hE ?_
      let Δ1 := Form.and (.eq (.var 711) (push7 dX (.var 600))) (PushRun (.num dX) (.var 700) (.var 710) (.var 600)) :: Δ0
      have hIH : Prov Δ1 (F (.var 700) (.var 710) (.var 600)) :=
        inst_all_fn2 (fun b' o' => F (.var 700) b' o') (fun _ _ => hFB _ _ _)
          (fun z hz => by rcases hFFV _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ v hv s => by rw [hFSub _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
          (tbv 710) (tbv 600) (weakHead (weakHead (weakHead assumeHead)))
      have hD600 : Prov Δ1 (Data7 (.var 600)) := impE (impE hIH (weakHead (weakHead assumeHead))) (andER assumeHead)
      exact data7_congr (to900 (termBelow_push7 dX (tbv 600))) (to900v 711) (eqSymm (andEL assumeHead)) (data7_cons_X (tbv 600) hD600))
    hn hb ho
  exact impE (impE hAll hD) hR

theorem push7_pushRun_left {Γ : List Form} {d x base full ys tail stream : Term}
    (hd : TermBelow 800 d) (hx : TermBelow 800 x) (hb : TermBelow 800 base) (hf : TermBelow 800 full)
    (hys : TermBelow 800 ys) (ht : TermBelow 800 tail) (hs : TermBelow 800 stream)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (hF : Prov Γ (PushRun d x base full)) (hT : Prov Γ (Push7 base ys tail))
    (hS : Prov Γ (PushRun d x tail stream)) :
    Prov Γ (Push7 full ys stream) := by
  let G (x' d' b' f' y' t' s' : Term) : Form :=
    .imp (.lt .zero d') (.imp (.lt d' radix)
      (.imp (PushRun d' x' b' f') (.imp (Push7 b' y' t') (.imp (PushRun d' x' t' s') (Push7 f' y' s')))))
  have hGB : ∀ x' d' b' f' y' t' s', AllBoundIn 800 906 (G x' d' b' f' y' t' s') := fun _ _ _ _ _ _ _ =>
    allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (allBoundIn_lt _ _ _ _)
      (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (push7_boundIn _ _ _)
        (allBoundIn_imp (pushRun_boundIn _ _ _ _) (push7_boundIn _ _ _)))))
  have hGFV : ∀ x' d' b' f' y' t' s' z, z ∈ (G x' d' b' f' y' t' s').freeVars →
      z ∈ x'.vars ∨ z ∈ d'.vars ∨ z ∈ b'.vars ∨ z ∈ f'.vars ∨ z ∈ y'.vars ∨ z ∈ t'.vars ∨ z ∈ s'.vars :=
    fun _ _ _ _ _ _ _ z hz => by
      simp only [G, Form.freeVars, List.mem_append] at hz
      rcases hz with (h | h) | (h | h) | h | h | h | h
      · simp [Term.vars] at h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inl h)
      · rw [radix, term_vars_num] at h; simp at h
      · rcases pushRun_freeVars _ _ _ _ z h with h' | h' | h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inl h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
      · rcases push7_freeVars _ _ _ z h with h' | h' | h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))
      · rcases pushRun_freeVars _ _ _ _ z h with h' | h' | h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inl h'
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h')))))
      · rcases push7_freeVars _ _ _ z h with h' | h' | h'
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h')))))
  have hGSub : ∀ x' d' b' f' y' t' s' v, (v < 800 ∨ 906 ≤ v) → ∀ u,
      (G x' d' b' f' y' t' s').subst v u =
      G (x'.subst v u) (d'.subst v u) (b'.subst v u) (f'.subst v u) (y'.subst v u) (t'.subst v u) (s'.subst v u) :=
    fun _ _ _ _ _ _ _ v hv u => by
      simp only [G, Form.subst, radix, term_subst_num, Term.subst,
        pushRun_subst _ _ _ _ v (by omega), push7_subst_form _ _ _ v (by omega)]
  let P (x' : Term) : Form :=
    .all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706
      (G x' (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706)))))))
  have hPB : ∀ x', AllBoundIn 701 906 (P x') := fun _ =>
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (hGB _ _ _ _ _ _ _)))))))
  have hPFV : ∀ x' z, z ∈ (P x').freeVars → z ∈ x'.vars := fun _ z hz => by
    simp only [P, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨⟨⟨⟨⟨h, h6⟩, h5⟩, h4⟩, h3⟩, h2⟩, h1⟩
    rcases hGFV _ _ _ _ _ _ _ z h with h' | h' | h' | h' | h' | h' | h'
    · exact h'
    all_goals simp [Term.vars] at h'; omega
  have hPSub : ∀ x' v, (v < 701 ∨ 906 ≤ v) → ∀ u, (P x').subst v u = P (x'.subst v u) := fun _ v hv u => by
    simp only [P, Form.subst, show (701 : Nat) ≠ v by omega, show (702 : Nat) ≠ v by omega,
      show (703 : Nat) ≠ v by omega, show (704 : Nat) ≠ v by omega,
      show (705 : Nat) ≠ v by omega, show (706 : Nat) ≠ v by omega, ↓reduceIte,
      hGSub _ _ _ _ _ _ _ v (by omega), Term.subst]
  have hBase7 : Prov [] (G (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706)) := by
    have hInd : Prov [] (.all 700 (P (.var 700))) := indOn 700 (P (.var 700)) (freshInCtx_nil _)
      (by
        rw [hPSub _ 700 (Or.inl (by decide))]
        simp only [Term.subst, ↓reduceIte]
        refine allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) (allI 703 (freshInCtx_nil _)
          (allI 704 (freshInCtx_nil _) (allI 705 (freshInCtx_nil _) (allI 706 (freshInCtx_nil _)
            (impI (impI (impI (impI (impI ?_))))))))))
        let Δ := [PushRun (.var 701) .zero (.var 705) (.var 706), Push7 (.var 702) (.var 704) (.var 705),
          PushRun (.var 701) .zero (.var 702) (.var 703), .lt (.var 701) radix, .lt .zero (.var 701)]
        have hEq1 : Prov Δ (.eq (.var 703) (.var 702)) :=
          pushRun_elim_zero (tbv 701) (tbv 702) (tbv 703) (weakHead (weakHead assumeHead))
        have hEq2 : Prov Δ (.eq (.var 706) (.var 705)) :=
          pushRun_elim_zero (tbv 701) (tbv 705) (tbv 706) assumeHead
        exact push7_form_congr (to900v 702) (to900v 704) (to900v 705) (to900v 703) (to900v 704) (to900v 706)
          (eqSymm hEq1) (eqRefl _) (eqSymm hEq2) (weakHead assumeHead))
      (by
        rw [hPSub _ 700 (Or.inl (by decide))]
        simp only [Term.subst, ↓reduceIte]
        have hFrIH : ∀ u, 701 ≤ u → FreshInCtx u [P (.var 700)] := fun u hu =>
          freshInCtx_cons (fun hm => by have := hPFV _ u hm; simp [Term.vars] at this; omega) (freshInCtx_nil _)
        refine allI 701 (hFrIH 701 (by omega)) (allI 702 (hFrIH 702 (by omega))
          (allI 703 (hFrIH 703 (by omega)) (allI 704 (hFrIH 704 (by omega))
            (allI 705 (hFrIH 705 (by omega)) (allI 706 (hFrIH 706 (by omega))
              (impI (impI (impI (impI (impI ?_))))))))))
        let Δ0 := [PushRun (.var 701) (.succ (.var 700)) (.var 705) (.var 706),
          Push7 (.var 702) (.var 704) (.var 705),
          PushRun (.var 701) (.succ (.var 700)) (.var 702) (.var 703),
          .lt (.var 701) radix, .lt .zero (.var 701), P (.var 700)]
        have hFr0 : ∀ u, 600 ≤ u → u ≤ 601 → FreshInCtx u Δ0 := fun u h1 h2 =>
          freshInCtx_cons (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by rw [radix, term_vars_num]; simp))
                  (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega))
                    (freshInCtx_cons (fun hm => by have := hPFV _ u hm; simp [Term.vars] at this; omega) (freshInCtx_nil _))))))
        have hE1 : Prov Δ0 (.ex 600 (.and (.eq (.var 703) (push7T (.var 701) (.var 600))) (PushRun (.var 701) (.var 700) (.var 702) (.var 600)))) :=
          pushRun_elim_succ 600 (by decide) (tbv 701) (tbv 700) (tbv 702) (tbv 703)
            ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead (weakHead assumeHead))
        refine exE 600 (hFr0 600 (by omega) (by omega)) (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) hE1 ?_
        let Δ1 := Form.and (.eq (.var 703) (push7T (.var 701) (.var 600))) (PushRun (.var 701) (.var 700) (.var 702) (.var 600)) :: Δ0
        have hE2 : Prov Δ1 (.ex 601 (.and (.eq (.var 706) (push7T (.var 701) (.var 601))) (PushRun (.var 701) (.var 700) (.var 705) (.var 601)))) :=
          pushRun_elim_succ 601 (by decide) (tbv 701) (tbv 700) (tbv 705) (tbv 706)
            ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
        refine exE 601 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
            (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr0 601 (by omega) (by omega)))
          (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) hE2 ?_
        let Δ2 := Form.and (.eq (.var 706) (push7T (.var 701) (.var 601))) (PushRun (.var 701) (.var 700) (.var 705) (.var 601)) :: Δ1
        have hIH0 : Prov Δ2 (P (.var 700)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        have hI1 : Prov Δ2 _ := allE_self 701 _ hIH0
        have hI2 : Prov Δ2 _ := allE_self 702 _ hI1
        have hI3 : Prov Δ2 _ := allE 703 (.var 600) _ (safe_of_boundIn_below (lo := 704) (hi := 906)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
            (allBoundIn_mono (by omega) (by omega) (hGB _ _ _ _ _ _ _))))) (termBelow_var (by decide))) hI2
        simp only [Form.subst, show (704 : Nat) ≠ 703 by decide, show (705 : Nat) ≠ 703 by decide, show (706 : Nat) ≠ 703 by decide, ↓reduceIte,
          hGSub _ _ _ _ _ _ _ 703 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ 703 by decide,
          show (701 : Nat) ≠ 703 by decide, show (702 : Nat) ≠ 703 by decide] at hI3
        have hI4 : Prov Δ2 _ := allE_self 704 _ hI3
        have hI5 : Prov Δ2 _ := allE_self 705 _ hI4
        have hI6 : Prov Δ2 (G (.var 700) (.var 701) (.var 702) (.var 600) (.var 704) (.var 705) (.var 601)) := by
          have h := allE 706 (.var 601) _ (safe_of_boundIn_below (lo := 800) (hi := 906) (hGB _ _ _ _ _ _ _) (tbv 601)) hI5
          simpa only [hGSub _ _ _ _ _ _ _ 706 (Or.inl (by decide)), Term.subst,
            show (700 : Nat) ≠ 706 by decide, show (701 : Nat) ≠ 706 by decide, show (702 : Nat) ≠ 706 by decide,
            show (600 : Nat) ≠ 706 by decide, show (704 : Nat) ≠ 706 by decide, show (705 : Nat) ≠ 706 by decide, ↓reduceIte] using h
        have hPos2 : Prov Δ2 (.lt .zero (.var 701)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        have hLt2 : Prov Δ2 (.lt (.var 701) radix) := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
        have hPushSub : Prov Δ2 (Push7 (.var 600) (.var 704) (.var 601)) :=
          impE (impE (impE (impE (impE hI6 hPos2) hLt2) (andER (weakHead assumeHead))) (weakHead (weakHead (weakHead assumeHead)))) (andER assumeHead)
        exact push7_form_congr (to900 (termBelow_push7T (tbv 701) (tbv 600))) (to900v 704) (to900 (termBelow_push7T (tbv 701) (tbv 601)))
          (to900v 703) (to900v 704) (to900v 706) (eqSymm (andEL (weakHead assumeHead))) (eqRefl _) (eqSymm (andEL assumeHead))
          (push7_cons (tbv 701) (tbv 600) (tbv 704) (tbv 601) hPos2 hLt2 hPushSub))
    exact allE_self 706 _ (allE_self 705 _ (allE_self 704 _ (allE_self 703 _ (allE_self 702 _ (allE_self 701 _ (allE_self 700 _ hInd))))))
  have hInst : Prov Γ (G x d base full ys tail stream) :=
    close_inst7 G hGB hGSub hx hd hb hf hys ht hs hBase7
  exact impE (impE (impE (impE (impE hInst hpos) hlt) hF) hT) hS

/-- Instantiate a bounded universal IH with 4 extra parameters (`710..713`). -/
theorem inst_ball_fn4 {Γ : List Form} (F : Term → Term → Term → Term → Term → Form)
    (hB : ∀ n a b c d, AllBoundIn 800 906 (F n a b c d))
    (hFV : ∀ n a b c d z, z ∈ (F n a b c d).freeVars →
      z ∈ n.vars ∨ z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars)
    (hSub : ∀ n a b c d v, ((709 ≤ v ∧ v < 800) ∨ 906 ≤ v) → ∀ s,
      (F n a b c d).subst v s = F (n.subst v s) (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s))
    {k a b c d : Term} (hk : TermBelow 800 k) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hc : TermBelow 800 c) (hd : TermBelow 800 d)
    (hIH : Prov Γ (.bAll 709 (.var 700) (.all 710 (.all 711 (.all 712 (.all 713 (F (.var 709) (.var 710) (.var 711) (.var 712) (.var 713))))))))
    (hlt : Prov Γ (.lt k (.var 700))) : Prov Γ (F k a b c d) := by
  let H := Form.bAll 709 (.var 700) (.all 710 (.all 711 (.all 712 (.all 713 (F (.var 709) (.var 710) (.var 711) (.var 712) (.var 713))))))
  have hFr : ∀ u, 910 ≤ u → FreshInCtx u [H] := fun u hu =>
    freshInCtx_cons (by
      intro hm; simp only [H, Form.bAll, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
      rcases hm.1 with hlt' | hf
      · simp [Term.vars] at hlt'; rcases hlt' with rfl | rfl <;> omega
      · rcases hFV _ _ _ _ _ u hf.1.1.1.1 with h | h | h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)
  have hBounce : Prov [] (.imp H (.bAll 910 (.var 700) (.all 911 (.all 912 (.all 913 (.all 914 (F (.var 910) (.var 911) (.var 912) (.var 913) (.var 914)))))))) := by
    refine impI (bAllI 910 (.var 700) (hFr 910 (by omega))
      (allI 911 (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr 911 (by omega)))
        (allI 912 (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr 912 (by omega)))
          (allI 913 (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr 913 (by omega)))
            (allI 914 (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr 914 (by omega))) ?_)))))
    have e1 := bAllE 709 (.var 700) (.var 910) _ (by simp [Term.vars])
      (safe_of_boundIn_outside (lo := 0) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _))))))
        (termOutside_var_ge (by omega)))
      (weakHead (assumeHead : Prov [H] H)) assumeHead
    simp only [Form.subst, show (710 : Nat) ≠ 709 by decide, show (711 : Nat) ≠ 709 by decide,
      show (712 : Nat) ≠ 709 by decide, show (713 : Nat) ≠ 709 by decide, ↓reduceIte,
      hSub _ _ _ _ _ 709 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e1
    have e2 := allE_ge906 (lo := 0) 710 911 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _))))) (by omega) e1
    simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide,
      show (713 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 710 by decide, ↓reduceIte,
      hSub _ _ _ _ _ 710 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e2
    have e3 := allE_ge906 (lo := 0) 711 912 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _)))) (by omega) e2
    simp only [Form.subst, show (712 : Nat) ≠ 711 by decide, show (713 : Nat) ≠ 711 by decide,
      show (910 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 711 by decide, ↓reduceIte,
      hSub _ _ _ _ _ 711 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e3
    have e4 := allE_ge906 (lo := 0) 712 913 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _))) (by omega) e3
    simp only [Form.subst, show (713 : Nat) ≠ 712 by decide, show (910 : Nat) ≠ 712 by decide,
      show (911 : Nat) ≠ 712 by decide, show (912 : Nat) ≠ 712 by decide, ↓reduceIte,
      hSub _ _ _ _ _ 712 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e4
    have e5 := allE_ge906 (lo := 800) 713 914 _ (hB _ _ _ _ _) (by omega) e4
    simpa only [hSub _ _ _ _ _ 713 (Or.inl ⟨by decide, by decide⟩), Term.subst,
      show (910 : Nat) ≠ 713 by decide, show (911 : Nat) ≠ 713 by decide,
      show (912 : Nat) ≠ 713 by decide, show (913 : Nat) ≠ 713 by decide, ↓reduceIte] using e5
  have hHigh := impE (ofDerives (Γ := Γ) hBounce) hIH
  have i1 := bAllE 910 (.var 700) k (.all 911 (.all 912 (.all 913 (.all 914 (F (.var 910) (.var 911) (.var 912) (.var 913) (.var 914))))))
    (by simp [Term.vars])
    (safe_of_boundIn_below (lo := 800) (hi := 920)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _)))))) hk) hHigh hlt
  simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide,
    show (913 : Nat) ≠ 910 by decide, show (914 : Nat) ≠ 910 by decide, ↓reduceIte,
    hSub _ _ _ _ _ 910 (Or.inr (by decide)), Term.subst] at i1
  have i2 := allE_below (lo := 800) (hi := 920) 911 a _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _))))) ha i1
  simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide,
    show (914 : Nat) ≠ 911 by decide, ↓reduceIte, hSub _ _ _ _ _ 911 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free k 911 a (termBelow_not_mem hk (by omega))] at i2
  have i3 := allE_below (lo := 800) (hi := 920) 912 b _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _)))) hb i2
  simp only [Form.subst, show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide, ↓reduceIte,
    hSub _ _ _ _ _ 912 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free k 912 b (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free a 912 b (termBelow_not_mem ha (by omega))] at i3
  have i4 := allE_below (lo := 800) (hi := 920) 913 c _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _))) hc i3
  simp only [Form.subst, show (914 : Nat) ≠ 913 by decide, ↓reduceIte,
    hSub _ _ _ _ _ 913 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free k 913 c (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free a 913 c (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 913 c (termBelow_not_mem hb (by omega))] at i4
  have i5 := allE_below (lo := 800) (hi := 906) 914 d _ (hB _ _ _ _ _) hd i4
  rw [hSub _ _ _ _ _ 914 (Or.inr (by decide))] at i5
  simpa only [Term.subst, ↓reduceIte,
    term_subst_of_not_free k 914 d (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free a 914 d (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 914 d (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free c 914 d (termBelow_not_mem hc (by omega))] using i5

/-- Strong induction combinator (4 extra args): proves `F n a b c d` for any `TermBelow 800`. -/
theorem strong_ind_fn4 {Γ : List Form} (F : Term → Term → Term → Term → Term → Form)
    (hB : ∀ n a b c d, AllBoundIn 800 906 (F n a b c d))
    (hFV : ∀ n a b c d z, z ∈ (F n a b c d).freeVars →
      z ∈ n.vars ∨ z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars)
    (hSub : ∀ n a b c d v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F n a b c d).subst v s = F (n.subst v s) (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s))
    (hStep : Prov [.bAll 709 (.var 700) (.all 710 (.all 711 (.all 712 (.all 713 (F (.var 709) (.var 710) (.var 711) (.var 712) (.var 713))))))]
                  (F (.var 700) (.var 710) (.var 711) (.var 712) (.var 713)))
    {n a b c d : Term} (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hc : TermBelow 800 c) (hd : TermBelow 800 d) : Prov Γ (F n a b c d) := by
  let P := Form.all 710 (.all 711 (.all 712 (.all 713 (F (.var 700) (.var 710) (.var 711) (.var 712) (.var 713)))))
  have hClosed : Prov [] (.all 700 P) := by
    refine strongIndOn 700 709 P (by decide) (freshInCtx_nil _) (freshInCtx_nil _)
      (safe_of_boundIn_below (lo := 710) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
            (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _))))))
        (termBelow_var (by omega))) ?_
    simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
      show (712 : Nat) ≠ 700 by decide, show (713 : Nat) ≠ 700 by decide, ↓reduceIte,
      hSub _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst]
    have hFr : ∀ u, 710 ≤ u → FreshInCtx u [.bAll 709 (.var 700) (.all 710 (.all 711 (.all 712 (.all 713 (F (.var 709) (.var 710) (.var 711) (.var 712) (.var 713))))))] := fun u hu =>
      freshInCtx_cons (by
        intro hm; simp only [Form.bAll, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
        rcases hm.1 with hlt' | hf
        · simp [Term.vars] at hlt'; rcases hlt' with rfl | rfl <;> omega
        · rcases hFV _ _ _ _ _ u hf.1.1.1.1 with h | h | h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)
    exact allI 710 (hFr 710 (by omega)) (allI 711 (hFr 711 (by omega)) (allI 712 (hFr 712 (by omega)) (allI 713 (hFr 713 (by omega)) hStep)))
  exact inst_closed_fn5 F hB hSub hn ha hb hc hd hClosed

/-- Instantiate a bounded universal IH with 5 extra parameters (`710..714`). -/
theorem inst_ball_fn5 {Γ : List Form} (F : Term → Term → Term → Term → Term → Term → Form)
    (hB : ∀ n a b c d e, AllBoundIn 800 906 (F n a b c d e))
    (hFV : ∀ n a b c d e z, z ∈ (F n a b c d e).freeVars →
      z ∈ n.vars ∨ z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars ∨ z ∈ e.vars)
    (hSub : ∀ n a b c d e v, ((709 ≤ v ∧ v < 800) ∨ 906 ≤ v) → ∀ s,
      (F n a b c d e).subst v s = F (n.subst v s) (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s))
    {k a b c d e : Term} (hk : TermBelow 800 k) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hc : TermBelow 800 c) (hd : TermBelow 800 d) (he : TermBelow 800 e)
    (hIH : Prov Γ (.bAll 709 (.var 700) (.all 710 (.all 711 (.all 712 (.all 713 (.all 714 (F (.var 709) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714)))))))))
    (hlt : Prov Γ (.lt k (.var 700))) : Prov Γ (F k a b c d e) := by
  let H := Form.bAll 709 (.var 700) (.all 710 (.all 711 (.all 712 (.all 713 (.all 714 (F (.var 709) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714)))))))
  have hFr : ∀ u, 910 ≤ u → FreshInCtx u [H] := fun u hu =>
    freshInCtx_cons (by
      intro hm; simp only [H, Form.bAll, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
      rcases hm.1 with hlt' | hf
      · simp [Term.vars] at hlt'; rcases hlt' with rfl | rfl <;> omega
      · rcases hFV _ _ _ _ _ _ u hf.1.1.1.1.1 with h | h | h | h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)
  have hBounce : Prov [] (.imp H (.bAll 910 (.var 700) (.all 911 (.all 912 (.all 913 (.all 914 (.all 915 (F (.var 910) (.var 911) (.var 912) (.var 913) (.var 914) (.var 915))))))))) := by
    refine impI (bAllI 910 (.var 700) (hFr 910 (by omega))
      (allI 911 (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr 911 (by omega)))
        (allI 912 (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr 912 (by omega)))
          (allI 913 (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr 913 (by omega)))
            (allI 914 (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr 914 (by omega)))
              (allI 915 (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr 915 (by omega))) ?_))))))
    have e1 := bAllE 709 (.var 700) (.var 910) _ (by simp [Term.vars])
      (safe_of_boundIn_outside (lo := 0) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
            (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _)))))))
        (termOutside_var_ge (by omega)))
      (weakHead (assumeHead : Prov [H] H)) assumeHead
    simp only [Form.subst, show (710 : Nat) ≠ 709 by decide, show (711 : Nat) ≠ 709 by decide,
      show (712 : Nat) ≠ 709 by decide, show (713 : Nat) ≠ 709 by decide, show (714 : Nat) ≠ 709 by decide, ↓reduceIte,
      hSub _ _ _ _ _ _ 709 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e1
    have e2 := allE_ge906 (lo := 0) 710 911 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _)))))) (by omega) e1
    simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide,
      show (713 : Nat) ≠ 710 by decide, show (714 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 710 by decide, ↓reduceIte,
      hSub _ _ _ _ _ _ 710 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e2
    have e3 := allE_ge906 (lo := 0) 711 912 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _))))) (by omega) e2
    simp only [Form.subst, show (712 : Nat) ≠ 711 by decide, show (713 : Nat) ≠ 711 by decide,
      show (714 : Nat) ≠ 711 by decide, show (910 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 711 by decide, ↓reduceIte,
      hSub _ _ _ _ _ _ 711 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e3
    have e4 := allE_ge906 (lo := 0) 712 913 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _)))) (by omega) e3
    simp only [Form.subst, show (713 : Nat) ≠ 712 by decide, show (714 : Nat) ≠ 712 by decide,
      show (910 : Nat) ≠ 712 by decide, show (911 : Nat) ≠ 712 by decide, show (912 : Nat) ≠ 712 by decide, ↓reduceIte,
      hSub _ _ _ _ _ _ 712 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e4
    have e5 := allE_ge906 (lo := 0) 713 914 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _))) (by omega) e4
    simp only [Form.subst, show (714 : Nat) ≠ 713 by decide, show (910 : Nat) ≠ 713 by decide,
      show (911 : Nat) ≠ 713 by decide, show (912 : Nat) ≠ 713 by decide, show (913 : Nat) ≠ 713 by decide, ↓reduceIte,
      hSub _ _ _ _ _ _ 713 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e5
    have e6 := allE_ge906 (lo := 800) 714 915 _ (hB _ _ _ _ _ _) (by omega) e5
    simpa only [hSub _ _ _ _ _ _ 714 (Or.inl ⟨by decide, by decide⟩), Term.subst,
      show (910 : Nat) ≠ 714 by decide, show (911 : Nat) ≠ 714 by decide, show (912 : Nat) ≠ 714 by decide,
      show (913 : Nat) ≠ 714 by decide, show (914 : Nat) ≠ 714 by decide, ↓reduceIte] using e6
  have hHigh := impE (ofDerives (Γ := Γ) hBounce) hIH
  have i1 := bAllE 910 (.var 700) k (.all 911 (.all 912 (.all 913 (.all 914 (.all 915 (F (.var 910) (.var 911) (.var 912) (.var 913) (.var 914) (.var 915)))))))
    (by simp [Term.vars])
    (safe_of_boundIn_below (lo := 800) (hi := 920)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _))))))) hk) hHigh hlt
  simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide,
    show (913 : Nat) ≠ 910 by decide, show (914 : Nat) ≠ 910 by decide, show (915 : Nat) ≠ 910 by decide, ↓reduceIte,
    hSub _ _ _ _ _ _ 910 (Or.inr (by decide)), Term.subst] at i1
  have i2 := allE_below (lo := 800) (hi := 920) 911 a _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _)))))) ha i1
  simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide,
    show (914 : Nat) ≠ 911 by decide, show (915 : Nat) ≠ 911 by decide, ↓reduceIte,
    hSub _ _ _ _ _ _ 911 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free k 911 a (termBelow_not_mem hk (by omega))] at i2
  have i3 := allE_below (lo := 800) (hi := 920) 912 b _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _))))) hb i2
  simp only [Form.subst, show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide,
    show (915 : Nat) ≠ 912 by decide, ↓reduceIte, hSub _ _ _ _ _ _ 912 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free k 912 b (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free a 912 b (termBelow_not_mem ha (by omega))] at i3
  have i4 := allE_below (lo := 800) (hi := 920) 913 c _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _)))) hc i3
  simp only [Form.subst, show (914 : Nat) ≠ 913 by decide, show (915 : Nat) ≠ 913 by decide, ↓reduceIte,
    hSub _ _ _ _ _ _ 913 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free k 913 c (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free a 913 c (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 913 c (termBelow_not_mem hb (by omega))] at i4
  have i5 := allE_below (lo := 800) (hi := 920) 914 d _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _))) hd i4
  simp only [Form.subst, show (915 : Nat) ≠ 914 by decide, ↓reduceIte,
    hSub _ _ _ _ _ _ 914 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free k 914 d (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free a 914 d (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 914 d (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free c 914 d (termBelow_not_mem hc (by omega))] at i5
  have i6 := allE_below (lo := 800) (hi := 906) 915 e _ (hB _ _ _ _ _ _) he i5
  rw [hSub _ _ _ _ _ _ 915 (Or.inr (by decide))] at i6
  simpa only [Term.subst, ↓reduceIte,
    term_subst_of_not_free k 915 e (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free a 915 e (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 915 e (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free c 915 e (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free d 915 e (termBelow_not_mem hd (by omega))] using i6

/-- Strong induction combinator (5 extra args): proves `F n a b c d e` for any `TermBelow 800`. -/
theorem strong_ind_fn5 {Γ : List Form} (F : Term → Term → Term → Term → Term → Term → Form)
    (hB : ∀ n a b c d e, AllBoundIn 800 906 (F n a b c d e))
    (hFV : ∀ n a b c d e z, z ∈ (F n a b c d e).freeVars →
      z ∈ n.vars ∨ z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars ∨ z ∈ e.vars)
    (hSub : ∀ n a b c d e v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F n a b c d e).subst v s = F (n.subst v s) (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s))
    (hStep : Prov [.bAll 709 (.var 700) (.all 710 (.all 711 (.all 712 (.all 713 (.all 714 (F (.var 709) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714)))))))]
                  (F (.var 700) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714)))
    {n a b c d e : Term} (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hc : TermBelow 800 c) (hd : TermBelow 800 d) (he : TermBelow 800 e) : Prov Γ (F n a b c d e) := by
  let P := Form.all 710 (.all 711 (.all 712 (.all 713 (.all 714 (F (.var 700) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714))))))
  have hClosed : Prov [] (.all 700 P) := by
    refine strongIndOn 700 709 P (by decide) (freshInCtx_nil _) (freshInCtx_nil _)
      (safe_of_boundIn_below (lo := 710) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _)))))))
        (termBelow_var (by omega))) ?_
    simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
      show (712 : Nat) ≠ 700 by decide, show (713 : Nat) ≠ 700 by decide, show (714 : Nat) ≠ 700 by decide, ↓reduceIte,
      hSub _ _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst]
    have hFr : ∀ u, 710 ≤ u → FreshInCtx u [.bAll 709 (.var 700) (.all 710 (.all 711 (.all 712 (.all 713 (.all 714 (F (.var 709) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714)))))))] := fun u hu =>
      freshInCtx_cons (by
        intro hm; simp only [Form.bAll, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
        rcases hm.1 with hlt' | hf
        · simp [Term.vars] at hlt'; rcases hlt' with rfl | rfl <;> omega
        · rcases hFV _ _ _ _ _ _ u hf.1.1.1.1.1 with h | h | h | h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)
    exact allI 710 (hFr 710 (by omega)) (allI 711 (hFr 711 (by omega)) (allI 712 (hFr 712 (by omega))
      (allI 713 (hFr 713 (by omega)) (allI 714 (hFr 714 (by omega)) hStep))))
  have hBase6 : Prov [] (F (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705)) := by
    have h0 := allE_self 700 P hClosed
    have h1 := allE 710 (.var 701) _ (safe_of_boundIn_below (lo := 711) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _)))))) (termBelow_var (by decide))) h0
    simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide,
      show (713 : Nat) ≠ 710 by decide, show (714 : Nat) ≠ 710 by decide, ↓reduceIte,
      hSub _ _ _ _ _ _ 710 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ 710 by decide] at h1
    have h2 := allE 711 (.var 702) _ (safe_of_boundIn_below (lo := 712) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _))))) (termBelow_var (by decide))) h1
    simp only [Form.subst, show (712 : Nat) ≠ 711 by decide, show (713 : Nat) ≠ 711 by decide,
      show (714 : Nat) ≠ 711 by decide, ↓reduceIte, hSub _ _ _ _ _ _ 711 (Or.inl (by decide)), Term.subst,
      show (700 : Nat) ≠ 711 by decide, show (701 : Nat) ≠ 711 by decide] at h2
    have h3 := allE 712 (.var 703) _ (safe_of_boundIn_below (lo := 713) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _)))) (termBelow_var (by decide))) h2
    simp only [Form.subst, show (713 : Nat) ≠ 712 by decide, show (714 : Nat) ≠ 712 by decide, ↓reduceIte,
      hSub _ _ _ _ _ _ 712 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ 712 by decide,
      show (701 : Nat) ≠ 712 by decide, show (702 : Nat) ≠ 712 by decide] at h3
    have h4 := allE 713 (.var 704) _ (safe_of_boundIn_below (lo := 714) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _))) (termBelow_var (by decide))) h3
    simp only [Form.subst, show (714 : Nat) ≠ 713 by decide, ↓reduceIte,
      hSub _ _ _ _ _ _ 713 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ 713 by decide,
      show (701 : Nat) ≠ 713 by decide, show (702 : Nat) ≠ 713 by decide, show (703 : Nat) ≠ 713 by decide] at h4
    have h5 := allE 714 (.var 705) _ (safe_of_boundIn_below (lo := 800) (hi := 906) (hB _ _ _ _ _ _) (tbv 705)) h4
    simpa only [hSub _ _ _ _ _ _ 714 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ 714 by decide,
      show (701 : Nat) ≠ 714 by decide, show (702 : Nat) ≠ 714 by decide, show (703 : Nat) ≠ 714 by decide,
      show (704 : Nat) ≠ 714 by decide, ↓reduceIte] using h5
  exact close_inst6 F hB hSub hn ha hb hc hd he hBase6


/-! ## 1. `ExtendRev7 (xs w out)` -/

/-- `ExtendRev7 xs w out`: reverse symbol-by-symbol interpreter of `Data7` tape `xs`
    starting from nonempty word `w`:
    - `0 ↦ w`
    - `dX :: t` on `d :: ds ↦ ExtendRev7 t ((d+1) :: ds)`
    - `dP :: t` on `w ↦ ExtendRev7 t (0 :: w)`. -/
def extendRev7Body : HornBody :=
  .or (.ex hv0 (.pure (.eq (.var hornV) (tup3 .zero (.var hv0) (.var hv0)))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (.pure (.eq (.var hornV) (tup3 (push7 dX (.var hv0)) (consT (.var hv1) (.var hv2)) (.var hv3))))
              (.req (tup3 (.var hv0) (consT (.succ (.var hv1)) (.var hv2)) (.var hv3))))))))
       (.ex hv0 (.ex hv1 (.ex hv2
        (.and (.pure (.eq (.var hornV) (tup3 (push7 dP (.var hv0)) (.var hv1) (.var hv2))))
              (.req (tup3 (.var hv0) (consT .zero (.var hv1)) (.var hv2))))))))

theorem extendRev7Body_valid : extendRev7Body.Valid [] :=
  ⟨⟨by decide, by decide, by decide, valid_pure_qf rfl (by decide)⟩,
   ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    valid_pure_qf rfl (by decide), valid_req (by decide)⟩,
   ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, valid_pure_qf rfl (by decide), valid_req (by decide)⟩⟩

def ExtendRev7 (xs w out : Term) : Form := hornDerivable extendRev7Body (tup3 xs w out)

theorem extendRev7_boundIn (xs w out : Term) : AllBoundIn 800 906 (ExtendRev7 xs w out) :=
  hornDerivable_boundIn extendRev7Body_valid (tup3 xs w out)

theorem extendRev7_freeVars (xs w out : Term) (u : Nat) (h : u ∈ (ExtendRev7 xs w out).freeVars) :
    u ∈ xs.vars ∨ u ∈ w.vars ∨ u ∈ out.vars :=
  mem_tup3_vars (hornDerivable_freeVars extendRev7Body_valid (tup3 xs w out) u h)

theorem extendRev7_not_free {xs w out : Term} {u : Nat}
    (h1 : u ∉ xs.vars) (h2 : u ∉ w.vars) (h3 : u ∉ out.vars) :
    u ∉ (ExtendRev7 xs w out).freeVars := fun hm => by
  rcases extendRev7_freeVars xs w out u hm with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

theorem extendRev7_subst (xs w out : Term) (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (ExtendRev7 xs w out).subst v s = ExtendRev7 (xs.subst v s) (w.subst v s) (out.subst v s) := by
  unfold ExtendRev7
  rw [hornDerivable_subst extendRev7Body_valid _ hv s, tup3_subst]

theorem extendRev7_eval_subst (t : Term) :
    (extendRev7Body.eval (hornDerivable extendRev7Body)).subst hornV t =
    .or (.ex hv0 (.eq t (tup3 .zero (.var hv0) (.var hv0))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.eq t (tup3 (push7 dX (.var hv0)) (consT (.var hv1) (.var hv2)) (.var hv3)))
                (ExtendRev7 (.var hv0) (consT (.succ (.var hv1)) (.var hv2)) (.var hv3)))))))
         (.ex hv0 (.ex hv1 (.ex hv2
          (.and (.eq t (tup3 (push7 dP (.var hv0)) (.var hv1) (.var hv2)))
                (ExtendRev7 (.var hv0) (consT .zero (.var hv1)) (.var hv2))))))) := by
  change (Form.or (.ex hv0 (.eq (.var hornV) (tup3 .zero (.var hv0) (.var hv0))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.eq (.var hornV) (tup3 (push7 dX (.var hv0)) (consT (.var hv1) (.var hv2)) (.var hv3)))
                (hornDerivable extendRev7Body (tup3 (.var hv0) (consT (.succ (.var hv1)) (.var hv2)) (.var hv3))))))))
         (.ex hv0 (.ex hv1 (.ex hv2
          (.and (.eq (.var hornV) (tup3 (push7 dP (.var hv0)) (.var hv1) (.var hv2)))
                (hornDerivable extendRev7Body (tup3 (.var hv0) (consT .zero (.var hv1)) (.var hv2))))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst, tup3_subst, push7_subst, consT_subst, Term.subst,
    show hv0 ≠ hornV by decide, show hv1 ≠ hornV by decide, show hv2 ≠ hornV by decide, show hv3 ≠ hornV by decide, ↓reduceIte,
    hornDerivable_subst extendRev7Body_valid (tup3 (.var hv0) (consT (.succ (.var hv1)) (.var hv2)) (.var hv3)) (x := hornV) (Or.inl (by decide)),
    hornDerivable_subst extendRev7Body_valid (tup3 (.var hv0) (consT .zero (.var hv1)) (.var hv2)) (x := hornV) (Or.inl (by decide))]
  rfl

theorem extendRev7_congr {Γ : List Form} {x1 w1 o1 x2 w2 o2 : Term}
    (hx1 : TermOutside 900 906 x1) (hw1 : TermOutside 900 906 w1) (ho1 : TermOutside 900 906 o1)
    (hx2 : TermOutside 900 906 x2) (hw2 : TermOutside 900 906 w2) (ho2 : TermOutside 900 906 o2)
    (ex : Prov Γ (.eq x1 x2)) (ew : Prov Γ (.eq w1 w2)) (eo : Prov Γ (.eq o1 o2))
    (h : Prov Γ (ExtendRev7 x1 w1 o1)) : Prov Γ (ExtendRev7 x2 w2 o2) :=
  hornDerivable_congr_any extendRev7Body_valid (termOutside_tup3 hx1 hw1 ho1) (termOutside_tup3 hx2 hw2 ho2)
    (tup3_congr ex ew eo) h

theorem extendRev7_nil {Γ : List Form} {w : Term} (hw : TermBelow 800 w) :
    Prov Γ (ExtendRev7 .zero w w) := by
  apply horn_intro extendRev7Body_valid (termBelow_tup3 tb0 hw hw)
  rw [extendRev7_eval_subst]; apply orIL
  refine exI_below hv0 w _ (allBoundIn_eq _ _ _ _) hw ?_
  simp only [Form.subst, tup3_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free w hv0 w (termBelow_not_mem hw (by omega))]
  exact eqRefl _

theorem extendRev7_cons_X {Γ : List Form} {t d ds out : Term}
    (ht : TermBelow 800 t) (hd : TermBelow 800 d) (hds : TermBelow 800 ds) (ho : TermBelow 800 out)
    (h : Prov Γ (ExtendRev7 t (consT (.succ d) ds) out)) :
    Prov Γ (ExtendRev7 (push7 dX t) (consT d ds) out) := by
  apply horn_intro extendRev7Body_valid (termBelow_tup3 (termBelow_push7 dX ht) (termBelow_consT hd hds) ho)
  rw [extendRev7_eval_subst]; apply orIR; apply orIL
  refine exI_below hv0 t _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (extendRev7_boundIn _ _ _))))) ht ?_
  simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, show hv3 ≠ hv0 by decide, ↓reduceIte,
    tup3_subst, push7_subst, consT_subst, extendRev7_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free t hv0 t (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free d hv0 t (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free ds hv0 t (termBelow_not_mem hds (by omega)),
    term_subst_of_not_free out hv0 t (termBelow_not_mem ho (by omega))]
  refine exI_below hv1 d _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (extendRev7_boundIn _ _ _)))) hd ?_
  simp only [Form.subst, show hv2 ≠ hv1 by decide, show hv3 ≠ hv1 by decide, ↓reduceIte,
    tup3_subst, push7_subst, consT_subst, extendRev7_subst _ _ _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free t hv1 d (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free d hv1 d (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free ds hv1 d (termBelow_not_mem hds (by omega)),
    term_subst_of_not_free out hv1 d (termBelow_not_mem ho (by omega))]
  refine exI_below hv2 ds _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (extendRev7_boundIn _ _ _))) hds ?_
  simp only [Form.subst, show hv3 ≠ hv2 by decide, ↓reduceIte,
    tup3_subst, push7_subst, consT_subst, extendRev7_subst _ _ _ hv2 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free t hv2 ds (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free d hv2 ds (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free ds hv2 ds (termBelow_not_mem hds (by omega)),
    term_subst_of_not_free out hv2 ds (termBelow_not_mem ho (by omega))]
  refine exI_below hv3 out _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (extendRev7_boundIn _ _ _)) ho ?_
  simp only [Form.subst, ↓reduceIte, tup3_subst, push7_subst, consT_subst, extendRev7_subst _ _ _ hv3 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free t hv3 out (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free d hv3 out (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free ds hv3 out (termBelow_not_mem hds (by omega)),
    term_subst_of_not_free out hv3 out (termBelow_not_mem ho (by omega))]
  exact andI (eqRefl _) h

theorem extendRev7_cons_P {Γ : List Form} {t w out : Term}
    (ht : TermBelow 800 t) (hw : TermBelow 800 w) (ho : TermBelow 800 out)
    (h : Prov Γ (ExtendRev7 t (consT .zero w) out)) :
    Prov Γ (ExtendRev7 (push7 dP t) w out) := by
  apply horn_intro extendRev7Body_valid (termBelow_tup3 (termBelow_push7 dP ht) hw ho)
  rw [extendRev7_eval_subst]; apply orIR; apply orIR
  refine exI_below hv0 t _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (extendRev7_boundIn _ _ _)))) ht ?_
  simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
    tup3_subst, push7_subst, consT_subst, extendRev7_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free t hv0 t (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free w hv0 t (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free out hv0 t (termBelow_not_mem ho (by omega))]
  refine exI_below hv1 w _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (extendRev7_boundIn _ _ _))) hw ?_
  simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte,
    tup3_subst, push7_subst, consT_subst, extendRev7_subst _ _ _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free t hv1 w (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free w hv1 w (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free out hv1 w (termBelow_not_mem ho (by omega))]
  refine exI_below hv2 out _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (extendRev7_boundIn _ _ _)) ho ?_
  simp only [Form.subst, ↓reduceIte, tup3_subst, push7_subst, consT_subst, extendRev7_subst _ _ _ hv2 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free t hv2 out (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free w hv2 out (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free out hv2 out (termBelow_not_mem ho (by omega))]
  exact andI (eqRefl _) h

theorem extendRev7_elim_nil {Γ : List Form} {w out : Term}
    (hw : TermBelow 800 w) (ho : TermBelow 800 out)
    (h : Prov Γ (ExtendRev7 .zero w out)) : Prov Γ (.eq out w) := by
  have hClosed : Prov [] (.imp (ExtendRev7 .zero w out) (.eq out w)) := by
    refine impI ?_
    have he : Prov [ExtendRev7 .zero w out] _ := horn_elim extendRev7Body_valid (termBelow_tup3 tb0 hw ho) assumeHead
    rw [extendRev7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 803 → FreshInCtx u [ExtendRev7 .zero w out] := fun u _ _ =>
      freshInCtx_cons (extendRev7_not_free (by simp [Term.vars]) (termBelow_not_mem hw (by omega)) (termBelow_not_mem ho (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 803 → u ∉ (Form.eq out w).freeVars := fun u _ _ =>
      not_mem_freeVars_eq_pair (termBelow_not_mem ho (by omega)) (termBelow_not_mem hw (by omega))
    have hNFx : ∀ u, 800 ≤ u → u ≤ 803 →
        u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.eq (tup3 .zero w out) (tup3 (push7 dX (.var hv0)) (consT (.var hv1) (.var hv2)) (.var hv3)))
                (ExtendRev7 (.var hv0) (consT (.succ (.var hv1)) (.var hv2)) (.var hv3))))))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · by_cases h2 : u = hv2
          · subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
          · have h3 : u = hv3 := by omega
            subst h3; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))
    have hNFp : ∀ u, 800 ≤ u → u ≤ 802 →
        u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2
          (.and (.eq (tup3 .zero w out) (tup3 (push7 dP (.var hv0)) (.var hv1) (.var hv2)))
                (ExtendRev7 (.var hv0) (consT .zero (.var hv1)) (.var hv2)))))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · have h2 : u = hv2 := by omega
          subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
    refine orE he ?_ (orE assumeHead ?_ ?_)
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega))) (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact eqTrans (andER (andER (tup3_inj assumeHead))) (eqSymm (andEL (andER (tup3_inj assumeHead))))
    · refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (hNFx hv0 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNFx hv0 (by omega) (by omega)) (hNFp hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (hNFx hv1 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNFx hv1 (by omega) (by omega)) (hNFp hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (freshInCtx_cons (hNFx hv2 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNFx hv2 (by omega) (by omega)) (hNFp hv2 (by omega) (by omega))) (hFr hv2 (by omega) (by omega))))
        (freshInCtx_cons (hNFx hv3 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNFx hv3 (by omega) (by omega))
          (by intro hm; simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
              rcases hm with ⟨⟨⟨hb, _⟩, _⟩, _⟩
              rcases hb with (h' | h') | h'
              · exact not_mem_tup3_vars (by simp [Term.vars]) (termBelow_not_mem hw (by omega)) (termBelow_not_mem ho (by omega)) h'
              · exact not_mem_tup3_vars (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars]) h'
              · exact extendRev7_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) h'))
          (hFr hv3 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) (hG hv3 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7T_ne_zero (zero_lt_num (by decide))) (eqSymm (andEL (tup3_inj (andEL assumeHead)))))
    · refine exE3 hv0 hv1 hv2
        (freshInCtx_cons (hNFp hv0 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNFx hv0 (by omega) (by omega)) (hNFp hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (hNFp hv1 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNFx hv1 (by omega) (by omega)) (hNFp hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (freshInCtx_cons (hNFp hv2 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNFx hv2 (by omega) (by omega)) (hNFp hv2 (by omega) (by omega))) (hFr hv2 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7T_ne_zero (zero_lt_num (by decide))) (eqSymm (andEL (tup3_inj (andEL assumeHead)))))
  exact impE (ofDerives hClosed) h

theorem extendRev7_elim_cons_X {Γ : List Form} {t d ds out : Term}
    (ht : TermBelow 800 t) (hd : TermBelow 800 d) (hds : TermBelow 800 ds) (ho : TermBelow 800 out)
    (h : Prov Γ (ExtendRev7 (push7 dX t) (consT d ds) out)) :
    Prov Γ (ExtendRev7 t (consT (.succ d) ds) out) := by
  have hClosed : Prov [] (.imp (ExtendRev7 (push7 dX t) (consT d ds) out) (ExtendRev7 t (consT (.succ d) ds) out)) := by
    refine impI ?_
    have he : Prov [ExtendRev7 (push7 dX t) (consT d ds) out] _ :=
      horn_elim extendRev7Body_valid (termBelow_tup3 (termBelow_push7 dX ht) (termBelow_consT hd hds) ho) assumeHead
    rw [extendRev7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 803 → FreshInCtx u [ExtendRev7 (push7 dX t) (consT d ds) out] := fun u _ _ =>
      freshInCtx_cons (extendRev7_not_free (not_mem_push7 (termBelow_not_mem ht (by omega)))
        (not_mem_consT (termBelow_not_mem hd (by omega)) (termBelow_not_mem hds (by omega))) (termBelow_not_mem ho (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 803 → u ∉ (ExtendRev7 t (consT (.succ d) ds) out).freeVars := fun u _ _ =>
      extendRev7_not_free (termBelow_not_mem ht (by omega)) (not_mem_consT (termBelow_not_mem hd (by omega)) (termBelow_not_mem hds (by omega))) (termBelow_not_mem ho (by omega))
    have hNFx : ∀ u, 800 ≤ u → u ≤ 803 →
        u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.eq (tup3 (push7 dX t) (consT d ds) out) (tup3 (push7 dX (.var hv0)) (consT (.var hv1) (.var hv2)) (.var hv3)))
                (ExtendRev7 (.var hv0) (consT (.succ (.var hv1)) (.var hv2)) (.var hv3))))))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · by_cases h2 : u = hv2
          · subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
          · have h3 : u = hv3 := by omega
            subst h3; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))
    have hNFp : ∀ u, 800 ≤ u → u ≤ 802 →
        u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2
          (.and (.eq (tup3 (push7 dX t) (consT d ds) out) (tup3 (push7 dP (.var hv0)) (.var hv1) (.var hv2)))
                (ExtendRev7 (.var hv0) (consT .zero (.var hv1)) (.var hv2)))))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · have h2 : u = hv2 := by omega
          subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
    refine orE he ?_ (orE assumeHead ?_ ?_)
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega))) (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7T_ne_zero (zero_lt_num (by decide))) (andEL (tup3_inj assumeHead)))
    · refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (hNFx hv0 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNFx hv0 (by omega) (by omega)) (hNFp hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (hNFx hv1 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNFx hv1 (by omega) (by omega)) (hNFp hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (freshInCtx_cons (hNFx hv2 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNFx hv2 (by omega) (by omega)) (hNFp hv2 (by omega) (by omega))) (hFr hv2 (by omega) (by omega))))
        (freshInCtx_cons (hNFx hv3 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNFx hv3 (by omega) (by omega))
          (by intro hm; simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
              rcases hm with ⟨⟨⟨hb, _⟩, _⟩, _⟩
              rcases hb with (h' | h') | h'
              · exact not_mem_tup3_vars (not_mem_push7 (termBelow_not_mem ht (by omega))) (not_mem_consT (termBelow_not_mem hd (by omega)) (termBelow_not_mem hds (by omega))) (termBelow_not_mem ho (by omega)) h'
              · exact not_mem_tup3_vars (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars]) h'
              · exact extendRev7_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) h'))
          (hFr hv3 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) (hG hv3 (by omega) (by omega)) assumeHead ?_
      exact extendRev7_congr (to900v hv0) (WormOpsPA.termOutside_consT (termOutside_succ (to900v hv1)) (to900v hv2)) (to900v hv3)
        (to900 ht) (to900 (termBelow_consT (termBelow_succ hd) hds)) (to900 ho)
        (eqSymm (andER (push7T_inj (num_lt_radix (d := dX) (by decide)) (num_lt_radix (d := dX) (by decide)) (andEL (tup3_inj (andEL assumeHead))))))
        (cons_congr (congrSucc (eqSymm (andEL (cons_inj (andEL (andER (tup3_inj (andEL assumeHead))))))))
          (eqSymm (andER (cons_inj (andEL (andER (tup3_inj (andEL assumeHead))))))))
        (eqSymm (andER (andER (tup3_inj (andEL assumeHead))))) (andER assumeHead)
    · refine exE3 hv0 hv1 hv2
        (freshInCtx_cons (hNFp hv0 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNFx hv0 (by omega) (by omega)) (hNFp hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (hNFp hv1 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNFx hv1 (by omega) (by omega)) (hNFp hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (freshInCtx_cons (hNFp hv2 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNFx hv2 (by omega) (by omega)) (hNFp hv2 (by omega) (by omega))) (hFr hv2 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (num_ne (by decide : dX ≠ dP))
        (andEL (push7T_inj (num_lt_radix (d := dX) (by decide)) (num_lt_radix (d := dP) (by decide)) (andEL (tup3_inj (andEL assumeHead))))))
  exact impE (ofDerives hClosed) h

theorem extendRev7_elim_cons_P {Γ : List Form} {t w out : Term}
    (ht : TermBelow 800 t) (hw : TermBelow 800 w) (ho : TermBelow 800 out)
    (h : Prov Γ (ExtendRev7 (push7 dP t) w out)) :
    Prov Γ (ExtendRev7 t (consT .zero w) out) := by
  have hClosed : Prov [] (.imp (ExtendRev7 (push7 dP t) w out) (ExtendRev7 t (consT .zero w) out)) := by
    refine impI ?_
    have he : Prov [ExtendRev7 (push7 dP t) w out] _ :=
      horn_elim extendRev7Body_valid (termBelow_tup3 (termBelow_push7 dP ht) hw ho) assumeHead
    rw [extendRev7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 803 → FreshInCtx u [ExtendRev7 (push7 dP t) w out] := fun u _ _ =>
      freshInCtx_cons (extendRev7_not_free (not_mem_push7 (termBelow_not_mem ht (by omega)))
        (termBelow_not_mem hw (by omega)) (termBelow_not_mem ho (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 803 → u ∉ (ExtendRev7 t (consT .zero w) out).freeVars := fun u _ _ =>
      extendRev7_not_free (termBelow_not_mem ht (by omega)) (not_mem_consT (by simp [Term.vars]) (termBelow_not_mem hw (by omega))) (termBelow_not_mem ho (by omega))
    have hNFx : ∀ u, 800 ≤ u → u ≤ 803 →
        u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.eq (tup3 (push7 dP t) w out) (tup3 (push7 dX (.var hv0)) (consT (.var hv1) (.var hv2)) (.var hv3)))
                (ExtendRev7 (.var hv0) (consT (.succ (.var hv1)) (.var hv2)) (.var hv3))))))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · by_cases h2 : u = hv2
          · subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
          · have h3 : u = hv3 := by omega
            subst h3; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))
    have hNFp : ∀ u, 800 ≤ u → u ≤ 802 →
        u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2
          (.and (.eq (tup3 (push7 dP t) w out) (tup3 (push7 dP (.var hv0)) (.var hv1) (.var hv2)))
                (ExtendRev7 (.var hv0) (consT .zero (.var hv1)) (.var hv2)))))).freeVars := fun u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · have h2 : u = hv2 := by omega
          subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
    refine orE he ?_ (orE assumeHead ?_ ?_)
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega))) (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7T_ne_zero (zero_lt_num (by decide))) (andEL (tup3_inj assumeHead)))
    · refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (hNFx hv0 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNFx hv0 (by omega) (by omega)) (hNFp hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (hNFx hv1 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNFx hv1 (by omega) (by omega)) (hNFp hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (freshInCtx_cons (hNFx hv2 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNFx hv2 (by omega) (by omega)) (hNFp hv2 (by omega) (by omega))) (hFr hv2 (by omega) (by omega))))
        (freshInCtx_cons (hNFx hv3 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNFx hv3 (by omega) (by omega))
          (by intro hm; simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
              rcases hm with ⟨⟨⟨hb, _⟩, _⟩, _⟩
              rcases hb with (h' | h') | h'
              · exact not_mem_tup3_vars (not_mem_push7 (termBelow_not_mem ht (by omega))) (termBelow_not_mem hw (by omega)) (termBelow_not_mem ho (by omega)) h'
              · exact not_mem_tup3_vars (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars]) h'
              · exact extendRev7_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) h'))
          (hFr hv3 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) (hG hv3 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (num_ne (by decide : dP ≠ dX))
        (andEL (push7T_inj (num_lt_radix (d := dP) (by decide)) (num_lt_radix (d := dX) (by decide)) (andEL (tup3_inj (andEL assumeHead))))))
    · refine exE3 hv0 hv1 hv2
        (freshInCtx_cons (hNFp hv0 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNFx hv0 (by omega) (by omega)) (hNFp hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (hNFp hv1 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNFx hv1 (by omega) (by omega)) (hNFp hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (freshInCtx_cons (hNFp hv2 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_or (hNFx hv2 (by omega) (by omega)) (hNFp hv2 (by omega) (by omega))) (hFr hv2 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) assumeHead ?_
      exact extendRev7_congr (to900v hv0) (WormOpsPA.termOutside_consT (to900 tb0) (to900v hv1)) (to900v hv2)
        (to900 ht) (to900 (termBelow_consT tb0 hw)) (to900 ho)
        (eqSymm (andER (push7T_inj (num_lt_radix (d := dP) (by decide)) (num_lt_radix (d := dP) (by decide)) (andEL (tup3_inj (andEL assumeHead))))))
        (cons_congr (eqRefl .zero) (eqSymm (andEL (andER (tup3_inj (andEL assumeHead))))))
        (eqSymm (andER (andER (tup3_inj (andEL assumeHead))))) (andER assumeHead)
  exact impE (ofDerives hClosed) h

theorem extendRev7_total {Γ : List Form} (outV : Nat) {xs w : Term}
    (hoV : outV < 800) (hxs : TermBelow 800 xs) (hw : TermBelow 800 w)
    (ho_nf : outV ∉ xs.vars ∧ outV ∉ w.vars)
    (hD : Prov Γ (Data7 xs)) (hW : Prov Γ (IsWord w)) (hne : Prov Γ (.neg (.eq w .zero))) :
    Prov Γ (.ex outV (.and (ExtendRev7 xs w (.var outV)) (.and (IsWord (.var outV)) (.neg (.eq (.var outV) .zero))))) := by
  let F (x' w' : Term) : Form :=
    .imp (Data7 x') (.imp (IsWord w') (.imp (.neg (.eq w' .zero))
      (.ex hv0 (.and (ExtendRev7 x' w' (.var hv0)) (.and (IsWord (.var hv0)) (.neg (.eq (.var hv0) .zero)))))))
  have hFB : ∀ x' w', AllBoundIn 800 906 (F x' w') := fun _ _ =>
    allBoundIn_imp (data7_boundIn _) (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (extendRev7_boundIn _ _ _)
        (allBoundIn_and (isWord_boundIn _) (allBoundIn_neg (allBoundIn_eq _ _ _ _)))))))
  have hFFV : ∀ x' w' z, z ∈ (F x' w').freeVars → z ∈ x'.vars ∨ z ∈ w'.vars := fun _ _ z hz => by
    simp only [F, Form.and, Form.ex, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | h | (h | h) | ⟨h, hne0⟩
    · exact Or.inl (data7_freeVars _ z h)
    · exact Or.inr (isWord_freeVars _ z h)
    · exact Or.inr h
    · simp [Term.vars] at h
    · rcases h with h1 | h2 | h3 | h4
      · rcases extendRev7_freeVars _ _ _ z h1 with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
        · simp [Term.vars] at h'; omega
      · have := isWord_freeVars _ z h2; simp [Term.vars] at this; omega
      · simp [Term.vars] at h3; omega
      · simp [Term.vars] at h4
  have hFSub : ∀ x' w' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x' w').subst v s = F (x'.subst v s) (w'.subst v s) :=
    fun _ _ v hv s => by
      simp only [F, Form.and, Form.ex, Form.subst, show hv0 ≠ v by omega, ↓reduceIte,
        data7_subst _ v (by omega), isWord_subst _ v (by omega), extendRev7_subst _ _ _ v (by omega), Term.subst]
  have hAll : Prov Γ (F xs w) := strong_ind_fn1 F hFB hFFV hFSub (by
    refine impI (impI (impI ?_))
    let IH := Form.bAll 709 (.var 700) (.all 710 (F (.var 709) (.var 710)))
    let Δ0 := [Form.neg (.eq (.var 710) .zero), IsWord (.var 710), Data7 (.var 700), IH]
    have hFr0 : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])))
        (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
          (freshInCtx_cons (data7_not_free (by simp [Term.vars]; omega))
            (freshInCtx_cons (by intro hm; simp only [IH, Form.bAll, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                 rcases hm with ⟨(h | h) | ⟨h, _⟩, _⟩
                                 · simp [Term.vars] at h; omega
                                 · simp [Term.vars] at h; omega
                                 · rcases hFFV _ _ u h with h' | h' <;> simp [Term.vars] at h' <;> omega) (freshInCtx_nil _))))
    have hGNF : ∀ u, u < 700 → u ∉ (Form.ex hv0 (.and (ExtendRev7 (.var 700) (.var 710) (.var hv0)) (.and (IsWord (.var hv0)) (.neg (.eq (.var hv0) .zero))))).freeVars := fun u hu => by
      intro hm; simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
      rcases hm with ⟨h1 | h2 | h3 | h4, _⟩
      · rcases extendRev7_freeVars _ _ _ u h1 with h' | h' | h' <;> simp [Term.vars] at h' <;> omega
      · have := isWord_freeVars _ u h2; simp [Term.vars] at this; omega
      · simp [Term.vars] at h3; omega
      · simp [Term.vars] at h4
    refine data7_cases 600 (by decide) (tbv 700) (by simp [Term.vars]) (hFr0 600 (by omega)) (hGNF 600 (by omega))
      (weakHead (weakHead assumeHead)) ?_ ?_ ?_
    · -- `xs = 0`: witness `out = w`
      refine exI_below hv0 (.var 710) _ (allBoundIn_and (extendRev7_boundIn _ _ _) (allBoundIn_and (isWord_boundIn _) (allBoundIn_neg (allBoundIn_eq _ _ _ _)))) (tbv 710) ?_
      simp only [Form.and, Form.subst, extendRev7_subst _ _ _ hv0 (Or.inl (by decide)),
        isWord_subst _ hv0 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, ↓reduceIte]
      exact andI (extendRev7_congr (to900 tb0) (to900v 710) (to900v 710) (to900v 700) (to900v 710) (to900v 710)
          (eqSymm assumeHead) (eqRefl _) (eqRefl _) (extendRev7_nil (tbv 710)))
        (andI (weakHead (weakHead assumeHead)) (weakHead assumeHead))
    · -- `xs = push7 dX 600`: split `w = consT 601 602`
      let Δx := Form.and (.eq (.var 700) (push7 dX (.var 600))) (Data7 (.var 600)) :: Δ0
      have hFrX : ∀ u, 601 ≤ u → u ≤ 603 → FreshInCtx u Δx := fun u h1 h2 =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (data7_not_free (by simp [Term.vars]; omega))) (hFr0 u (by omega))
      refine isWord_cases 601 602 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
        (hFrX 601 (by omega) (by omega)) (hFrX 602 (by omega) (by omega)) (hGNF 601 (by omega)) (hGNF 602 (by omega))
        (weakHead (weakHead assumeHead)) ?_ ?_
      · exact botE (negE (weakHead (weakHead assumeHead)) assumeHead)
      · let Δx1 := Form.and (.eq (.var 710) (consT (.var 601) (.var 602))) (IsWord (.var 602)) :: Δx
        have hlt : Prov Δx1 (.lt (.var 600) (.var 700)) :=
          ltRwR (.var 600) (eqSymm (andEL (weakHead assumeHead))) (tail_lt_push7 (d := dX) (by decide) (.var 600))
        have hIH : Prov Δx1 (F (.var 600) (consT (.succ (.var 601)) (.var 602))) :=
          inst_ball_fn1 F hFB hFFV (fun _ _ v hv s => hFSub _ _ v (by omega) s) (tbv 600) (termBelow_consT (termBelow_succ (tbv 601)) (tbv 602))
            (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) hlt
        have hEx : Prov Δx1 _ := impE (impE (impE hIH (andER (weakHead assumeHead)))
          (isWord_cons (termBelow_succ (tbv 601)) (tbv 602) (andER assumeHead))) (cons_ne_zero (.succ (.var 601)) (.var 602))
        refine exE hv0 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars])))
          (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars]))) (data7_not_free (by simp [Term.vars])))
            (freshInCtx_cons (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]))
                (freshInCtx_cons (data7_not_free (by simp [Term.vars]))
                  (freshInCtx_cons (by intro hm; simp only [Form.bAll, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                       rcases hm with ⟨(h | h) | ⟨h, _⟩, _⟩
                                       · simp [Term.vars] at h
                                       · simp [Term.vars] at h
                                       · rcases hFFV _ _ hv0 h with h' | h' <;> simp [Term.vars] at h') (freshInCtx_nil _)))))))
          (not_mem_freeVars_ex_self hv0 _) hEx ?_
        let Δx2 := Form.and (ExtendRev7 (.var 600) (consT (.succ (.var 601)) (.var 602)) (.var hv0))
          (.and (IsWord (.var hv0)) (.neg (.eq (.var hv0) .zero))) :: Δx1
        refine exE 603 (freshInCtx_cons (not_mem_freeVars_and (extendRev7_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
            (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])))))
          (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars])))
            (hFrX 603 (by omega) (by omega))))
          (hGNF 603 (by omega)) (ex_eq_var 603 (.var hv0) (by simp [Term.vars])) ?_
        let Δx3 := Form.eq (.var 603) (.var hv0) :: Δx2
        have hE603 : Prov Δx3 (ExtendRev7 (.var 600) (consT (.succ (.var 601)) (.var 602)) (.var 603)) :=
          extendRev7_congr (to900v 600) (to900 (termBelow_consT (termBelow_succ (tbv 601)) (tbv 602))) (to900v hv0)
            (to900v 600) (to900 (termBelow_consT (termBelow_succ (tbv 601)) (tbv 602))) (to900v 603)
            (eqRefl _) (eqRefl _) (eqSymm assumeHead) (andEL (weakHead assumeHead))
        have hStep : Prov Δx3 (ExtendRev7 (.var 700) (.var 710) (.var 603)) :=
          extendRev7_congr (to900 (termBelow_push7 dX (tbv 600))) (to900 (termBelow_consT (tbv 601) (tbv 602))) (to900v 603)
            (to900v 700) (to900v 710) (to900v 603)
            (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqRefl _)
            (extendRev7_cons_X (tbv 600) (tbv 601) (tbv 602) (tbv 603) hE603)
        have hW603 : Prov Δx3 (IsWord (.var 603)) :=
          isWord_congr (to900v hv0) (to900v 603) (eqSymm assumeHead) (andEL (andER (weakHead assumeHead)))
        have hNe603 : Prov Δx3 (.neg (.eq (.var 603) .zero)) :=
          negI (negE (weakHead (andER (andER (weakHead assumeHead)))) (eqTrans (eqSymm (weakHead assumeHead)) assumeHead))
        refine exI_below hv0 (.var 603) _ (allBoundIn_and (extendRev7_boundIn _ _ _) (allBoundIn_and (isWord_boundIn _) (allBoundIn_neg (allBoundIn_eq _ _ _ _)))) (tbv 603) ?_
        simp only [Form.and, Form.subst, extendRev7_subst _ _ _ hv0 (Or.inl (by decide)),
          isWord_subst _ hv0 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, ↓reduceIte]
        exact andI hStep (andI hW603 hNe603)
    · -- `xs = push7 dP 600`: recurse on `(600, consT 0 w)`
      let Δp := Form.and (.eq (.var 700) (push7 dP (.var 600))) (Data7 (.var 600)) :: Δ0
      have hlt : Prov Δp (.lt (.var 600) (.var 700)) :=
        ltRwR (.var 600) (eqSymm (andEL assumeHead)) (tail_lt_push7 (d := dP) (by decide) (.var 600))
      have hIH : Prov Δp (F (.var 600) (consT .zero (.var 710))) :=
        inst_ball_fn1 F hFB hFFV (fun _ _ v hv s => hFSub _ _ v (by omega) s) (tbv 600) (termBelow_consT tb0 (tbv 710))
          (weakHead (weakHead (weakHead (weakHead assumeHead)))) hlt
      have hEx : Prov Δp _ := impE (impE (impE hIH (andER assumeHead))
        (isWord_cons tb0 (tbv 710) (weakHead (weakHead assumeHead)))) (cons_ne_zero .zero (.var 710))
      refine exE hv0 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars]))) (data7_not_free (by simp [Term.vars])))
        (freshInCtx_cons (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]))
            (freshInCtx_cons (data7_not_free (by simp [Term.vars]))
              (freshInCtx_cons (by intro hm; simp only [Form.bAll, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                   rcases hm with ⟨(h | h) | ⟨h, _⟩, _⟩
                                   · simp [Term.vars] at h
                                   · simp [Term.vars] at h
                                   · rcases hFFV _ _ hv0 h with h' | h' <;> simp [Term.vars] at h') (freshInCtx_nil _))))))
        (not_mem_freeVars_ex_self hv0 _) hEx ?_
      let Δp1 := Form.and (ExtendRev7 (.var 600) (consT .zero (.var 710)) (.var hv0))
        (.and (IsWord (.var hv0)) (.neg (.eq (.var hv0) .zero))) :: Δp
      refine exE 601 (freshInCtx_cons (not_mem_freeVars_and (extendRev7_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
          (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])))))
        (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars]))) (data7_not_free (by simp [Term.vars]))) (hFr0 601 (by omega))))
        (hGNF 601 (by omega)) (ex_eq_var 601 (.var hv0) (by simp [Term.vars])) ?_
      let Δp2 := Form.eq (.var 601) (.var hv0) :: Δp1
      have hE601 : Prov Δp2 (ExtendRev7 (.var 600) (consT .zero (.var 710)) (.var 601)) :=
        extendRev7_congr (to900v 600) (to900 (termBelow_consT tb0 (tbv 710))) (to900v hv0)
          (to900v 600) (to900 (termBelow_consT tb0 (tbv 710))) (to900v 601)
          (eqRefl _) (eqRefl _) (eqSymm assumeHead) (andEL (weakHead assumeHead))
      have hStep : Prov Δp2 (ExtendRev7 (.var 700) (.var 710) (.var 601)) :=
        extendRev7_congr (to900 (termBelow_push7 dP (tbv 600))) (to900v 710) (to900v 601)
          (to900v 700) (to900v 710) (to900v 601)
          (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqRefl _) (eqRefl _)
          (extendRev7_cons_P (tbv 600) (tbv 710) (tbv 601) hE601)
      have hW601 : Prov Δp2 (IsWord (.var 601)) :=
        isWord_congr (to900v hv0) (to900v 601) (eqSymm assumeHead) (andEL (andER (weakHead assumeHead)))
      have hNe601 : Prov Δp2 (.neg (.eq (.var 601) .zero)) :=
        negI (negE (weakHead (andER (andER (weakHead assumeHead)))) (eqTrans (eqSymm (weakHead assumeHead)) assumeHead))
      refine exI_below hv0 (.var 601) _ (allBoundIn_and (extendRev7_boundIn _ _ _) (allBoundIn_and (isWord_boundIn _) (allBoundIn_neg (allBoundIn_eq _ _ _ _)))) (tbv 601) ?_
      simp only [Form.and, Form.subst, extendRev7_subst _ _ _ hv0 (Or.inl (by decide)),
        isWord_subst _ hv0 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, ↓reduceIte]
      exact andI hStep (andI hW601 hNe601)) hxs hw
  have hEx0 := impE (impE (impE hAll hD) hW) hne
  have hRename : Prov [] (.imp (.ex hv0 (.and (ExtendRev7 xs w (.var hv0)) (.and (IsWord (.var hv0)) (.neg (.eq (.var hv0) .zero)))))
      (.ex outV (.and (ExtendRev7 xs w (.var outV)) (.and (IsWord (.var outV)) (.neg (.eq (.var outV) .zero)))))) := by
    refine impI (exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (extendRev7_not_free (termBelow_not_mem hxs (by omega)) (termBelow_not_mem hw (by omega)) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega)) (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])))))))
      assumeHead ?_)
    refine exE outV (freshInCtx_cons (not_mem_freeVars_and (extendRev7_not_free ho_nf.1 ho_nf.2 (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega)) (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])))))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (extendRev7_not_free ho_nf.1 ho_nf.2 (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega)) (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]))))))) (freshInCtx_nil _)))
      (not_mem_freeVars_ex_self outV _) (ex_eq_var outV (.var hv0) (by simp [Term.vars]; omega)) ?_
    exact exI_self outV _ (andI (extendRev7_congr (to900 hxs) (to900 hw) (to900v hv0) (to900 hxs) (to900 hw) (to900 (termBelow_var hoV))
        (eqRefl _) (eqRefl _) (eqSymm assumeHead) (andEL (weakHead assumeHead)))
      (andI (isWord_congr (to900v hv0) (to900 (termBelow_var hoV)) (eqSymm assumeHead) (andEL (andER (weakHead assumeHead))))
        (negI (negE (weakHead (andER (andER (weakHead assumeHead)))) (eqTrans (eqSymm (weakHead assumeHead)) assumeHead)))))
  exact impE (ofDerives hRename) hEx0

theorem extendRev7_unique {Γ : List Form} {xs w o1 o2 : Term}
    (hxs : TermBelow 800 xs) (hw : TermBelow 800 w) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (hD : Prov Γ (Data7 xs)) (hW : Prov Γ (IsWord w)) (hne : Prov Γ (.neg (.eq w .zero)))
    (h1 : Prov Γ (ExtendRev7 xs w o1)) (h2 : Prov Γ (ExtendRev7 xs w o2)) :
    Prov Γ (.eq o1 o2) := by
  let F (x' w' a' b' : Term) : Form :=
    .imp (Data7 x') (.imp (IsWord w') (.imp (.neg (.eq w' .zero)) (.imp (ExtendRev7 x' w' a') (.imp (ExtendRev7 x' w' b') (.eq a' b')))))
  have hFB : ∀ x' w' a' b', AllBoundIn 800 906 (F x' w' a' b') := fun _ _ _ _ =>
    allBoundIn_imp (data7_boundIn _) (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (extendRev7_boundIn _ _ _) (allBoundIn_imp (extendRev7_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))))
  have hFFV : ∀ x' w' a' b' z, z ∈ (F x' w' a' b').freeVars → z ∈ x'.vars ∨ z ∈ w'.vars ∨ z ∈ a'.vars ∨ z ∈ b'.vars :=
    fun _ _ _ _ z hz => by
      simp only [F, Form.freeVars, List.mem_append] at hz
      rcases hz with h | h | (h | h) | h | h | h | h
      · exact Or.inl (data7_freeVars _ z h)
      · exact Or.inr (Or.inl (isWord_freeVars _ z h))
      · exact Or.inr (Or.inl h)
      · simp [Term.vars] at h
      · rcases extendRev7_freeVars _ _ _ z h with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
      · rcases extendRev7_freeVars _ _ _ z h with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inr h'))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  have hFSub : ∀ x' w' a' b' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F x' w' a' b').subst v s = F (x'.subst v s) (w'.subst v s) (a'.subst v s) (b'.subst v s) :=
    fun _ _ _ _ v hv s => by
      simp only [F, Form.subst, data7_subst _ v (by omega), isWord_subst _ v (by omega),
        extendRev7_subst _ _ _ v (by omega), Term.subst]
  have hAll : Prov Γ (F xs w o1 o2) := strong_ind_fn3 F hFB hFFV hFSub (by
    refine impI (impI (impI (impI (impI ?_))))
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (.all 712 (F (.var 709) (.var 710) (.var 711) (.var 712)))))
    let Δ0 := [ExtendRev7 (.var 700) (.var 710) (.var 712), ExtendRev7 (.var 700) (.var 710) (.var 711),
      Form.neg (.eq (.var 710) .zero), IsWord (.var 710), Data7 (.var 700), IH]
    have hFr0 : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (extendRev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (extendRev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
              (freshInCtx_cons (data7_not_free (by simp [Term.vars]; omega))
                (freshInCtx_cons (by intro hm; simp only [IH, Form.bAll, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                     rcases hm with ⟨(h | h) | ⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩
                                     · simp [Term.vars] at h; omega
                                     · simp [Term.vars] at h; omega
                                     · rcases hFFV _ _ _ _ u h with h' | h' | h' | h' <;> simp [Term.vars] at h' <;> omega) (freshInCtx_nil _))))))
    have hGNF : ∀ u, u < 700 → u ∉ (Form.eq (.var 711) (.var 712)).freeVars := fun u hu =>
      not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine data7_cases 600 (by decide) (tbv 700) (by simp [Term.vars]) (hFr0 600 (by omega)) (hGNF 600 (by omega))
      (weakHead (weakHead (weakHead (weakHead assumeHead)))) ?_ ?_ ?_
    · let Δn := Form.eq (.var 700) .zero :: Δ0
      have hE1 : Prov Δn (.eq (.var 711) (.var 710)) := extendRev7_elim_nil (tbv 710) (tbv 711)
        (extendRev7_congr (to900v 700) (to900v 710) (to900v 711) (to900 tb0) (to900v 710) (to900v 711) assumeHead (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead)))
      have hE2 : Prov Δn (.eq (.var 712) (.var 710)) := extendRev7_elim_nil (tbv 710) (tbv 712)
        (extendRev7_congr (to900v 700) (to900v 710) (to900v 712) (to900 tb0) (to900v 710) (to900v 712) assumeHead (eqRefl _) (eqRefl _) (weakHead assumeHead))
      exact eqTrans hE1 (eqSymm hE2)
    · let Δx := Form.and (.eq (.var 700) (push7 dX (.var 600))) (Data7 (.var 600)) :: Δ0
      have hFrX : ∀ u, 601 ≤ u → u ≤ 602 → FreshInCtx u Δx := fun u h1 h2 =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (data7_not_free (by simp [Term.vars]; omega))) (hFr0 u (by omega))
      refine isWord_cases 601 602 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
        (hFrX 601 (by omega) (by omega)) (hFrX 602 (by omega) (by omega)) (hGNF 601 (by omega)) (hGNF 602 (by omega))
        (weakHead (weakHead (weakHead (weakHead assumeHead)))) ?_ ?_
      · exact botE (negE (weakHead (weakHead (weakHead (weakHead assumeHead)))) assumeHead)
      · let Δx1 := Form.and (.eq (.var 710) (consT (.var 601) (.var 602))) (IsWord (.var 602)) :: Δx
        have hlt : Prov Δx1 (.lt (.var 600) (.var 700)) :=
          ltRwR (.var 600) (eqSymm (andEL (weakHead assumeHead))) (tail_lt_push7 (d := dX) (by decide) (.var 600))
        have hIH : Prov Δx1 (F (.var 600) (consT (.succ (.var 601)) (.var 602)) (.var 711) (.var 712)) :=
          inst_ball_fn3 F hFB hFFV (fun _ _ _ _ v hv s => hFSub _ _ _ _ v (by omega) s) (tbv 600) (termBelow_consT (termBelow_succ (tbv 601)) (tbv 602)) (tbv 711) (tbv 712)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) hlt
        have hE1 : Prov Δx1 (ExtendRev7 (.var 600) (consT (.succ (.var 601)) (.var 602)) (.var 711)) :=
          extendRev7_elim_cons_X (tbv 600) (tbv 601) (tbv 602) (tbv 711)
            (extendRev7_congr (to900v 700) (to900v 710) (to900v 711)
              (to900 (termBelow_push7 dX (tbv 600))) (to900 (termBelow_consT (tbv 601) (tbv 602))) (to900v 711)
              (andEL (weakHead assumeHead)) (andEL assumeHead) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
        have hE2 : Prov Δx1 (ExtendRev7 (.var 600) (consT (.succ (.var 601)) (.var 602)) (.var 712)) :=
          extendRev7_elim_cons_X (tbv 600) (tbv 601) (tbv 602) (tbv 712)
            (extendRev7_congr (to900v 700) (to900v 710) (to900v 712)
              (to900 (termBelow_push7 dX (tbv 600))) (to900 (termBelow_consT (tbv 601) (tbv 602))) (to900v 712)
              (andEL (weakHead assumeHead)) (andEL assumeHead) (eqRefl _) (weakHead (weakHead assumeHead)))
        exact impE (impE (impE (impE (impE hIH (andER (weakHead assumeHead)))
          (isWord_cons (termBelow_succ (tbv 601)) (tbv 602) (andER assumeHead))) (cons_ne_zero _ _)) hE1) hE2
    · let Δp := Form.and (.eq (.var 700) (push7 dP (.var 600))) (Data7 (.var 600)) :: Δ0
      have hlt : Prov Δp (.lt (.var 600) (.var 700)) :=
        ltRwR (.var 600) (eqSymm (andEL assumeHead)) (tail_lt_push7 (d := dP) (by decide) (.var 600))
      have hIH : Prov Δp (F (.var 600) (consT .zero (.var 710)) (.var 711) (.var 712)) :=
        inst_ball_fn3 F hFB hFFV (fun _ _ _ _ v hv s => hFSub _ _ _ _ v (by omega) s) (tbv 600) (termBelow_consT tb0 (tbv 710)) (tbv 711) (tbv 712)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) hlt
      have hE1 : Prov Δp (ExtendRev7 (.var 600) (consT .zero (.var 710)) (.var 711)) :=
        extendRev7_elim_cons_P (tbv 600) (tbv 710) (tbv 711)
          (extendRev7_congr (to900v 700) (to900v 710) (to900v 711) (to900 (termBelow_push7 dP (tbv 600))) (to900v 710) (to900v 711)
            (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead)))
      have hE2 : Prov Δp (ExtendRev7 (.var 600) (consT .zero (.var 710)) (.var 712)) :=
        extendRev7_elim_cons_P (tbv 600) (tbv 710) (tbv 712)
          (extendRev7_congr (to900v 700) (to900v 710) (to900v 712) (to900 (termBelow_push7 dP (tbv 600))) (to900v 710) (to900v 712)
            (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead assumeHead))
      exact impE (impE (impE (impE (impE hIH (andER assumeHead))
        (isWord_cons tb0 (tbv 710) (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (cons_ne_zero _ _)) hE1) hE2) hxs hw ho1 ho2
  exact impE (impE (impE (impE (impE hAll hD) hW) hne) h1) h2

theorem extendRev7_isWord_ne {Γ : List Form} {xs w out : Term}
    (hxs : TermBelow 800 xs) (hw : TermBelow 800 w) (ho : TermBelow 800 out)
    (hD : Prov Γ (Data7 xs)) (hW : Prov Γ (IsWord w)) (hne : Prov Γ (.neg (.eq w .zero)))
    (hE : Prov Γ (ExtendRev7 xs w out)) :
    Prov Γ (.and (IsWord out) (.neg (.eq out .zero))) := by
  let F (x' w' o' : Term) : Form :=
    .imp (Data7 x') (.imp (IsWord w') (.imp (.neg (.eq w' .zero)) (.imp (ExtendRev7 x' w' o') (.and (IsWord o') (.neg (.eq o' .zero))))))
  have hFB : ∀ x' w' o', AllBoundIn 800 906 (F x' w' o') := fun _ _ _ =>
    allBoundIn_imp (data7_boundIn _) (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (extendRev7_boundIn _ _ _) (allBoundIn_and (isWord_boundIn _) (allBoundIn_neg (allBoundIn_eq _ _ _ _))))))
  have hFSub : ∀ x' w' o' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F x' w' o').subst v s = F (x'.subst v s) (w'.subst v s) (o'.subst v s) :=
    fun _ _ _ v hv s => by
      simp only [F, Form.and, Form.subst, data7_subst _ v (by omega), isWord_subst _ v (by omega),
        extendRev7_subst _ _ _ v (by omega), Term.subst]
  have hClosed : Prov [] (.all 700 (.all 710 (.all 711 (F (.var 700) (.var 710) (.var 711))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (impI (impI (impI (impI ?_))))))
    let Δ := [ExtendRev7 (.var 700) (.var 710) (.var 711), .neg (.eq (.var 710) .zero), IsWord (.var 710), Data7 (.var 700)]
    have hEx : Prov Δ _ := extendRev7_total 600 (by decide) (tbv 700) (tbv 710) ⟨by simp [Term.vars], by simp [Term.vars]⟩
      (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead assumeHead)) (weakHead assumeHead)
    refine exE 600 (freshInCtx_cons (extendRev7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_cons (data7_not_free (by simp [Term.vars])) (freshInCtx_nil _)))))
      (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])))) hEx ?_
    let Δ1 := Form.and (ExtendRev7 (.var 700) (.var 710) (.var 600)) (.and (IsWord (.var 600)) (.neg (.eq (.var 600) .zero))) :: Δ
    have hEq : Prov Δ1 (.eq (.var 600) (.var 711)) :=
      extendRev7_unique (tbv 700) (tbv 710) (tbv 600) (tbv 711)
        (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead (weakHead assumeHead)))
        (weakHead (weakHead assumeHead)) (andEL assumeHead) (weakHead assumeHead)
    exact andI (isWord_congr (to900v 600) (to900v 711) hEq (andEL (andER assumeHead)))
      (negI (negE (weakHead (andER (andER assumeHead))) (eqTrans (weakHead hEq) assumeHead)))
  exact impE (impE (impE (impE (inst_closed_fn3 F hFB hFSub hxs hw ho hClosed) hD) hW) hne) hE

theorem extendRev7_push7 {Γ : List Form} {xs w ys xy m out : Term}
    (hxs : TermBelow 800 xs) (hw : TermBelow 800 w) (hys : TermBelow 800 ys)
    (hxy : TermBelow 800 xy) (hm : TermBelow 800 m) (ho : TermBelow 800 out)
    (hD : Prov Γ (Data7 xs)) (hW : Prov Γ (IsWord w)) (hne : Prov Γ (.neg (.eq w .zero)))
    (hP : Prov Γ (Push7 xs ys xy)) (hE1 : Prov Γ (ExtendRev7 xs w m)) (hE2 : Prov Γ (ExtendRev7 ys m out)) :
    Prov Γ (ExtendRev7 xy w out) := by
  let F (x' w' y' xy' m' o' : Term) : Form :=
    .imp (Data7 x') (.imp (IsWord w') (.imp (.neg (.eq w' .zero))
      (.imp (Push7 x' y' xy') (.imp (ExtendRev7 x' w' m') (.imp (ExtendRev7 y' m' o') (ExtendRev7 xy' w' o'))))))
  have hFB : ∀ x' w' y' xy' m' o', AllBoundIn 800 906 (F x' w' y' xy' m' o') := fun _ _ _ _ _ _ =>
    allBoundIn_imp (data7_boundIn _) (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (extendRev7_boundIn _ _ _) (allBoundIn_imp (extendRev7_boundIn _ _ _) (extendRev7_boundIn _ _ _))))))
  have hFFV : ∀ x' w' y' xy' m' o' z, z ∈ (F x' w' y' xy' m' o').freeVars →
      z ∈ x'.vars ∨ z ∈ w'.vars ∨ z ∈ y'.vars ∨ z ∈ xy'.vars ∨ z ∈ m'.vars ∨ z ∈ o'.vars :=
    fun _ _ _ _ _ _ z hz => by
      simp only [F, Form.freeVars, List.mem_append] at hz
      rcases hz with h | h | (h | h) | h | h | h | h
      · exact Or.inl (data7_freeVars _ z h)
      · exact Or.inr (Or.inl (isWord_freeVars _ z h))
      · exact Or.inr (Or.inl h)
      · simp [Term.vars] at h
      · rcases push7_freeVars _ _ _ z h with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
      · rcases extendRev7_freeVars _ _ _ z h with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
      · rcases extendRev7_freeVars _ _ _ z h with h' | h' | h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))
      · rcases extendRev7_freeVars _ _ _ z h with h' | h' | h'
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))
  have hFSub : ∀ x' w' y' xy' m' o' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F x' w' y' xy' m' o').subst v s =
      F (x'.subst v s) (w'.subst v s) (y'.subst v s) (xy'.subst v s) (m'.subst v s) (o'.subst v s) :=
    fun _ _ _ _ _ _ v hv s => by
      simp only [F, Form.subst, data7_subst _ v (by omega), isWord_subst _ v (by omega),
        push7_subst_form _ _ _ v (by omega), extendRev7_subst _ _ _ v (by omega), Term.subst]
  have hAll : Prov Γ (F xs w ys xy m out) := strong_ind_fn5 F hFB hFFV hFSub (by
    refine impI (impI (impI (impI (impI (impI ?_)))))
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (.all 712 (.all 713 (.all 714 (F (.var 709) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714)))))))
    let Δ0 := [ExtendRev7 (.var 711) (.var 713) (.var 714), ExtendRev7 (.var 700) (.var 710) (.var 713),
      Push7 (.var 700) (.var 711) (.var 712), Form.neg (.eq (.var 710) .zero), IsWord (.var 710), Data7 (.var 700), IH]
    have hFr0 : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (extendRev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (extendRev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                (freshInCtx_cons (data7_not_free (by simp [Term.vars]; omega))
                  (freshInCtx_cons (by intro hm; simp only [IH, Form.bAll, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                       rcases hm with ⟨(h | h) | ⟨⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
                                       · simp [Term.vars] at h; omega
                                       · simp [Term.vars] at h; omega
                                       · rcases hFFV _ _ _ _ _ _ u h with h' | h' | h' | h' | h' | h' <;> simp [Term.vars] at h' <;> omega) (freshInCtx_nil _)))))))
    have hGNF : ∀ u, u < 700 → u ∉ (ExtendRev7 (.var 712) (.var 710) (.var 714)).freeVars := fun u hu =>
      extendRev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine data7_cases 600 (by decide) (tbv 700) (by simp [Term.vars]) (hFr0 600 (by omega)) (hGNF 600 (by omega))
      (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) ?_ ?_ ?_
    · let Δn := Form.eq (.var 700) .zero :: Δ0
      have hEqXY : Prov Δn (.eq (.var 712) (.var 711)) :=
        push7_elim_nil (tbv 711) (tbv 712)
          (push7_form_congr (to900v 700) (to900v 711) (to900v 712) (to900 tb0) (to900v 711) (to900v 712)
            assumeHead (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
      have hEqM : Prov Δn (.eq (.var 713) (.var 710)) :=
        extendRev7_elim_nil (tbv 710) (tbv 713)
          (extendRev7_congr (to900v 700) (to900v 710) (to900v 713) (to900 tb0) (to900v 710) (to900v 713)
            assumeHead (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead)))
      exact extendRev7_congr (to900v 711) (to900v 713) (to900v 714) (to900v 712) (to900v 710) (to900v 714)
        (eqSymm hEqXY) hEqM (eqRefl _) (weakHead assumeHead)
    · let Δx := Form.and (.eq (.var 700) (push7 dX (.var 600))) (Data7 (.var 600)) :: Δ0
      have hFrX : ∀ u, 601 ≤ u → u ≤ 603 → FreshInCtx u Δx := fun u h1 h2 =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (data7_not_free (by simp [Term.vars]; omega))) (hFr0 u (by omega))
      refine isWord_cases 601 602 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
        (hFrX 601 (by omega) (by omega)) (hFrX 602 (by omega) (by omega)) (hGNF 601 (by omega)) (hGNF 602 (by omega))
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) ?_ ?_
      · exact botE (negE (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) assumeHead)
      · let Δx1 := Form.and (.eq (.var 710) (consT (.var 601) (.var 602))) (IsWord (.var 602)) :: Δx
        have hEP : Prov Δx1 (.ex 603 (.and (.eq (.var 712) (push7 dX (.var 603))) (Push7 (.var 600) (.var 711) (.var 603)))) :=
          push7_elim_cons 603 (by decide) (termBelow_num 800 dX) (tbv 600) (tbv 711) (tbv 712)
            ⟨by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
            (zero_lt_num (by decide)) (num_lt_radix (by decide))
            (push7_form_congr (to900v 700) (to900v 711) (to900v 712) (to900 (termBelow_push7 dX (tbv 600))) (to900v 711) (to900v 712)
              (andEL (weakHead assumeHead)) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        refine exE 603 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars])))
            (hFrX 603 (by omega) (by omega))) (hGNF 603 (by omega)) hEP ?_
        let Δx2 := Form.and (.eq (.var 712) (push7 dX (.var 603))) (Push7 (.var 600) (.var 711) (.var 603)) :: Δx1
        have hlt : Prov Δx2 (.lt (.var 600) (.var 700)) :=
          ltRwR (.var 600) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (tail_lt_push7 (d := dX) (by decide) (.var 600))
        have hIH : Prov Δx2 (F (.var 600) (consT (.succ (.var 601)) (.var 602)) (.var 711) (.var 603) (.var 713) (.var 714)) :=
          inst_ball_fn5 F hFB hFFV (fun _ _ _ _ _ _ v hv s => hFSub _ _ _ _ _ _ v (by omega) s)
            (tbv 600) (termBelow_consT (termBelow_succ (tbv 601)) (tbv 602)) (tbv 711) (tbv 603) (tbv 713) (tbv 714)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))) hlt
        have hE1' : Prov Δx2 (ExtendRev7 (.var 600) (consT (.succ (.var 601)) (.var 602)) (.var 713)) :=
          extendRev7_elim_cons_X (tbv 600) (tbv 601) (tbv 602) (tbv 713)
            (extendRev7_congr (to900v 700) (to900v 710) (to900v 713)
              (to900 (termBelow_push7 dX (tbv 600))) (to900 (termBelow_consT (tbv 601) (tbv 602))) (to900v 713)
              (andEL (weakHead (weakHead assumeHead))) (andEL (weakHead assumeHead)) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        have hSub : Prov Δx2 (ExtendRev7 (.var 603) (consT (.succ (.var 601)) (.var 602)) (.var 714)) :=
          impE (impE (impE (impE (impE (impE hIH (andER (weakHead (weakHead assumeHead))))
            (isWord_cons (termBelow_succ (tbv 601)) (tbv 602) (andER (weakHead assumeHead))))
            (cons_ne_zero _ _)) (andER assumeHead)) hE1') (weakHead (weakHead (weakHead assumeHead)))
        exact extendRev7_congr (to900 (termBelow_push7 dX (tbv 603))) (to900 (termBelow_consT (tbv 601) (tbv 602))) (to900v 714)
          (to900v 712) (to900v 710) (to900v 714)
          (eqSymm (andEL assumeHead)) (eqSymm (andEL (weakHead assumeHead))) (eqRefl _)
          (extendRev7_cons_X (tbv 603) (tbv 601) (tbv 602) (tbv 714) hSub)
    · let Δp := Form.and (.eq (.var 700) (push7 dP (.var 600))) (Data7 (.var 600)) :: Δ0
      have hEP : Prov Δp (.ex 601 (.and (.eq (.var 712) (push7 dP (.var 601))) (Push7 (.var 600) (.var 711) (.var 601)))) :=
        push7_elim_cons 601 (by decide) (termBelow_num 800 dP) (tbv 600) (tbv 711) (tbv 712)
          ⟨by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          (zero_lt_num (by decide)) (num_lt_radix (by decide))
          (push7_form_congr (to900v 700) (to900v 711) (to900v 712) (to900 (termBelow_push7 dP (tbv 600))) (to900v 711) (to900v 712)
            (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
      refine exE 601 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])))
          (data7_not_free (by simp [Term.vars]))) (hFr0 601 (by omega))) (hGNF 601 (by omega)) hEP ?_
      let Δp1 := Form.and (.eq (.var 712) (push7 dP (.var 601))) (Push7 (.var 600) (.var 711) (.var 601)) :: Δp
      have hlt : Prov Δp1 (.lt (.var 600) (.var 700)) :=
        ltRwR (.var 600) (eqSymm (andEL (weakHead assumeHead))) (tail_lt_push7 (d := dP) (by decide) (.var 600))
      have hIH : Prov Δp1 (F (.var 600) (consT .zero (.var 710)) (.var 711) (.var 601) (.var 713) (.var 714)) :=
        inst_ball_fn5 F hFB hFFV (fun _ _ _ _ _ _ v hv s => hFSub _ _ _ _ _ _ v (by omega) s)
          (tbv 600) (termBelow_consT tb0 (tbv 710)) (tbv 711) (tbv 601) (tbv 713) (tbv 714)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) hlt
      have hE1' : Prov Δp1 (ExtendRev7 (.var 600) (consT .zero (.var 710)) (.var 713)) :=
        extendRev7_elim_cons_P (tbv 600) (tbv 710) (tbv 713)
          (extendRev7_congr (to900v 700) (to900v 710) (to900v 713) (to900 (termBelow_push7 dP (tbv 600))) (to900v 710) (to900v 713)
            (andEL (weakHead assumeHead)) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
      have hSub : Prov Δp1 (ExtendRev7 (.var 601) (consT .zero (.var 710)) (.var 714)) :=
        impE (impE (impE (impE (impE (impE hIH (andER (weakHead assumeHead)))
          (isWord_cons tb0 (tbv 710) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          (cons_ne_zero _ _)) (andER assumeHead)) hE1') (weakHead (weakHead assumeHead))
      exact extendRev7_congr (to900 (termBelow_push7 dP (tbv 601))) (to900v 710) (to900v 714) (to900v 712) (to900v 710) (to900v 714)
        (eqSymm (andEL assumeHead)) (eqRefl _) (eqRefl _) (extendRev7_cons_P (tbv 601) (tbv 710) (tbv 714) hSub)) hxs hw hys hxy hm ho
  exact impE (impE (impE (impE (impE (impE hAll hD) hW) hne) hP) hE1) hE2

theorem extendRev7_pushRun_dX {Γ : List Form} {n d ds xn : Term}
    (hn : TermBelow 800 n) (hd : TermBelow 800 d) (hds : TermBelow 800 ds) (hxn : TermBelow 800 xn)
    (hR : Prov Γ (PushRun (.num dX) n .zero xn)) :
    Prov Γ (ExtendRev7 xn (consT d ds) (consT (.add d n) ds)) := by
  let F (n' d' ds' x' : Term) : Form :=
    .imp (PushRun (.num dX) n' .zero x') (ExtendRev7 x' (consT d' ds') (consT (.add d' n') ds'))
  have hFB : ∀ n' d' ds' x', AllBoundIn 800 906 (F n' d' ds' x') := fun _ _ _ _ =>
    allBoundIn_imp (pushRun_boundIn _ _ _ _) (extendRev7_boundIn _ _ _)
  have hFFV : ∀ n' d' ds' x' z, z ∈ (F n' d' ds' x').freeVars → z ∈ n'.vars ∨ z ∈ d'.vars ∨ z ∈ ds'.vars ∨ z ∈ x'.vars :=
    fun _ _ _ _ z hz => by
      simp only [F, Form.freeVars, List.mem_append] at hz
      rcases hz with h | h
      · rcases pushRun_freeVars _ _ _ _ z h with h' | h' | h' | h'
        · rw [term_vars_num] at h'; simp at h'
        · exact Or.inl h'
        · simp [Term.vars] at h'
        · exact Or.inr (Or.inr (Or.inr h'))
      · rcases extendRev7_freeVars _ _ _ z h with h' | h' | h'
        · exact Or.inr (Or.inr (Or.inr h'))
        · rcases mem_consT_vars h' with h1 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
        · rcases mem_consT_vars h' with h1 | h2
          · simp only [Term.vars, List.mem_append] at h1
            exact h1.elim (Or.inr ∘ Or.inl) Or.inl
          · exact Or.inr (Or.inr (Or.inl h2))
  have hFSub : ∀ n' d' ds' x' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F n' d' ds' x').subst v s = F (n'.subst v s) (d'.subst v s) (ds'.subst v s) (x'.subst v s) :=
    fun _ _ _ _ v hv s => by
      simp only [F, Form.subst, pushRun_subst _ _ _ _ v (by omega), extendRev7_subst _ _ _ v (by omega),
        consT_subst, term_subst_num, Term.subst]
  have hAll : Prov Γ (F n d ds xn) := nat_ind_fn3 F hFB hFFV hFSub
    (by
      refine impI ?_
      have hEq : Prov [PushRun (.num dX) .zero .zero (.var 712)] (.eq (.var 712) .zero) :=
        pushRun_elim_zero (termBelow_num 800 dX) tb0 (tbv 712) assumeHead
      exact extendRev7_congr (to900 tb0) (to900 (termBelow_consT (tbv 710) (tbv 711))) (to900 (termBelow_consT (tbv 710) (tbv 711)))
        (to900v 712) (to900 (termBelow_consT (tbv 710) (tbv 711))) (to900 (termBelow_consT (termBelow_add (tbv 710) tb0) (tbv 711)))
        (eqSymm hEq) (eqRefl _) (cons_congr (eqSymm (addZero (.var 710))) (eqRefl _))
        (extendRev7_nil (termBelow_consT (tbv 710) (tbv 711))))
    (by
      refine impI ?_
      let Δ0 := [PushRun (.num dX) (.succ (.var 700)) .zero (.var 712),
        .all 710 (.all 711 (.all 712 (F (.var 700) (.var 710) (.var 711) (.var 712))))]
      have hE : Prov Δ0 (.ex 600 (.and (.eq (.var 712) (push7 dX (.var 600))) (PushRun (.num dX) (.var 700) .zero (.var 600)))) :=
        pushRun_elim_succ 600 (by decide) (termBelow_num 800 dX) (tbv 700) tb0 (tbv 712)
          ⟨by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead
      refine exE 600 (freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                               rcases hFFV _ _ _ _ 600 hm.1.1.1 with h' | h' | h' | h' <;> simp [Term.vars] at h') (freshInCtx_nil _)))
        (extendRev7_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))
          (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) hE ?_
      let Δ1 := Form.and (.eq (.var 712) (push7 dX (.var 600))) (PushRun (.num dX) (.var 700) .zero (.var 600)) :: Δ0
      have hIH : Prov Δ1 (F (.var 700) (.succ (.var 710)) (.var 711) (.var 600)) :=
        inst_all_fn3 (fun d' ds' x' => F (.var 700) d' ds' x') (fun _ _ _ => hFB _ _ _ _)
          (fun z hz => by rcases hFFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ _ v hv s => by rw [hFSub _ _ _ _ v (by omega)]; simp [Term.subst, show (700 : Nat) ≠ v by omega])
          (termBelow_succ (tbv 710)) (tbv 711) (tbv 600) (weakHead (weakHead assumeHead))
      have hSub : Prov Δ1 (ExtendRev7 (.var 600) (consT (.succ (.var 710)) (.var 711)) (consT (.add (.succ (.var 710)) (.var 700)) (.var 711))) :=
        impE hIH (andER assumeHead)
      have hAddEq : Prov Δ1 (.eq (.add (.succ (.var 710)) (.var 700)) (.add (.var 710) (.succ (.var 700)))) :=
        eqTrans (succAdd (.var 710) (.var 700)) (eqSymm (addSucc (.var 710) (.var 700)))
      exact extendRev7_congr (to900 (termBelow_push7 dX (tbv 600)))
        (to900 (termBelow_consT (tbv 710) (tbv 711))) (to900 (termBelow_consT (termBelow_add (termBelow_succ (tbv 710)) (tbv 700)) (tbv 711)))
        (to900v 712) (to900 (termBelow_consT (tbv 710) (tbv 711))) (to900 (termBelow_consT (termBelow_add (tbv 710) (termBelow_succ (tbv 700))) (tbv 711)))
        (eqSymm (andEL assumeHead)) (eqRefl _) (cons_congr hAddEq (eqRefl _))
        (extendRev7_cons_X (tbv 600) (tbv 710) (tbv 711) (termBelow_consT (termBelow_add (termBelow_succ (tbv 710)) (tbv 700)) (tbv 711)) hSub))
    hn hd hds hxn
  exact impE hAll hR

theorem extendRev7_blocks7 {Γ : List Form} {xs w out rxs bw bout : Term}
    (hxs : TermBelow 800 xs) (hw : TermBelow 800 w) (ho : TermBelow 800 out)
    (hrxs : TermBelow 800 rxs) (hbw : TermBelow 800 bw) (hbout : TermBelow 800 bout)
    (hD : Prov Γ (Data7 xs)) (hW : Prov Γ (IsWord w)) (hne : Prov Γ (.neg (.eq w .zero)))
    (hE : Prov Γ (ExtendRev7 xs w out)) (hR : Prov Γ (Rev7 xs rxs))
    (hBw : Prov Γ (Blocks7 w bw)) (hBo : Prov Γ (Blocks7 out bout)) :
    Prov Γ (Push7 rxs bw bout) := by
  let F (x' w' o' rx' bw' bo' : Term) : Form :=
    .imp (Data7 x') (.imp (IsWord w') (.imp (.neg (.eq w' .zero))
      (.imp (ExtendRev7 x' w' o') (.imp (Rev7 x' rx') (.imp (Blocks7 w' bw') (.imp (Blocks7 o' bo') (Push7 rx' bw' bo')))))))
  have hFB : ∀ x' w' o' rx' bw' bo', AllBoundIn 800 906 (F x' w' o' rx' bw' bo') := fun _ _ _ _ _ _ =>
    allBoundIn_imp (data7_boundIn _) (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (extendRev7_boundIn _ _ _) (allBoundIn_imp (rev7_boundIn _ _)
        (allBoundIn_imp (blocks7_boundIn _ _) (allBoundIn_imp (blocks7_boundIn _ _) (push7_boundIn _ _ _)))))))
  have hFFV : ∀ x' w' o' rx' bw' bo' z, z ∈ (F x' w' o' rx' bw' bo').freeVars →
      z ∈ x'.vars ∨ z ∈ w'.vars ∨ z ∈ o'.vars ∨ z ∈ rx'.vars ∨ z ∈ bw'.vars ∨ z ∈ bo'.vars :=
    fun _ _ _ _ _ _ z hz => by
      simp only [F, Form.freeVars, List.mem_append] at hz
      rcases hz with h | h | (h | h) | h | h | h | h | h
      · exact Or.inl (data7_freeVars _ z h)
      · exact Or.inr (Or.inl (isWord_freeVars _ z h))
      · exact Or.inr (Or.inl h)
      · simp [Term.vars] at h
      · rcases extendRev7_freeVars _ _ _ z h with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
      · rcases rev7_freeVars _ _ z h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
      · rcases blocks7_freeVars _ _ z h with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
      · rcases blocks7_freeVars _ _ z h with h' | h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))
      · rcases push7_freeVars _ _ _ z h with h' | h' | h'
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))
  have hFSub : ∀ x' w' o' rx' bw' bo' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F x' w' o' rx' bw' bo').subst v s =
      F (x'.subst v s) (w'.subst v s) (o'.subst v s) (rx'.subst v s) (bw'.subst v s) (bo'.subst v s) :=
    fun _ _ _ _ _ _ v hv s => by
      simp only [F, Form.subst, data7_subst _ v (by omega), isWord_subst _ v (by omega),
        extendRev7_subst _ _ _ v (by omega), rev7_subst _ _ v (by omega),
        blocks7_subst _ _ v (by omega), push7_subst_form _ _ _ v (by omega), Term.subst]
  have hAll : Prov Γ (F xs w out rxs bw bout) := strong_ind_fn5 F hFB hFFV hFSub (by
    refine impI (impI (impI (impI (impI (impI (impI ?_))))))
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (.all 712 (.all 713 (.all 714 (F (.var 709) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714)))))))
    let Δ0 := [Blocks7 (.var 711) (.var 714), Blocks7 (.var 710) (.var 713), Rev7 (.var 700) (.var 712),
      ExtendRev7 (.var 700) (.var 710) (.var 711), Form.neg (.eq (.var 710) .zero), IsWord (.var 710), Data7 (.var 700), IH]
    have hFr0 : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (rev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (extendRev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (freshInCtx_cons (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])))
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                  (freshInCtx_cons (data7_not_free (by simp [Term.vars]; omega))
                    (freshInCtx_cons (by intro hm; simp only [IH, Form.bAll, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                         rcases hm with ⟨(h | h) | ⟨⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
                                         · simp [Term.vars] at h; omega
                                         · simp [Term.vars] at h; omega
                                         · rcases hFFV _ _ _ _ _ _ u h with h' | h' | h' | h' | h' | h' <;> simp [Term.vars] at h' <;> omega) (freshInCtx_nil _))))))))
    have hGNF : ∀ u, u < 700 → u ∉ (Push7 (.var 712) (.var 713) (.var 714)).freeVars := fun u hu =>
      push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine data7_cases 600 (by decide) (tbv 700) (by simp [Term.vars]) (hFr0 600 (by omega)) (hGNF 600 (by omega))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) ?_ ?_ ?_
    · -- `xs = 0`: `rxs = 0`, `out = w`, `bout = bw`
      let Δn := Form.eq (.var 700) .zero :: Δ0
      have hEqO : Prov Δn (.eq (.var 711) (.var 710)) :=
        extendRev7_elim_nil (tbv 710) (tbv 711)
          (extendRev7_congr (to900v 700) (to900v 710) (to900v 711) (to900 tb0) (to900v 710) (to900v 711)
            assumeHead (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      have hEqRx : Prov Δn (.eq (.var 712) .zero) :=
        rev7_unique tb0 (tbv 712) tb0 nz7_nil
          (rev7_congr (to900v 700) (to900v 712) (to900 tb0) (to900v 712) assumeHead (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
          rev7_nil
      have hEqB : Prov Δn (.eq (.var 714) (.var 713)) :=
        blocks7_unique (tbv 710) (tbv 714) (tbv 713)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
          (blocks7_congr (to900v 711) (to900v 714) (to900v 710) (to900v 714) hEqO (eqRefl _) (weakHead assumeHead))
          (weakHead (weakHead assumeHead))
      exact push7_form_congr (to900 tb0) (to900v 713) (to900v 713) (to900v 712) (to900v 713) (to900v 714)
        (eqSymm hEqRx) (eqRefl _) (eqSymm hEqB) (push7_nil (tbv 713))
    · -- `xs = push7 dX 600`: split `w = consT 601 602`
      let Δx := Form.and (.eq (.var 700) (push7 dX (.var 600))) (Data7 (.var 600)) :: Δ0
      have hFrX : ∀ u, 601 ≤ u → u ≤ 604 → FreshInCtx u Δx := fun u h1 h2 =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (data7_not_free (by simp [Term.vars]; omega))) (hFr0 u (by omega))
      refine isWord_cases 601 602 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
        (hFrX 601 (by omega) (by omega)) (hFrX 602 (by omega) (by omega)) (hGNF 601 (by omega)) (hGNF 602 (by omega))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) ?_ ?_
      · exact botE (negE (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) assumeHead)
      · let Δx1 := Form.and (.eq (.var 710) (consT (.var 601) (.var 602))) (IsWord (.var 602)) :: Δx
        have hNz600 : Prov Δx1 (Nz7 (.var 600)) := data7_to_nz7 (tbv 600) (andER (weakHead assumeHead))
        have hExRt : Prov Δx1 (.ex 603 (Rev7 (.var 600) (.var 603))) := rev7_total 603 (by decide) (tbv 600) (by simp [Term.vars]) hNz600
        refine exE 603 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars])))
            (hFrX 603 (by omega) (by omega))) (hGNF 603 (by omega)) hExRt ?_
        let Δx2 := Rev7 (.var 600) (.var 603) :: Δx1
        have hNz603 : Prov Δx2 (Nz7 (.var 603)) := rev7_nz7 (tbv 600) (tbv 603) (weakHead hNz600) assumeHead
        have hExRxs : Prov Δx2 (.ex 604 (Push7 (.var 603) (push7 dX .zero) (.var 604))) :=
          push7_total 604 (by decide) (tbv 603) (termBelow_push7 dX tb0) ⟨by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩ hNz603
        refine exE 604 (freshInCtx_cons (rev7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars])))
              (hFrX 604 (by omega) (by omega)))) (hGNF 604 (by omega)) hExRxs ?_
        let Δx3 := Push7 (.var 603) (push7 dX .zero) (.var 604) :: Δx2
        have hRevX : Prov Δx3 (Rev7 (.var 700) (.var 604)) :=
          rev7_congr (to900 (termBelow_push7 dX (tbv 600))) (to900v 604) (to900v 700) (to900v 604)
            (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (eqRefl _)
            (rev7_cons_push7 (termBelow_num 800 dX) (tbv 600) (tbv 603) (tbv 604)
              (zero_lt_num (by decide)) (num_lt_radix (by decide)) (weakHead (weakHead hNz600)) (weakHead assumeHead) assumeHead)
        have hEq604 : Prov Δx3 (.eq (.var 604) (.var 712)) :=
          rev7_unique (tbv 700) (tbv 604) (tbv 712)
            (data7_to_nz7 (tbv 700) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
            hRevX (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        have hlt : Prov Δx3 (.lt (.var 600) (.var 700)) :=
          ltRwR (.var 600) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (tail_lt_push7 (d := dX) (by decide) (.var 600))
        have hIH : Prov Δx3 (F (.var 600) (consT (.succ (.var 601)) (.var 602)) (.var 711) (.var 603) (push7 dX (.var 713)) (.var 714)) :=
          inst_ball_fn5 F hFB hFFV (fun _ _ _ _ _ _ v hv s => hFSub _ _ _ _ _ _ v (by omega) s)
            (tbv 600) (termBelow_consT (termBelow_succ (tbv 601)) (tbv 602)) (tbv 711) (tbv 603) (termBelow_push7 dX (tbv 713)) (tbv 714)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))) hlt
        have hE' : Prov Δx3 (ExtendRev7 (.var 600) (consT (.succ (.var 601)) (.var 602)) (.var 711)) :=
          extendRev7_elim_cons_X (tbv 600) (tbv 601) (tbv 602) (tbv 711)
            (extendRev7_congr (to900v 700) (to900v 710) (to900v 711)
              (to900 (termBelow_push7 dX (tbv 600))) (to900 (termBelow_consT (tbv 601) (tbv 602))) (to900v 711)
              (andEL (weakHead (weakHead (weakHead assumeHead)))) (andEL (weakHead (weakHead assumeHead))) (eqRefl _)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        have hBw' : Prov Δx3 (Blocks7 (consT (.succ (.var 601)) (.var 602)) (push7 dX (.var 713))) :=
          blocks7_cons_succ (tbv 601) (tbv 602) (tbv 713)
            (blocks7_congr (to900v 710) (to900v 713) (to900 (termBelow_consT (tbv 601) (tbv 602))) (to900v 713)
              (andEL (weakHead (weakHead assumeHead))) (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        have hSub : Prov Δx3 (Push7 (.var 603) (push7 dX (.var 713)) (.var 714)) :=
          impE (impE (impE (impE (impE (impE (impE hIH (andER (weakHead (weakHead (weakHead assumeHead)))))
            (isWord_cons (termBelow_succ (tbv 601)) (tbv 602) (andER (weakHead (weakHead assumeHead)))))
            (cons_ne_zero _ _)) hE') (weakHead assumeHead)) hBw') (weakHead (weakHead (weakHead (weakHead assumeHead))))
        have hAssoc : Prov Δx3 (Push7 (.var 604) (.var 713) (.var 714)) :=
          push7_assoc (tbv 603) (termBelow_push7 dX tb0) (tbv 713) (tbv 604) (termBelow_push7 dX (tbv 713)) (tbv 714)
            (weakHead hNz603) assumeHead (push7_cons_num (by decide) (by decide) tb0 (tbv 713) (tbv 713) (push7_nil (tbv 713))) hSub
        exact push7_form_congr (to900v 604) (to900v 713) (to900v 714) (to900v 712) (to900v 713) (to900v 714)
          hEq604 (eqRefl _) (eqRefl _) hAssoc
    · -- `xs = push7 dP 600`
      let Δp := Form.and (.eq (.var 700) (push7 dP (.var 600))) (Data7 (.var 600)) :: Δ0
      have hFrP : ∀ u, 601 ≤ u → u ≤ 602 → FreshInCtx u Δp := fun u h1 h2 =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (data7_not_free (by simp [Term.vars]; omega))) (hFr0 u (by omega))
      have hNz600 : Prov Δp (Nz7 (.var 600)) := data7_to_nz7 (tbv 600) (andER assumeHead)
      have hExRt : Prov Δp (.ex 601 (Rev7 (.var 600) (.var 601))) := rev7_total 601 (by decide) (tbv 600) (by simp [Term.vars]) hNz600
      refine exE 601 (hFrP 601 (by omega) (by omega)) (hGNF 601 (by omega)) hExRt ?_
      let Δp1 := Rev7 (.var 600) (.var 601) :: Δp
      have hNz601 : Prov Δp1 (Nz7 (.var 601)) := rev7_nz7 (tbv 600) (tbv 601) (weakHead hNz600) assumeHead
      have hExRxs : Prov Δp1 (.ex 602 (Push7 (.var 601) (push7 dP .zero) (.var 602))) :=
        push7_total 602 (by decide) (tbv 601) (termBelow_push7 dP tb0) ⟨by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩ hNz601
      refine exE 602 (freshInCtx_cons (rev7_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFrP 602 (by omega) (by omega)))
        (hGNF 602 (by omega)) hExRxs ?_
      let Δp2 := Push7 (.var 601) (push7 dP .zero) (.var 602) :: Δp1
      have hRevP : Prov Δp2 (Rev7 (.var 700) (.var 602)) :=
        rev7_congr (to900 (termBelow_push7 dP (tbv 600))) (to900v 602) (to900v 700) (to900v 602)
          (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqRefl _)
          (rev7_cons_push7 (termBelow_num 800 dP) (tbv 600) (tbv 601) (tbv 602)
            (zero_lt_num (by decide)) (num_lt_radix (by decide)) (weakHead (weakHead hNz600)) (weakHead assumeHead) assumeHead)
      have hEq602 : Prov Δp2 (.eq (.var 602) (.var 712)) :=
        rev7_unique (tbv 700) (tbv 602) (tbv 712)
          (data7_to_nz7 (tbv 700) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
          hRevP (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      have hlt : Prov Δp2 (.lt (.var 600) (.var 700)) :=
        ltRwR (.var 600) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (tail_lt_push7 (d := dP) (by decide) (.var 600))
      have hIH : Prov Δp2 (F (.var 600) (consT .zero (.var 710)) (.var 711) (.var 601) (push7 dP (.var 713)) (.var 714)) :=
        inst_ball_fn5 F hFB hFFV (fun _ _ _ _ _ _ v hv s => hFSub _ _ _ _ _ _ v (by omega) s)
          (tbv 600) (termBelow_consT tb0 (tbv 710)) (tbv 711) (tbv 601) (termBelow_push7 dP (tbv 713)) (tbv 714)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))) hlt
      have hE' : Prov Δp2 (ExtendRev7 (.var 600) (consT .zero (.var 710)) (.var 711)) :=
        extendRev7_elim_cons_P (tbv 600) (tbv 710) (tbv 711)
          (extendRev7_congr (to900v 700) (to900v 710) (to900v 711) (to900 (termBelow_push7 dP (tbv 600))) (to900v 710) (to900v 711)
            (andEL (weakHead (weakHead assumeHead))) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      have hBw' : Prov Δp2 (Blocks7 (consT .zero (.var 710)) (push7 dP (.var 713))) :=
        blocks7_cons_zero (tbv 710) (tbv 713) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hSub : Prov Δp2 (Push7 (.var 601) (push7 dP (.var 713)) (.var 714)) :=
        impE (impE (impE (impE (impE (impE (impE hIH (andER (weakHead (weakHead assumeHead))))
          (isWord_cons tb0 (tbv 710) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
          (cons_ne_zero _ _)) hE') (weakHead assumeHead)) hBw') (weakHead (weakHead (weakHead assumeHead)))
      have hAssoc : Prov Δp2 (Push7 (.var 602) (.var 713) (.var 714)) :=
        push7_assoc (tbv 601) (termBelow_push7 dP tb0) (tbv 713) (tbv 602) (termBelow_push7 dP (tbv 713)) (tbv 714)
          (weakHead hNz601) assumeHead (push7_cons_num (by decide) (by decide) tb0 (tbv 713) (tbv 713) (push7_nil (tbv 713))) hSub
      exact push7_form_congr (to900v 602) (to900v 713) (to900v 714) (to900v 712) (to900v 713) (to900v 714)
        hEq602 (eqRefl _) (eqRefl _) hAssoc) hxs hw ho hrxs hbw hbout
  exact impE (impE (impE (impE (impE (impE (impE hAll hD) hW) hne) hE) hR) hBw) hBo

theorem extendRev7_retains {Γ : List Form} {xs w tail wt ew ewt : Term}
    (hxs : TermBelow 800 xs) (hw : TermBelow 800 w) (ht : TermBelow 800 tail)
    (hwt : TermBelow 800 wt) (hew : TermBelow 800 ew) (hewt : TermBelow 800 ewt)
    (hD : Prov Γ (Data7 xs)) (hW : Prov Γ (IsWord w)) (hne : Prov Γ (.neg (.eq w .zero)))
    (hApp1 : Prov Γ (App w tail wt)) (hE : Prov Γ (ExtendRev7 xs w ew)) (hApp2 : Prov Γ (App ew tail ewt)) :
    Prov Γ (ExtendRev7 xs wt ewt) := by
  let F (x' w' t' wt' ew' ewt' : Term) : Form :=
    .imp (Data7 x') (.imp (IsWord w') (.imp (.neg (.eq w' .zero))
      (.imp (App w' t' wt') (.imp (ExtendRev7 x' w' ew') (.imp (App ew' t' ewt') (ExtendRev7 x' wt' ewt'))))))
  have hFB : ∀ x' w' t' wt' ew' ewt', AllBoundIn 800 906 (F x' w' t' wt' ew' ewt') := fun _ _ _ _ _ _ =>
    allBoundIn_imp (data7_boundIn _) (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (extendRev7_boundIn _ _ _) (allBoundIn_imp (app_boundIn _ _ _) (extendRev7_boundIn _ _ _))))))
  have hFFV : ∀ x' w' t' wt' ew' ewt' z, z ∈ (F x' w' t' wt' ew' ewt').freeVars →
      z ∈ x'.vars ∨ z ∈ w'.vars ∨ z ∈ t'.vars ∨ z ∈ wt'.vars ∨ z ∈ ew'.vars ∨ z ∈ ewt'.vars :=
    fun _ _ _ _ _ _ z hz => by
      simp only [F, Form.freeVars, List.mem_append] at hz
      rcases hz with h | h | (h | h) | h | h | h | h
      · exact Or.inl (data7_freeVars _ z h)
      · exact Or.inr (Or.inl (isWord_freeVars _ z h))
      · exact Or.inr (Or.inl h)
      · simp [Term.vars] at h
      · rcases app_freeVars _ _ _ z h with h' | h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
      · rcases extendRev7_freeVars _ _ _ z h with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
      · rcases app_freeVars _ _ _ z h with h' | h' | h'
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))
      · rcases extendRev7_freeVars _ _ _ z h with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))
  have hFSub : ∀ x' w' t' wt' ew' ewt' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F x' w' t' wt' ew' ewt').subst v s =
      F (x'.subst v s) (w'.subst v s) (t'.subst v s) (wt'.subst v s) (ew'.subst v s) (ewt'.subst v s) :=
    fun _ _ _ _ _ _ v hv s => by
      simp only [F, Form.subst, data7_subst _ v (by omega), isWord_subst _ v (by omega),
        app_subst _ _ _ v (by omega), extendRev7_subst _ _ _ v (by omega), Term.subst]
  have hAll : Prov Γ (F xs w tail wt ew ewt) := strong_ind_fn5 F hFB hFFV hFSub (by
    refine impI (impI (impI (impI (impI (impI ?_)))))
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (.all 712 (.all 713 (.all 714 (F (.var 709) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714)))))))
    let Δ0 := [App (.var 713) (.var 711) (.var 714), ExtendRev7 (.var 700) (.var 710) (.var 713),
      App (.var 710) (.var 711) (.var 712), Form.neg (.eq (.var 710) .zero), IsWord (.var 710), Data7 (.var 700), IH]
    have hFr0 : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (extendRev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                (freshInCtx_cons (data7_not_free (by simp [Term.vars]; omega))
                  (freshInCtx_cons (by intro hm; simp only [IH, Form.bAll, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                       rcases hm with ⟨(h | h) | ⟨⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
                                       · simp [Term.vars] at h; omega
                                       · simp [Term.vars] at h; omega
                                       · rcases hFFV _ _ _ _ _ _ u h with h' | h' | h' | h' | h' | h' <;> simp [Term.vars] at h' <;> omega) (freshInCtx_nil _)))))))
    have hGNF : ∀ u, u < 700 → u ∉ (ExtendRev7 (.var 700) (.var 712) (.var 714)).freeVars := fun u hu =>
      extendRev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine data7_cases 600 (by decide) (tbv 700) (by simp [Term.vars]) (hFr0 600 (by omega)) (hGNF 600 (by omega))
      (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) ?_ ?_ ?_
    · let Δn := Form.eq (.var 700) .zero :: Δ0
      have hEqEw : Prov Δn (.eq (.var 713) (.var 710)) :=
        extendRev7_elim_nil (tbv 710) (tbv 713)
          (extendRev7_congr (to900v 700) (to900v 710) (to900v 713) (to900 tb0) (to900v 710) (to900v 713)
            assumeHead (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead)))
      have hEqEwt : Prov Δn (.eq (.var 714) (.var 712)) :=
        app_unique (tbv 710) (tbv 711) (tbv 714) (tbv 712)
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
          (app_congr (to900v 713) (to900v 711) (to900v 714) (to900v 710) (to900v 711) (to900v 714)
            hEqEw (eqRefl _) (eqRefl _) (weakHead assumeHead))
          (weakHead (weakHead (weakHead assumeHead)))
      exact extendRev7_congr (to900 tb0) (to900v 712) (to900v 712) (to900v 700) (to900v 712) (to900v 714)
        (eqSymm assumeHead) (eqRefl _) (eqSymm hEqEwt) (extendRev7_nil (tbv 712))
    · let Δx := Form.and (.eq (.var 700) (push7 dX (.var 600))) (Data7 (.var 600)) :: Δ0
      have hFrX : ∀ u, 601 ≤ u → u ≤ 603 → FreshInCtx u Δx := fun u h1 h2 =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (data7_not_free (by simp [Term.vars]; omega))) (hFr0 u (by omega))
      refine isWord_cases 601 602 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
        (hFrX 601 (by omega) (by omega)) (hFrX 602 (by omega) (by omega)) (hGNF 601 (by omega)) (hGNF 602 (by omega))
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) ?_ ?_
      · exact botE (negE (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) assumeHead)
      · let Δx1 := Form.and (.eq (.var 710) (consT (.var 601) (.var 602))) (IsWord (.var 602)) :: Δx
        have hEA : Prov Δx1 (.ex 603 (.and (.eq (.var 712) (consT (.var 601) (.var 603))) (App (.var 602) (.var 711) (.var 603)))) :=
          app_elim_cons 603 (by decide) (tbv 601) (tbv 602) (tbv 711) (tbv 712)
            (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
            (app_congr (to900v 710) (to900v 711) (to900v 712) (to900 (termBelow_consT (tbv 601) (tbv 602))) (to900v 711) (to900v 712)
              (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        refine exE 603 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars])))
            (hFrX 603 (by omega) (by omega))) (hGNF 603 (by omega)) hEA ?_
        let Δx2 := Form.and (.eq (.var 712) (consT (.var 601) (.var 603))) (App (.var 602) (.var 711) (.var 603)) :: Δx1
        have hlt : Prov Δx2 (.lt (.var 600) (.var 700)) :=
          ltRwR (.var 600) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (tail_lt_push7 (d := dX) (by decide) (.var 600))
        have hIH : Prov Δx2 (F (.var 600) (consT (.succ (.var 601)) (.var 602)) (.var 711) (consT (.succ (.var 601)) (.var 603)) (.var 713) (.var 714)) :=
          inst_ball_fn5 F hFB hFFV (fun _ _ _ _ _ _ v hv s => hFSub _ _ _ _ _ _ v (by omega) s)
            (tbv 600) (termBelow_consT (termBelow_succ (tbv 601)) (tbv 602)) (tbv 711)
            (termBelow_consT (termBelow_succ (tbv 601)) (tbv 603)) (tbv 713) (tbv 714)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))) hlt
        have hE' : Prov Δx2 (ExtendRev7 (.var 600) (consT (.succ (.var 601)) (.var 602)) (.var 713)) :=
          extendRev7_elim_cons_X (tbv 600) (tbv 601) (tbv 602) (tbv 713)
            (extendRev7_congr (to900v 700) (to900v 710) (to900v 713)
              (to900 (termBelow_push7 dX (tbv 600))) (to900 (termBelow_consT (tbv 601) (tbv 602))) (to900v 713)
              (andEL (weakHead (weakHead assumeHead))) (andEL (weakHead assumeHead)) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        have hSub : Prov Δx2 (ExtendRev7 (.var 600) (consT (.succ (.var 601)) (.var 603)) (.var 714)) :=
          impE (impE (impE (impE (impE (impE hIH (andER (weakHead (weakHead assumeHead))))
            (isWord_cons (termBelow_succ (tbv 601)) (tbv 602) (andER (weakHead assumeHead))))
            (cons_ne_zero _ _))
            (app_cons (termBelow_succ (tbv 601)) (tbv 602) (tbv 711) (tbv 603) (andER assumeHead)))
            hE') (weakHead (weakHead (weakHead assumeHead)))
        exact extendRev7_congr (to900 (termBelow_push7 dX (tbv 600)))
          (to900 (termBelow_consT (tbv 601) (tbv 603))) (to900v 714) (to900v 700) (to900v 712) (to900v 714)
          (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqSymm (andEL assumeHead)) (eqRefl _)
          (extendRev7_cons_X (tbv 600) (tbv 601) (tbv 603) (tbv 714) hSub)
    · let Δp := Form.and (.eq (.var 700) (push7 dP (.var 600))) (Data7 (.var 600)) :: Δ0
      have hlt : Prov Δp (.lt (.var 600) (.var 700)) :=
        ltRwR (.var 600) (eqSymm (andEL assumeHead)) (tail_lt_push7 (d := dP) (by decide) (.var 600))
      have hIH : Prov Δp (F (.var 600) (consT .zero (.var 710)) (.var 711) (consT .zero (.var 712)) (.var 713) (.var 714)) :=
        inst_ball_fn5 F hFB hFFV (fun _ _ _ _ _ _ v hv s => hFSub _ _ _ _ _ _ v (by omega) s)
          (tbv 600) (termBelow_consT tb0 (tbv 710)) (tbv 711) (termBelow_consT tb0 (tbv 712)) (tbv 713) (tbv 714)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) hlt
      have hE' : Prov Δp (ExtendRev7 (.var 600) (consT .zero (.var 710)) (.var 713)) :=
        extendRev7_elim_cons_P (tbv 600) (tbv 710) (tbv 713)
          (extendRev7_congr (to900v 700) (to900v 710) (to900v 713) (to900 (termBelow_push7 dP (tbv 600))) (to900v 710) (to900v 713)
            (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead)))
      have hSub : Prov Δp (ExtendRev7 (.var 600) (consT .zero (.var 712)) (.var 714)) :=
        impE (impE (impE (impE (impE (impE hIH (andER assumeHead))
          (isWord_cons tb0 (tbv 710) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          (cons_ne_zero _ _))
          (app_cons tb0 (tbv 710) (tbv 711) (tbv 712) (weakHead (weakHead (weakHead assumeHead)))))
          hE') (weakHead assumeHead)
      exact extendRev7_congr (to900 (termBelow_push7 dP (tbv 600))) (to900v 712) (to900v 714) (to900v 700) (to900v 712) (to900v 714)
        (eqSymm (andEL assumeHead)) (eqRefl _) (eqRefl _) (extendRev7_cons_P (tbv 600) (tbv 712) (tbv 714) hSub)) hxs hw ht hwt hew hewt
  exact impE (impE (impE (impE (impE (impE hAll hD) hW) hne) hApp1) hE) hApp2

/-! ## 2. `ClipClaim` and `clipping_cycle` -/

/-- Witness bundle for the clipping-cycle theorem:
    given `(j, B0, cur, old, k)`, witnesses `(bB, bCur, tq, stream, tk, ext, rExt, rOld, tsc)`
    such that `stream = Blocks7 cur ++ Tile7 (Blocks7 B0) k`, `tk = Take7 j stream`,
    `ext = ExtendRev7 tk (0 :: old)`, and `Rev ext = Rev old ++ TruncStreamCycle B0 cur j`. -/
def clipBody (j B0 cur old k bB bCur tq stream tk ext rExt rOld tsc : Term) : Form :=
  .and (Blocks7 B0 bB)
  (.and (Blocks7 cur bCur)
  (.and (Tile7 bB k tq)
  (.and (Push7 bCur tq stream)
  (.and (Take7 j stream tk)
  (.and (ExtendRev7 tk (consT .zero old) ext)
  (.and (Rev ext rExt)
  (.and (Rev old rOld)
  (.and (TruncStreamCycle B0 cur j tsc)
        (App rOld tsc rExt)))))))))

def ClipClaim (j B0 cur old k : Term) : Form :=
  .ex 820 (.ex 821 (.ex 822 (.ex 823 (.ex 824 (.ex 825 (.ex 826 (.ex 827 (.ex 828
    (clipBody j B0 cur old k (.var 820) (.var 821) (.var 822) (.var 823)
      (.var 824) (.var 825) (.var 826) (.var 827) (.var 828))))))))))

theorem clipBody_boundIn (j B0 cur old k bB bCur tq stream tk ext rExt rOld tsc : Term) :
    AllBoundIn 800 906 (clipBody j B0 cur old k bB bCur tq stream tk ext rExt rOld tsc) :=
  allBoundIn_and (blocks7_boundIn _ _)
  (allBoundIn_and (blocks7_boundIn _ _)
  (allBoundIn_and (tile7_boundIn _ _ _)
  (allBoundIn_and (push7_boundIn _ _ _)
  (allBoundIn_and (take7_boundIn _ _ _)
  (allBoundIn_and (extendRev7_boundIn _ _ _)
  (allBoundIn_and (rev_boundIn _ _)
  (allBoundIn_and (rev_boundIn _ _)
  (allBoundIn_and (tsc_boundIn _ _ _ _)
                  (app_boundIn _ _ _)))))))))

theorem clipBody_subst (j B0 cur old k bB bCur tq stream tk ext rExt rOld tsc : Term)
    (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (clipBody j B0 cur old k bB bCur tq stream tk ext rExt rOld tsc).subst v s =
      clipBody (j.subst v s) (B0.subst v s) (cur.subst v s) (old.subst v s) (k.subst v s)
        (bB.subst v s) (bCur.subst v s) (tq.subst v s) (stream.subst v s) (tk.subst v s)
        (ext.subst v s) (rExt.subst v s) (rOld.subst v s) (tsc.subst v s) := by
  simp only [clipBody, Form.and, Form.subst, consT_subst, Term.subst,
    blocks7_subst _ _ v hv, tile7_subst _ _ _ v hv, push7_subst_form _ _ _ v hv,
    take7_subst _ _ _ v hv, extendRev7_subst _ _ _ v hv, rev_subst _ _ v hv,
    tsc_subst _ _ _ _ v hv, app_subst _ _ _ v hv]

theorem clipClaim_boundIn (j B0 cur old k : Term) : AllBoundIn 800 906 (ClipClaim j B0 cur old k) := by
  unfold ClipClaim
  repeat' apply allBoundIn_ex (by omega) (by omega)
  exact clipBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem clipClaim_freeVars (j B0 cur old k : Term) (u : Nat)
    (h : u ∈ (ClipClaim j B0 cur old k).freeVars) :
    u ∈ j.vars ∨ u ∈ B0.vars ∨ u ∈ cur.vars ∨ u ∈ old.vars ∨ u ∈ k.vars := by
  unfold ClipClaim clipBody at h
  simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hB, h28⟩, h27⟩, h26⟩, h25⟩, h24⟩, h23⟩, h22⟩, h21⟩, h20⟩
  rcases hB with h | h | h | h | h | h | h | h | h | h
  · rcases blocks7_freeVars _ _ u h with h' | h'
    · exact Or.inr (Or.inl h')
    · simp [Term.vars] at h'; omega
  · rcases blocks7_freeVars _ _ u h with h' | h'
    · exact Or.inr (Or.inr (Or.inl h'))
    · simp [Term.vars] at h'; omega
  · rcases tile7_freeVars _ _ _ u h with h' | h' | h'
    · simp [Term.vars] at h'; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
    · simp [Term.vars] at h'; omega
  · rcases push7_freeVars _ _ _ u h with h' | h' | h' <;> simp [Term.vars] at h' <;> omega
  · rcases take7_freeVars _ _ _ u h with h' | h' | h'
    · exact Or.inl h'
    · simp [Term.vars] at h'; omega
    · simp [Term.vars] at h'; omega
  · rcases extendRev7_freeVars _ _ _ u h with h' | h' | h'
    · simp [Term.vars] at h'; omega
    · rcases mem_consT_vars h' with h1 | h2
      · simp [Term.vars] at h1
      · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
    · simp [Term.vars] at h'; omega
  · rcases rev_freeVars _ _ u h with h' | h' <;> simp [Term.vars] at h' <;> omega
  · rcases rev_freeVars _ _ u h with h' | h'
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · simp [Term.vars] at h'; omega
  · rcases tsc_freeVars _ _ _ _ u h with h' | h' | h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inl h'
    · simp [Term.vars] at h'; omega
  · rcases app_freeVars _ _ _ u h with h' | h' | h' <;> simp [Term.vars] at h' <;> omega

theorem clipClaim_not_free {j B0 cur old k : Term} {u : Nat}
    (h1 : u ∉ j.vars) (h2 : u ∉ B0.vars) (h3 : u ∉ cur.vars) (h4 : u ∉ old.vars) (h5 : u ∉ k.vars) :
    u ∉ (ClipClaim j B0 cur old k).freeVars := fun hm => by
  rcases clipClaim_freeVars j B0 cur old k u hm with h | h | h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h
  · exact h5 h

theorem clipClaim_subst (j B0 cur old k : Term) (v : Nat) (hv : v < 800 ∨ 906 ≤ v) (s : Term) :
    (ClipClaim j B0 cur old k).subst v s =
      ClipClaim (j.subst v s) (B0.subst v s) (cur.subst v s) (old.subst v s) (k.subst v s) := by
  have hv' : v < 900 ∨ 906 ≤ v := by omega
  have hne : ∀ u, 820 ≤ u → u ≤ 828 → u ≠ v := fun u h1 h2 => by omega
  unfold ClipClaim
  simp only [Form.ex, Form.subst,
    hne 820 (by omega) (by omega), hne 821 (by omega) (by omega), hne 822 (by omega) (by omega),
    hne 823 (by omega) (by omega), hne 824 (by omega) (by omega), hne 825 (by omega) (by omega),
    hne 826 (by omega) (by omega), hne 827 (by omega) (by omega), hne 828 (by omega) (by omega), ↓reduceIte,
    clipBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ v hv', Term.subst]

theorem clipClaim_intro {Γ : List Form}
    {j B0 cur old k bB bCur tq stream tk ext rExt rOld tsc : Term}
    (hj : TermBelow 800 j) (hB0 : TermBelow 800 B0) (hcur : TermBelow 800 cur)
    (hold : TermBelow 800 old) (hk : TermBelow 800 k)
    (hbB : TermBelow 800 bB) (hbCur : TermBelow 800 bCur) (htq : TermBelow 800 tq)
    (hstr : TermBelow 800 stream) (htk : TermBelow 800 tk) (hext : TermBelow 800 ext)
    (hrExt : TermBelow 800 rExt) (hrOld : TermBelow 800 rOld) (htsc : TermBelow 800 tsc)
    (hBody : Prov Γ (clipBody j B0 cur old k bB bCur tq stream tk ext rExt rOld tsc)) :
    Prov Γ (ClipClaim j B0 cur old k) := by
  have hNF : ∀ {t : Term} (v : Nat) (s : Term) (ht : TermBelow 800 t) (hv : 800 ≤ v), t.subst v s = t :=
    fun v s ht hv => term_subst_of_not_free _ v s (termBelow_not_mem ht hv)
  unfold ClipClaim
  refine exI_below 820 bB _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (clipBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _))))))))) hbB ?_
  simp only [Form.ex, Form.subst, show (821 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 820 by decide,
    show (823 : Nat) ≠ 820 by decide, show (824 : Nat) ≠ 820 by decide, show (825 : Nat) ≠ 820 by decide,
    show (826 : Nat) ≠ 820 by decide, show (827 : Nat) ≠ 820 by decide, show (828 : Nat) ≠ 820 by decide, ↓reduceIte,
    clipBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ 820 (Or.inl (by decide)), Term.subst,
    hNF 820 bB hj (by omega), hNF 820 bB hB0 (by omega), hNF 820 bB hcur (by omega), hNF 820 bB hold (by omega), hNF 820 bB hk (by omega)]
  refine exI_below 821 bCur _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (clipBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _)))))))) hbCur ?_
  simp only [Form.subst, show (822 : Nat) ≠ 821 by decide, show (823 : Nat) ≠ 821 by decide,
    show (824 : Nat) ≠ 821 by decide, show (825 : Nat) ≠ 821 by decide, show (826 : Nat) ≠ 821 by decide,
    show (827 : Nat) ≠ 821 by decide, show (828 : Nat) ≠ 821 by decide, ↓reduceIte,
    clipBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ 821 (Or.inl (by decide)), Term.subst,
    hNF 821 bCur hj (by omega), hNF 821 bCur hB0 (by omega), hNF 821 bCur hcur (by omega), hNF 821 bCur hold (by omega),
    hNF 821 bCur hk (by omega), hNF 821 bCur hbB (by omega)]
  refine exI_below 822 tq _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (clipBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _))))))) htq ?_
  simp only [Form.subst, show (823 : Nat) ≠ 822 by decide, show (824 : Nat) ≠ 822 by decide,
    show (825 : Nat) ≠ 822 by decide, show (826 : Nat) ≠ 822 by decide, show (827 : Nat) ≠ 822 by decide,
    show (828 : Nat) ≠ 822 by decide, ↓reduceIte,
    clipBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ 822 (Or.inl (by decide)), Term.subst,
    hNF 822 tq hj (by omega), hNF 822 tq hB0 (by omega), hNF 822 tq hcur (by omega), hNF 822 tq hold (by omega),
    hNF 822 tq hk (by omega), hNF 822 tq hbB (by omega), hNF 822 tq hbCur (by omega)]
  refine exI_below 823 stream _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (clipBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _)))))) hstr ?_
  simp only [Form.subst, show (824 : Nat) ≠ 823 by decide, show (825 : Nat) ≠ 823 by decide,
    show (826 : Nat) ≠ 823 by decide, show (827 : Nat) ≠ 823 by decide, show (828 : Nat) ≠ 823 by decide, ↓reduceIte,
    clipBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ 823 (Or.inl (by decide)), Term.subst,
    hNF 823 stream hj (by omega), hNF 823 stream hB0 (by omega), hNF 823 stream hcur (by omega), hNF 823 stream hold (by omega),
    hNF 823 stream hk (by omega), hNF 823 stream hbB (by omega), hNF 823 stream hbCur (by omega), hNF 823 stream htq (by omega)]
  refine exI_below 824 tk _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (clipBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _))))) htk ?_
  simp only [Form.subst, show (825 : Nat) ≠ 824 by decide, show (826 : Nat) ≠ 824 by decide,
    show (827 : Nat) ≠ 824 by decide, show (828 : Nat) ≠ 824 by decide, ↓reduceIte,
    clipBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ 824 (Or.inl (by decide)), Term.subst,
    hNF 824 tk hj (by omega), hNF 824 tk hB0 (by omega), hNF 824 tk hcur (by omega), hNF 824 tk hold (by omega),
    hNF 824 tk hk (by omega), hNF 824 tk hbB (by omega), hNF 824 tk hbCur (by omega), hNF 824 tk htq (by omega), hNF 824 tk hstr (by omega)]
  refine exI_below 825 ext _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (clipBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _)))) hext ?_
  simp only [Form.subst, show (826 : Nat) ≠ 825 by decide, show (827 : Nat) ≠ 825 by decide,
    show (828 : Nat) ≠ 825 by decide, ↓reduceIte,
    clipBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ 825 (Or.inl (by decide)), Term.subst,
    hNF 825 ext hj (by omega), hNF 825 ext hB0 (by omega), hNF 825 ext hcur (by omega), hNF 825 ext hold (by omega),
    hNF 825 ext hk (by omega), hNF 825 ext hbB (by omega), hNF 825 ext hbCur (by omega), hNF 825 ext htq (by omega),
    hNF 825 ext hstr (by omega), hNF 825 ext htk (by omega)]
  refine exI_below 826 rExt _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (clipBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _))) hrExt ?_
  simp only [Form.subst, show (827 : Nat) ≠ 826 by decide, show (828 : Nat) ≠ 826 by decide, ↓reduceIte,
    clipBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ 826 (Or.inl (by decide)), Term.subst,
    hNF 826 rExt hj (by omega), hNF 826 rExt hB0 (by omega), hNF 826 rExt hcur (by omega), hNF 826 rExt hold (by omega),
    hNF 826 rExt hk (by omega), hNF 826 rExt hbB (by omega), hNF 826 rExt hbCur (by omega), hNF 826 rExt htq (by omega),
    hNF 826 rExt hstr (by omega), hNF 826 rExt htk (by omega), hNF 826 rExt hext (by omega)]
  refine exI_below 827 rOld _ (allBoundIn_ex (by omega) (by omega) (clipBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _)) hrOld ?_
  simp only [Form.subst, show (828 : Nat) ≠ 827 by decide, ↓reduceIte,
    clipBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ 827 (Or.inl (by decide)), Term.subst,
    hNF 827 rOld hj (by omega), hNF 827 rOld hB0 (by omega), hNF 827 rOld hcur (by omega), hNF 827 rOld hold (by omega),
    hNF 827 rOld hk (by omega), hNF 827 rOld hbB (by omega), hNF 827 rOld hbCur (by omega), hNF 827 rOld htq (by omega),
    hNF 827 rOld hstr (by omega), hNF 827 rOld htk (by omega), hNF 827 rOld hext (by omega), hNF 827 rOld hrExt (by omega)]
  refine exI_below 828 tsc _ (clipBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _) htsc ?_
  simp only [clipBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ 828 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    hNF 828 tsc hj (by omega), hNF 828 tsc hB0 (by omega), hNF 828 tsc hcur (by omega), hNF 828 tsc hold (by omega),
    hNF 828 tsc hk (by omega), hNF 828 tsc hbB (by omega), hNF 828 tsc hbCur (by omega), hNF 828 tsc htq (by omega),
    hNF 828 tsc hstr (by omega), hNF 828 tsc htk (by omega), hNF 828 tsc hext (by omega), hNF 828 tsc hrExt (by omega),
    hNF 828 tsc hrOld (by omega)]
  exact hBody

theorem clipClaim_elim {Γ : List Form} (base : Nat) {j B0 cur old k : Term} {G : Form}
    (hbase : base + 8 < 800)
    (hj : TermBelow 800 j) (hB0 : TermBelow 800 B0) (hcur : TermBelow 800 cur)
    (hold : TermBelow 800 old) (hk : TermBelow 800 k)
    (hNFt : ∀ i < 9, base + i ∉ j.vars ∧ base + i ∉ B0.vars ∧ base + i ∉ cur.vars ∧ base + i ∉ old.vars ∧ base + i ∉ k.vars)
    (hFrΓ : ∀ i < 9, FreshInCtx (base + i) Γ)
    (hFrG : ∀ i < 9, base + i ∉ G.freeVars)
    (hC : Prov Γ (ClipClaim j B0 cur old k))
    (hBody : Prov (clipBody j B0 cur old k
      (.var (base + 0)) (.var (base + 1)) (.var (base + 2)) (.var (base + 3))
      (.var (base + 4)) (.var (base + 5)) (.var (base + 6)) (.var (base + 7))
      (.var (base + 8)) :: Γ) G) :
    Prov Γ G := by
  have hRename : Prov [] (.imp (ClipClaim j B0 cur old k)
      (.ex (base + 0) (.ex (base + 1) (.ex (base + 2) (.ex (base + 3) (.ex (base + 4)
        (.ex (base + 5) (.ex (base + 6) (.ex (base + 7) (.ex (base + 8)
          (clipBody j B0 cur old k (.var (base + 0)) (.var (base + 1)) (.var (base + 2)) (.var (base + 3))
            (.var (base + 4)) (.var (base + 5)) (.var (base + 6)) (.var (base + 7)) (.var (base + 8))))))))))))) := by
    let B := clipBody j B0 cur old k (.var 820) (.var 821) (.var 822) (.var 823)
      (.var 824) (.var 825) (.var 826) (.var 827) (.var 828)
    let tgt := Form.ex (base + 0) (.ex (base + 1) (.ex (base + 2) (.ex (base + 3) (.ex (base + 4)
      (.ex (base + 5) (.ex (base + 6) (.ex (base + 7) (.ex (base + 8)
        (clipBody j B0 cur old k (.var (base + 0)) (.var (base + 1)) (.var (base + 2)) (.var (base + 3))
          (.var (base + 4)) (.var (base + 5)) (.var (base + 6)) (.var (base + 7)) (.var (base + 8)))))))))))
    have hB_nf : ∀ u, (u < 800 → (u ∉ j.vars ∧ u ∉ B0.vars ∧ u ∉ cur.vars ∧ u ∉ old.vars ∧ u ∉ k.vars)) →
        (820 ≤ u ∧ u ≤ 828 → False) → u ∉ B.freeVars := fun u hlow hhi => by
      intro hm
      have h1 : u ∉ j.vars := by by_cases hlt : u < 800; exact (hlow hlt).1; exact termBelow_not_mem hj (by omega)
      have h2 : u ∉ B0.vars := by by_cases hlt : u < 800; exact (hlow hlt).2.1; exact termBelow_not_mem hB0 (by omega)
      have h3 : u ∉ cur.vars := by by_cases hlt : u < 800; exact (hlow hlt).2.2.1; exact termBelow_not_mem hcur (by omega)
      have h4 : u ∉ old.vars := by by_cases hlt : u < 800; exact (hlow hlt).2.2.2.1; exact termBelow_not_mem hold (by omega)
      have h5 : u ∉ k.vars := by by_cases hlt : u < 800; exact (hlow hlt).2.2.2.2; exact termBelow_not_mem hk (by omega)
      simp only [B, clipBody, Form.and, Form.freeVars, List.mem_append] at hm
      rcases hm with h | h | h | h | h | h | h | h | h | h
      · rcases blocks7_freeVars _ _ u h with h' | h'; exact h2 h'; simp [Term.vars] at h'; exact hhi (by omega)
      · rcases blocks7_freeVars _ _ u h with h' | h'; exact h3 h'; simp [Term.vars] at h'; exact hhi (by omega)
      · rcases tile7_freeVars _ _ _ u h with h' | h' | h'
        · simp [Term.vars] at h'; exact hhi (by omega)
        · exact h5 h'
        · simp [Term.vars] at h'; exact hhi (by omega)
      · rcases push7_freeVars _ _ _ u h with h' | h' | h' <;> simp [Term.vars] at h' <;> exact hhi (by omega)
      · rcases take7_freeVars _ _ _ u h with h' | h' | h'
        · exact h1 h'
        · simp [Term.vars] at h'; exact hhi (by omega)
        · simp [Term.vars] at h'; exact hhi (by omega)
      · rcases extendRev7_freeVars _ _ _ u h with h' | h' | h'
        · simp [Term.vars] at h'; exact hhi (by omega)
        · rcases mem_consT_vars h' with h' | h'; simp [Term.vars] at h'; exact h4 h'
        · simp [Term.vars] at h'; exact hhi (by omega)
      · rcases rev_freeVars _ _ u h with h' | h' <;> simp [Term.vars] at h' <;> exact hhi (by omega)
      · rcases rev_freeVars _ _ u h with h' | h'
        · exact h4 h'
        · simp [Term.vars] at h'; exact hhi (by omega)
      · rcases tsc_freeVars _ _ _ _ u h with h' | h' | h' | h'
        · exact h2 h'
        · exact h3 h'
        · exact h1 h'
        · simp [Term.vars] at h'; exact hhi (by omega)
      · rcases app_freeVars _ _ _ u h with h' | h' | h' <;> simp [Term.vars] at h' <;> exact hhi (by omega)
    have hTgt_hi : ∀ u, 820 ≤ u → u ≤ 828 → u ∉ tgt.freeVars := fun u h1 h2 => by
      intro hm
      simp only [tgt, Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
      rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      simp only [clipBody, Form.and, Form.freeVars, List.mem_append] at hb
      rcases hb with h | h | h | h | h | h | h | h | h | h
      · rcases blocks7_freeVars _ _ u h with h' | h'
        · exact termBelow_not_mem hB0 (by omega) h'
        · simp [Term.vars] at h'; omega
      · rcases blocks7_freeVars _ _ u h with h' | h'
        · exact termBelow_not_mem hcur (by omega) h'
        · simp [Term.vars] at h'; omega
      · rcases tile7_freeVars _ _ _ u h with h' | h' | h'
        · simp [Term.vars] at h'; omega
        · exact termBelow_not_mem hk (by omega) h'
        · simp [Term.vars] at h'; omega
      · rcases push7_freeVars _ _ _ u h with h' | h' | h' <;> simp [Term.vars] at h' <;> omega
      · rcases take7_freeVars _ _ _ u h with h' | h' | h'
        · exact termBelow_not_mem hj (by omega) h'
        · simp [Term.vars] at h'; omega
        · simp [Term.vars] at h'; omega
      · rcases extendRev7_freeVars _ _ _ u h with h' | h' | h'
        · simp [Term.vars] at h'; omega
        · rcases mem_consT_vars h' with h' | h'
          · simp [Term.vars] at h'
          · exact termBelow_not_mem hold (by omega) h'
        · simp [Term.vars] at h'; omega
      · rcases rev_freeVars _ _ u h with h' | h' <;> simp [Term.vars] at h' <;> omega
      · rcases rev_freeVars _ _ u h with h' | h'
        · exact termBelow_not_mem hold (by omega) h'
        · simp [Term.vars] at h'; omega
      · rcases tsc_freeVars _ _ _ _ u h with h' | h' | h' | h'
        · exact termBelow_not_mem hB0 (by omega) h'
        · exact termBelow_not_mem hcur (by omega) h'
        · exact termBelow_not_mem hj (by omega) h'
        · simp [Term.vars] at h'; omega
      · rcases app_freeVars _ _ _ u h with h' | h' | h' <;> simp [Term.vars] at h' <;> omega
    have hFrHi : ∀ u, 820 ≤ u → u ≤ 828 → FreshInCtx u [ClipClaim j B0 cur old k] := fun u h1 h2 =>
      freshInCtx_cons (clipClaim_not_free (termBelow_not_mem hj (by omega)) (termBelow_not_mem hB0 (by omega))
        (termBelow_not_mem hcur (by omega)) (termBelow_not_mem hold (by omega)) (termBelow_not_mem hk (by omega))) (freshInCtx_nil _)
    refine impI ?_
    refine exE 820 (hFrHi 820 (by omega) (by omega)) (hTgt_hi 820 (by omega) (by omega)) assumeHead ?_
    refine exE 821 (freshInCtx_cons (not_mem_freeVars_ex_self 821 _) (hFrHi 821 (by omega) (by omega))) (hTgt_hi 821 (by omega) (by omega)) assumeHead ?_
    refine exE 822 (freshInCtx_cons (not_mem_freeVars_ex_self 822 _) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 822 _))) (hFrHi 822 (by omega) (by omega)))) (hTgt_hi 822 (by omega) (by omega)) assumeHead ?_
    refine exE 823 (freshInCtx_cons (not_mem_freeVars_ex_self 823 _) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 823 _))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 823 _))))) (hFrHi 823 (by omega) (by omega))))) (hTgt_hi 823 (by omega) (by omega)) assumeHead ?_
    refine exE 824 (freshInCtx_cons (not_mem_freeVars_ex_self 824 _) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 824 _))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 824 _))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 824 _))))))) (hFrHi 824 (by omega) (by omega)))))) (hTgt_hi 824 (by omega) (by omega)) assumeHead ?_
    refine exE 825 (freshInCtx_cons (not_mem_freeVars_ex_self 825 _) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 825 _))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 825 _))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 825 _))))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 825 _))))))))) (hFrHi 825 (by omega) (by omega))))))) (hTgt_hi 825 (by omega) (by omega)) assumeHead ?_
    refine exE 826 (freshInCtx_cons (not_mem_freeVars_ex_self 826 _) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 826 _))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 826 _))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 826 _))))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 826 _))))))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 826 _))))))))))) (hFrHi 826 (by omega) (by omega)))))))) (hTgt_hi 826 (by omega) (by omega)) assumeHead ?_
    refine exE 827 (freshInCtx_cons (not_mem_freeVars_ex_self 827 _) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 827 _))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 827 _))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 827 _))))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 827 _))))))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 827 _))))))))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 827 _))))))))))))) (hFrHi 827 (by omega) (by omega))))))))) (hTgt_hi 827 (by omega) (by omega)) assumeHead ?_
    refine exE 828 (freshInCtx_cons (not_mem_freeVars_ex_self 828 _) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 828 _))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 828 _))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 828 _))))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 828 _))))))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 828 _))))))))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 828 _))))))))))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 828 _))))))))))))))) (hFrHi 828 (by omega) (by omega)))))))))) (hTgt_hi 828 (by omega) (by omega)) assumeHead ?_
    let ΔB := B :: .ex 828 B :: .ex 827 (.ex 828 B) :: .ex 826 (.ex 827 (.ex 828 B)) ::
      .ex 825 (.ex 826 (.ex 827 (.ex 828 B))) :: .ex 824 (.ex 825 (.ex 826 (.ex 827 (.ex 828 B)))) ::
      .ex 823 (.ex 824 (.ex 825 (.ex 826 (.ex 827 (.ex 828 B))))) ::
      .ex 822 (.ex 823 (.ex 824 (.ex 825 (.ex 826 (.ex 827 (.ex 828 B)))))) ::
      .ex 821 (.ex 822 (.ex 823 (.ex 824 (.ex 825 (.ex 826 (.ex 827 (.ex 828 B))))))) ::
      [ClipClaim j B0 cur old k]
    have hFrLow : ∀ i < 9, FreshInCtx (base + i) ΔB := fun i hi => by
      have hnb : base + i ∉ B.freeVars := hB_nf (base + i) (fun _ => hNFt i hi) (by omega)
      have h1 : ∀ f, base + i ∉ f.freeVars → ∀ v, base + i ∉ (Form.ex v f).freeVars := fun f hf v => not_mem_freeVars_ex (Or.inr hf)
      exact freshInCtx_cons hnb (freshInCtx_cons (h1 _ hnb _) (freshInCtx_cons (h1 _ (h1 _ hnb _) _)
        (freshInCtx_cons (h1 _ (h1 _ (h1 _ hnb _) _) _) (freshInCtx_cons (h1 _ (h1 _ (h1 _ (h1 _ hnb _) _) _) _)
          (freshInCtx_cons (h1 _ (h1 _ (h1 _ (h1 _ (h1 _ hnb _) _) _) _) _)
            (freshInCtx_cons (h1 _ (h1 _ (h1 _ (h1 _ (h1 _ (h1 _ hnb _) _) _) _) _) _)
              (freshInCtx_cons (h1 _ (h1 _ (h1 _ (h1 _ (h1 _ (h1 _ (h1 _ hnb _) _) _) _) _) _) _)
                (freshInCtx_cons (h1 _ (h1 _ (h1 _ (h1 _ (h1 _ (h1 _ (h1 _ (h1 _ hnb _) _) _) _) _) _) _) _)
                  (freshInCtx_cons (clipClaim_not_free (hNFt i hi).1 (hNFt i hi).2.1 (hNFt i hi).2.2.1 (hNFt i hi).2.2.2.1 (hNFt i hi).2.2.2.2) (freshInCtx_nil _))))))))))
    have hNeq : ∀ i j, i < 9 → j < 9 → i ≠ j → base + i ∉ (Form.eq (.var (base + j)) (.var (820 + j))).freeVars :=
      fun i j hi hj hne => not_mem_freeVars_eq_pair (by intro hm; simp [Term.vars] at hm; omega) (by intro hm; simp [Term.vars] at hm; omega)
    refine exE (base + 0) (hFrLow 0 (by omega)) (not_mem_freeVars_ex_self _ _) (ex_eq_var (base + 0) (.var 820) (by simp [Term.vars]; omega)) ?_
    refine exE (base + 1) (freshInCtx_cons (hNeq 1 0 (by omega) (by omega) (by omega)) (hFrLow 1 (by omega)))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))) (ex_eq_var (base + 1) (.var 821) (by simp [Term.vars]; omega)) ?_
    refine exE (base + 2) (freshInCtx_cons (hNeq 2 1 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 2 0 (by omega) (by omega) (by omega)) (hFrLow 2 (by omega))))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))) (ex_eq_var (base + 2) (.var 822) (by simp [Term.vars]; omega)) ?_
    refine exE (base + 3) (freshInCtx_cons (hNeq 3 2 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 3 1 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 3 0 (by omega) (by omega) (by omega)) (hFrLow 3 (by omega)))))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))) (ex_eq_var (base + 3) (.var 823) (by simp [Term.vars]; omega)) ?_
    refine exE (base + 4) (freshInCtx_cons (hNeq 4 3 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 4 2 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 4 1 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 4 0 (by omega) (by omega) (by omega)) (hFrLow 4 (by omega))))))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))))) (ex_eq_var (base + 4) (.var 824) (by simp [Term.vars]; omega)) ?_
    refine exE (base + 5) (freshInCtx_cons (hNeq 5 4 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 5 3 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 5 2 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 5 1 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 5 0 (by omega) (by omega) (by omega)) (hFrLow 5 (by omega)))))))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))))))) (ex_eq_var (base + 5) (.var 825) (by simp [Term.vars]; omega)) ?_
    refine exE (base + 6) (freshInCtx_cons (hNeq 6 5 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 6 4 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 6 3 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 6 2 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 6 1 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 6 0 (by omega) (by omega) (by omega)) (hFrLow 6 (by omega))))))))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))))))))) (ex_eq_var (base + 6) (.var 826) (by simp [Term.vars]; omega)) ?_
    refine exE (base + 7) (freshInCtx_cons (hNeq 7 6 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 7 5 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 7 4 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 7 3 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 7 2 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 7 1 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 7 0 (by omega) (by omega) (by omega)) (hFrLow 7 (by omega)))))))))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))))))))))) (ex_eq_var (base + 7) (.var 827) (by simp [Term.vars]; omega)) ?_
    refine exE (base + 8) (freshInCtx_cons (hNeq 8 7 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 8 6 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 8 5 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 8 4 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 8 3 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 8 2 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 8 1 (by omega) (by omega) (by omega)) (freshInCtx_cons (hNeq 8 0 (by omega) (by omega) (by omega)) (hFrLow 8 (by omega))))))))))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))))))))))))) (ex_eq_var (base + 8) (.var 828) (by simp [Term.vars]; omega)) ?_
    let ΔF := Form.eq (.var (base + 8)) (.var 828) :: Form.eq (.var (base + 7)) (.var 827) ::
      Form.eq (.var (base + 6)) (.var 826) :: Form.eq (.var (base + 5)) (.var 825) ::
      Form.eq (.var (base + 4)) (.var 824) :: Form.eq (.var (base + 3)) (.var 823) ::
      Form.eq (.var (base + 2)) (.var 822) :: Form.eq (.var (base + 1)) (.var 821) ::
      Form.eq (.var (base + 0)) (.var 820) :: ΔB
    have e8 : Prov ΔF (.eq (.var 828) (.var (base + 8))) := eqSymm assumeHead
    have e7 : Prov ΔF (.eq (.var 827) (.var (base + 7))) := eqSymm (weakHead assumeHead)
    have e6 : Prov ΔF (.eq (.var 826) (.var (base + 6))) := eqSymm (weakHead (weakHead assumeHead))
    have e5 : Prov ΔF (.eq (.var 825) (.var (base + 5))) := eqSymm (weakHead (weakHead (weakHead assumeHead)))
    have e4 : Prov ΔF (.eq (.var 824) (.var (base + 4))) := eqSymm (weakHead (weakHead (weakHead (weakHead assumeHead))))
    have e3 : Prov ΔF (.eq (.var 823) (.var (base + 3))) := eqSymm (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    have e2 : Prov ΔF (.eq (.var 822) (.var (base + 2))) := eqSymm (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    have e1 : Prov ΔF (.eq (.var 821) (.var (base + 1))) := eqSymm (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
    have e0 : Prov ΔF (.eq (.var 820) (.var (base + 0))) := eqSymm (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
    have hBd : Prov ΔF B := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
    have hNew : Prov ΔF (clipBody j B0 cur old k (.var (base + 0)) (.var (base + 1)) (.var (base + 2)) (.var (base + 3))
        (.var (base + 4)) (.var (base + 5)) (.var (base + 6)) (.var (base + 7)) (.var (base + 8))) :=
      andI (blocks7_congr (to900 hB0) (to900v 820) (to900 hB0) (to900 (termBelow_var (by omega))) (eqRefl _) e0 (andEL hBd))
      (andI (blocks7_congr (to900 hcur) (to900v 821) (to900 hcur) (to900 (termBelow_var (by omega))) (eqRefl _) e1 (andEL (andER hBd)))
      (andI (tile7_congr (to900v 820) (to900 hk) (to900v 822) (to900 (termBelow_var (by omega))) (to900 hk) (to900 (termBelow_var (by omega))) e0 (eqRefl _) e2 (andEL (andER (andER hBd))))
      (andI (push7_form_congr (to900v 821) (to900v 822) (to900v 823) (to900 (termBelow_var (by omega))) (to900 (termBelow_var (by omega))) (to900 (termBelow_var (by omega))) e1 e2 e3 (andEL (andER (andER (andER hBd)))))
      (andI (take7_congr (to900 hj) (to900v 823) (to900v 824) (to900 hj) (to900 (termBelow_var (by omega))) (to900 (termBelow_var (by omega))) (eqRefl _) e3 e4 (andEL (andER (andER (andER (andER hBd))))))
      (andI (extendRev7_congr (to900v 824) (to900 (termBelow_consT tb0 hold)) (to900v 825) (to900 (termBelow_var (by omega))) (to900 (termBelow_consT tb0 hold)) (to900 (termBelow_var (by omega))) e4 (eqRefl _) e5 (andEL (andER (andER (andER (andER (andER hBd)))))))
      (andI (rev_congr (to900v 825) (to900v 826) (to900 (termBelow_var (by omega))) (to900 (termBelow_var (by omega))) e5 e6 (andEL (andER (andER (andER (andER (andER (andER hBd))))))))
      (andI (rev_congr (to900 hold) (to900v 827) (to900 hold) (to900 (termBelow_var (by omega))) (eqRefl _) e7 (andEL (andER (andER (andER (andER (andER (andER (andER hBd)))))))))
      (andI (tsc_congr (to900 hB0) (to900 hcur) (to900 hj) (to900v 828) (to900 hB0) (to900 hcur) (to900 hj) (to900 (termBelow_var (by omega))) (eqRefl _) (eqRefl _) (eqRefl _) e8 (andEL (andER (andER (andER (andER (andER (andER (andER (andER hBd))))))))))
            (app_congr (to900v 827) (to900v 828) (to900v 826) (to900 (termBelow_var (by omega))) (to900 (termBelow_var (by omega))) (to900 (termBelow_var (by omega))) e7 e8 e6 (andER (andER (andER (andER (andER (andER (andER (andER (andER hBd))))))))))))))))))
    exact exI_self _ _ (exI_self _ _ (exI_self _ _ (exI_self _ _ (exI_self _ _ (exI_self _ _ (exI_self _ _ (exI_self _ _ (exI_self _ _ hNew))))))))
  have hEx := impE (ofDerives (Γ := Γ) hRename) hC
  refine exE (base + 0) (hFrΓ 0 (by omega)) (hFrG 0 (by omega)) hEx ?_
  refine exE (base + 1) (freshInCtx_cons (not_mem_freeVars_ex_self _ _) (hFrΓ 1 (by omega))) (hFrG 1 (by omega)) assumeHead ?_
  refine exE (base + 2) (freshInCtx_cons (not_mem_freeVars_ex_self _ _) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))) (hFrΓ 2 (by omega)))) (hFrG 2 (by omega)) assumeHead ?_
  refine exE (base + 3) (freshInCtx_cons (not_mem_freeVars_ex_self _ _) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))) (hFrΓ 3 (by omega))))) (hFrG 3 (by omega)) assumeHead ?_
  refine exE (base + 4) (freshInCtx_cons (not_mem_freeVars_ex_self _ _) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))) (hFrΓ 4 (by omega)))))) (hFrG 4 (by omega)) assumeHead ?_
  refine exE (base + 5) (freshInCtx_cons (not_mem_freeVars_ex_self _ _) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))))) (hFrΓ 5 (by omega))))))) (hFrG 5 (by omega)) assumeHead ?_
  refine exE (base + 6) (freshInCtx_cons (not_mem_freeVars_ex_self _ _) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))))))) (hFrΓ 6 (by omega)))))))) (hFrG 6 (by omega)) assumeHead ?_
  refine exE (base + 7) (freshInCtx_cons (not_mem_freeVars_ex_self _ _) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))))))))) (hFrΓ 7 (by omega))))))))) (hFrG 7 (by omega)) assumeHead ?_
  refine exE (base + 8) (freshInCtx_cons (not_mem_freeVars_ex_self _ _) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))))))))) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))))))))))) (hFrΓ 8 (by omega)))))))))) (hFrG 8 (by omega)) assumeHead ?_
  exact impE (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (impI hBody)))))))))) assumeHead

/-- Shared step lifter for `clipping_cycle` when `j = succ x + j'` (`x < j`):
    lifts a recursive result `(tk', ext', rExt', rXOld', tsc')` on `tail` and `consT x old`
    up to `stream = PushRun dX x (push7 dP tail)` and `old`. -/
theorem clip_step_lift {Γ : List Form}
    {j x j' B0 cur old k bB bCur tq stream tail tk' xx tk ext' rExt' rXOld' rOld tsc' : Term}
    (hj : TermBelow 800 j) (hx : TermBelow 800 x) (hj' : TermBelow 800 j')
    (hB0 : TermBelow 800 B0) (hcur : TermBelow 800 cur) (hold : TermBelow 800 old) (hk : TermBelow 800 k)
    (hbB : TermBelow 800 bB) (hbCur : TermBelow 800 bCur) (htq : TermBelow 800 tq)
    (hstr : TermBelow 800 stream) (htail : TermBelow 800 tail) (htk' : TermBelow 800 tk')
    (hxx : TermBelow 800 xx) (htk : TermBelow 800 tk) (hext' : TermBelow 800 ext')
    (hrExt' : TermBelow 800 rExt') (hrXOld' : TermBelow 800 rXOld') (hrOld : TermBelow 800 rOld) (htsc' : TermBelow 800 tsc')
    (hWold : Prov Γ (IsWord old))
    (hEqJ : Prov Γ (.eq (.add (.succ x) j') j))
    (hBb : Prov Γ (Blocks7 B0 bB)) (hBcur : Prov Γ (Blocks7 cur bCur))
    (hTq : Prov Γ (Tile7 bB k tq)) (hPushStr : Prov Γ (Push7 bCur tq stream))
    (hRunStr : Prov Γ (PushRun (.num dX) x (push7 dP tail) stream))
    (hTake' : Prov Γ (Take7 j' tail tk'))
    (hRunXX : Prov Γ (PushRun (.num dX) x .zero xx))
    (hRunTk : Prov Γ (PushRun (.num dX) x (push7 dP tk') tk))
    (hExt' : Prov Γ (ExtendRev7 tk' (consT .zero (consT x old)) ext'))
    (hRevExt' : Prov Γ (Rev ext' rExt'))
    (hRevXOld' : Prov Γ (Rev (consT x old) rXOld'))
    (hRevOld : Prov Γ (Rev old rOld))
    (hTsc : Prov Γ (TruncStreamCycle B0 cur j (consT x tsc')))
    (hApp' : Prov Γ (App rXOld' tsc' rExt')) :
    Prov Γ (ClipClaim j B0 cur old k) := by
  have hTake : Prov Γ (Take7 j stream tk) :=
    take7_congr (to900 (termBelow_add (termBelow_succ hx) hj')) (to900 hstr) (to900 htk) (to900 hj) (to900 hstr) (to900 htk)
      hEqJ (eqRefl _) (eqRefl _)
      (take7_pushRun_gt (termBelow_num 800 dX) hx hj' htail hstr htk' htk
        (zero_lt_num (by decide)) (num_lt_radix (by decide)) hRunStr hTake' hRunTk)
  have hPushXX : Prov Γ (Push7 xx (push7 dP tk') tk) :=
    push7_pushRun (termBelow_num 800 dX) hx hxx (termBelow_push7 dP htk') htk
      (zero_lt_num (by decide)) (num_lt_radix (by decide)) hRunXX hRunTk
  have hDxx : Prov Γ (Data7 xx) := pushRun_data7_dX hx tb0 hxx data7_nil hRunXX
  have hExtXX : Prov Γ (ExtendRev7 xx (consT .zero old) (consT x old)) :=
    extendRev7_congr (to900 hxx) (to900 (termBelow_consT tb0 hold)) (to900 (termBelow_consT (termBelow_add tb0 hx) hold))
      (to900 hxx) (to900 (termBelow_consT tb0 hold)) (to900 (termBelow_consT hx hold))
      (eqRefl _) (eqRefl _) (cons_congr (zeroAdd x) (eqRefl _))
      (extendRev7_pushRun_dX hx tb0 hold hxx hRunXX)
  have hExtP : Prov Γ (ExtendRev7 (push7 dP tk') (consT x old) ext') :=
    extendRev7_cons_P htk' (termBelow_consT hx hold) hext' hExt'
  have hExt : Prov Γ (ExtendRev7 tk (consT .zero old) ext') :=
    extendRev7_push7 hxx (termBelow_consT tb0 hold) (termBelow_push7 dP htk') htk (termBelow_consT hx hold) hext'
      hDxx (isWord_cons tb0 hold hWold) (cons_ne_zero .zero old) hPushXX hExtXX hExtP
  -- `App rOld (consT x tsc') rExt'` via `App rOld [x] rXOld'` + `app_assoc_800`!
  have hWrOld : Prov Γ (IsWord rOld) := rev_isWord hold hrOld hWold hRevOld
  have hAppX : Prov Γ (App rOld (consT x .zero) rXOld') := by
    have hF : Prov [] (.all 700 (.all 710 (.all 711 (.all 712
      (.imp (IsWord (.var 710)) (.imp (Rev (.var 710) (.var 711))
        (.imp (Rev (consT (.var 700) (.var 710)) (.var 712)) (App (.var 711) (consT (.var 700) .zero) (.var 712))))))))) := by
      refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (impI (impI (impI ?_))))))
      let Δ := [Rev (consT (.var 700) (.var 710)) (.var 712), Rev (.var 710) (.var 711), IsWord (.var 710)]
      have hWr : Prov Δ (IsWord (.var 711)) := rev_isWord (tbv 710) (tbv 711) (weakHead (weakHead assumeHead)) (weakHead assumeHead)
      have hEx : Prov Δ (.ex 600 (App (.var 711) (consT (.var 700) .zero) (.var 600))) :=
        app_total 600 (by decide) (tbv 711) (termBelow_consT (tbv 700) tb0) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) hWr
      refine exE 600 (freshInCtx_cons (rev_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
          (freshInCtx_cons (rev_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))))
        (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])) hEx ?_
      let Δ1 := App (.var 711) (consT (.var 700) .zero) (.var 600) :: Δ
      have hRevC : Prov Δ1 (Rev (consT (.var 700) (.var 710)) (.var 600)) :=
        rev_cons (tbv 700) (tbv 710) (tbv 711) (tbv 600) (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead assumeHead)) assumeHead
      have hEq : Prov Δ1 (.eq (.var 600) (.var 712)) :=
        rev_unique (termBelow_consT (tbv 700) (tbv 710)) (tbv 600) (tbv 712)
          (isWord_cons (tbv 700) (tbv 710) (weakHead (weakHead (weakHead assumeHead)))) hRevC (weakHead assumeHead)
      exact app_congr (to900v 711) (to900 (termBelow_consT (tbv 700) tb0)) (to900v 600)
        (to900v 711) (to900 (termBelow_consT (tbv 700) tb0)) (to900v 712) (eqRefl _) (eqRefl _) hEq assumeHead
    exact impE (impE (impE (inst_closed_fn4
      (fun x' o' ro' rxo' => .imp (IsWord o') (.imp (Rev o' ro') (.imp (Rev (consT x' o') rxo') (App ro' (consT x' .zero) rxo'))))
      (fun _ _ _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (rev_boundIn _ _) (allBoundIn_imp (rev_boundIn _ _) (app_boundIn _ _ _))))
      (fun _ _ _ _ v hv s => by simp only [Form.subst, consT_subst, Term.subst, isWord_subst _ v (by omega), rev_subst _ _ v (by omega), app_subst _ _ _ v (by omega)])
      hx hold hrOld hrXOld' hF) hWold) hRevOld) hRevXOld'
  have hApp : Prov Γ (App rOld (consT x tsc') rExt') :=
    app_assoc_800 hrOld (termBelow_consT hx tb0) htsc' hrXOld' (termBelow_consT hx htsc') hrExt'
      hAppX hApp' (app_cons hx tb0 htsc' htsc' (app_nil htsc'))
  exact clipClaim_intro hj hB0 hcur hold hk hbB hbCur htq hstr htk hext' hrExt' hrOld (termBelow_consT hx htsc')
    (andI hBb (andI hBcur (andI hTq (andI hPushStr (andI hTake (andI hExt (andI hRevExt' (andI hRevOld (andI hTsc hApp)))))))))

/-- Main clipping-cycle theorem (`Word.lean` `clipping_cycle`):
    for all nonempty words `B0, cur`, word `old`, and `j ≤ Len7 (Blocks7 cur) + k`,
    the reversed `ExtendRev7` of `Take7 j (Blocks7 cur ++ Tile7 (Blocks7 B0) k)` on `0 :: old`
    equals `Rev old ++ TruncStreamCycle B0 cur j`. -/
theorem clipping_cycle {Γ : List Form} {j B0 cur old k bCur lCur : Term}
    (hj : TermBelow 800 j) (hB0 : TermBelow 800 B0) (hcur : TermBelow 800 cur)
    (hold : TermBelow 800 old) (hk : TermBelow 800 k)
    (hbCur : TermBelow 800 bCur) (hlCur : TermBelow 800 lCur)
    (hWB0 : Prov Γ (IsWord B0)) (hB0ne : Prov Γ (.neg (.eq B0 .zero)))
    (hWcur : Prov Γ (IsWord cur)) (hCurne : Prov Γ (.neg (.eq cur .zero)))
    (hWold : Prov Γ (IsWord old))
    (hBC : Prov Γ (Blocks7 cur bCur)) (hLC : Prov Γ (Len7 bCur lCur))
    (hle : Prov Γ (.le j (.add lCur k))) :
    Prov Γ (ClipClaim j B0 cur old k) := by
  let Cond (j' c' k' : Term) : Form :=
    .ex 800 (.ex 801 (.and (Blocks7 c' (.var 800)) (.and (Len7 (.var 800) (.var 801)) (.le j' (.add (.var 801) k')))))
  have hCondB : ∀ j' c' k', AllBoundIn 800 906 (Cond j' c' k') := fun _ _ _ =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (blocks7_boundIn _ _) (allBoundIn_and (len7_boundIn _ _) (allBoundIn_le _ _ _ _))))
  have hCondFV : ∀ j' c' k' z, z ∈ (Cond j' c' k').freeVars → z ∈ j'.vars ∨ z ∈ c'.vars ∨ z ∈ k'.vars :=
    fun _ _ _ z hz => by
      simp only [Cond, Form.ex, Form.and, Form.le, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
      rcases hz with ⟨⟨h1 | h2 | h3 | h4, hne1⟩, hne0⟩
      · rcases blocks7_freeVars _ _ z h1 with h' | h'
        · exact Or.inr (Or.inl h')
        · simp [Term.vars] at h'; omega
      · rcases len7_freeVars _ _ z h2 with h' | h' <;> simp [Term.vars] at h' <;> omega
      · exact Or.inl h3
      · simp only [Term.vars, List.mem_append] at h4
        rcases h4 with h' | h'
        · simp at h'; omega
        · exact Or.inr (Or.inr h')
  have hCondSub : ∀ j' c' k' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (Cond j' c' k').subst v s = Cond (j'.subst v s) (c'.subst v s) (k'.subst v s) :=
    fun _ _ _ v hv s => by
      simp only [Cond, Form.ex, Form.and, Form.le, Form.subst, show (800 : Nat) ≠ v by omega, show (801 : Nat) ≠ v by omega,
        ↓reduceIte, blocks7_subst _ _ v (by omega), len7_subst _ _ v (by omega), Term.subst]
  let F (j' B0' c' o' k' : Term) : Form :=
    .imp (IsWord B0') (.imp (.neg (.eq B0' .zero))
      (.imp (IsWord c') (.imp (.neg (.eq c' .zero))
        (.imp (IsWord o') (.imp (Cond j' c' k') (ClipClaim j' B0' c' o' k'))))))
  have hFB : ∀ j' B0' c' o' k', AllBoundIn 800 906 (F j' B0' c' o' k') := fun _ _ _ _ _ =>
    allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
        (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (hCondB _ _ _) (clipClaim_boundIn _ _ _ _ _))))))
  have hFFV : ∀ j' B0' c' o' k' z, z ∈ (F j' B0' c' o' k').freeVars →
      z ∈ j'.vars ∨ z ∈ B0'.vars ∨ z ∈ c'.vars ∨ z ∈ o'.vars ∨ z ∈ k'.vars :=
    fun _ _ _ _ _ z hz => by
      simp only [F, Form.freeVars, List.mem_append] at hz
      rcases hz with h | (h | h) | h | (h | h) | h | h | h
      · exact Or.inr (Or.inl (isWord_freeVars _ z h))
      · exact Or.inr (Or.inl h)
      · simp [Term.vars] at h
      · exact Or.inr (Or.inr (Or.inl (isWord_freeVars _ z h)))
      · exact Or.inr (Or.inr (Or.inl h))
      · simp [Term.vars] at h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (isWord_freeVars _ z h))))
      · rcases hCondFV _ _ _ z h with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
      · exact clipClaim_freeVars _ _ _ _ _ z h
  have hFSub : ∀ j' B0' c' o' k' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F j' B0' c' o' k').subst v s =
      F (j'.subst v s) (B0'.subst v s) (c'.subst v s) (o'.subst v s) (k'.subst v s) :=
    fun _ _ _ _ _ v hv s => by
      simp only [F, Form.subst, isWord_subst _ v (by omega), hCondSub _ _ _ v hv, clipClaim_subst _ _ _ _ _ v hv, Term.subst]
  have hMkCond : ∀ {Δ : List Form} {j' c' k' bC lC : Term}
      (hj' : TermBelow 800 j') (hc' : TermBelow 800 c') (hk' : TermBelow 800 k')
      (hbC : TermBelow 800 bC) (hlC : TermBelow 800 lC),
      Prov Δ (Blocks7 c' bC) → Prov Δ (Len7 bC lC) → Prov Δ (.le j' (.add lC k')) → Prov Δ (Cond j' c' k') := by
    intro Δ j' c' k' bC lC hj' hc' hk' hbC hlC hB hL hle'
    refine exI_below 800 bC _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (blocks7_boundIn _ _) (allBoundIn_and (len7_boundIn _ _) (allBoundIn_le _ _ _ _)))) hbC ?_
    simp only [Form.ex, Form.and, Form.le, Form.subst, show (801 : Nat) ≠ 800 by decide, ↓reduceIte,
      blocks7_subst _ _ 800 (Or.inl (by decide)), len7_subst _ _ 800 (Or.inl (by decide)), Term.subst,
      term_subst_of_not_free c' 800 bC (termBelow_not_mem hc' (by omega)),
      term_subst_of_not_free j' 800 bC (termBelow_not_mem hj' (by omega)),
      term_subst_of_not_free k' 800 bC (termBelow_not_mem hk' (by omega))]
    refine exI_below 801 lC _ (allBoundIn_and (blocks7_boundIn _ _) (allBoundIn_and (len7_boundIn _ _) (allBoundIn_le _ _ _ _))) hlC ?_
    simp only [Form.subst, ↓reduceIte,
      blocks7_subst _ _ 801 (Or.inl (by decide)), len7_subst _ _ 801 (Or.inl (by decide)), Term.subst,
      term_subst_of_not_free c' 801 lC (termBelow_not_mem hc' (by omega)),
      term_subst_of_not_free bC 801 lC (termBelow_not_mem hbC (by omega)),
      term_subst_of_not_free j' 801 lC (termBelow_not_mem hj' (by omega)),
      term_subst_of_not_free k' 801 lC (termBelow_not_mem hk' (by omega))]
    exact andI hB (andI hL hle')
  have hAll : Prov Γ (F j B0 cur old k) := strong_ind_fn4 F hFB hFFV hFSub (by
    refine impI (impI (impI (impI (impI (impI ?_)))))
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (.all 712 (.all 713 (F (.var 709) (.var 710) (.var 711) (.var 712) (.var 713))))))
    let Δ0 := [Cond (.var 700) (.var 711) (.var 713), IsWord (.var 712), Form.neg (.eq (.var 711) .zero),
      IsWord (.var 711), Form.neg (.eq (.var 710) .zero), IsWord (.var 710), IH]
    have hFr0 : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (fun hm => by rcases hCondFV _ _ _ u hm with h | h | h <;> simp [Term.vars] at h <;> omega)
        (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
              (freshInCtx_cons (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])))
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                  (freshInCtx_cons (by intro hm; simp only [IH, Form.bAll, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hm
                                       rcases hm with ⟨(h | h) | ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩, _⟩
                                       · simp [Term.vars] at h; omega
                                       · simp [Term.vars] at h; omega
                                       · rcases hFFV _ _ _ _ _ u h with h' | h' | h' | h' | h' <;> simp [Term.vars] at h' <;> omega) (freshInCtx_nil _)))))))
    have hGNF : ∀ u, u < 700 → u ∉ (ClipClaim (.var 700) (.var 710) (.var 711) (.var 712) (.var 713)).freeVars := fun u hu =>
      clipClaim_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    -- Step 1: unpack `cur = consT 600 601` (`600 = x`, `601 = xs`)
    refine isWord_cases 600 601 (by decide) (by decide) (by decide) (tbv 711) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr0 600 (by omega)) (hFr0 601 (by omega)) (hGNF 600 (by omega)) (hGNF 601 (by omega))
      (weakHead (weakHead (weakHead assumeHead))) ?_ ?_
    · exact botE (negE (weakHead (weakHead (weakHead assumeHead))) assumeHead)
    · let Δ1 := Form.and (.eq (.var 711) (consT (.var 600) (.var 601))) (IsWord (.var 601)) :: Δ0
      have hFr1 : ∀ u, 602 ≤ u → u < 700 → FreshInCtx u Δ1 := fun u h1 h2 =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (isWord_not_free (by simp [Term.vars]; omega))) (hFr0 u h2)
      -- Step 2: unpack `Cond` to `602 = bCur`, `603 = lCur`
      have hCondLow : Prov Δ1 (.ex 602 (.ex 603 (.and (Blocks7 (.var 711) (.var 602)) (.and (Len7 (.var 602) (.var 603)) (.le (.var 700) (.add (.var 603) (.var 713))))))) := by
        have hRen : Prov [] (.imp (Cond (.var 700) (.var 711) (.var 713))
            (.ex 602 (.ex 603 (.and (Blocks7 (.var 711) (.var 602)) (.and (Len7 (.var 602) (.var 603)) (.le (.var 700) (.add (.var 603) (.var 713)))))))) := by
          refine impI (exE2 800 801 (freshInCtx_cons (fun hm => by rcases hCondFV _ _ _ 800 hm with h | h | h <;> simp [Term.vars] at h) (freshInCtx_nil _))
            (freshInCtx_cons (fun hm => by rcases hCondFV _ _ _ 801 hm with h | h | h <;> simp [Term.vars] at h) (freshInCtx_nil _))
            (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
              (not_mem_freeVars_and (len7_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_le (by simp [Term.vars]) (by simp [Term.vars]))))))))
            (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
              (not_mem_freeVars_and (len7_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_le (by simp [Term.vars]) (by simp [Term.vars]))))))))
            assumeHead ?_)
          let bC := Form.and (Blocks7 (.var 711) (.var 800)) (.and (Len7 (.var 800) (.var 801)) (.le (.var 700) (.add (.var 801) (.var 713))))
          have hFr6 : ∀ u, 602 ≤ u → u ≤ 603 → FreshInCtx u [bC, Cond (.var 700) (.var 711) (.var 713)] := fun u h1 h2 =>
            have hnb : u ∉ bC.freeVars := not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (not_mem_freeVars_and (len7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                (not_mem_freeVars_le (by simp [Term.vars]; omega) (by intro hm; simp [Term.vars] at hm; omega)))
            freshInCtx_cons hnb (freshInCtx_cons (fun hm => by rcases hCondFV _ _ _ u hm with h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _))
          refine exE 602 (hFr6 602 (by omega) (by omega)) (not_mem_freeVars_ex_self 602 _) (ex_eq_var 602 (.var 800) (by simp [Term.vars])) ?_
          refine exE 603 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr6 603 (by omega) (by omega)))
            (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 603 _))) (ex_eq_var 603 (.var 801) (by simp [Term.vars])) ?_
          exact exI_self 602 _ (exI_self 603 _ (andI
            (blocks7_congr (to900v 711) (to900v 800) (to900v 711) (to900v 602) (eqRefl _) (eqSymm (weakHead assumeHead)) (andEL (weakHead (weakHead assumeHead))))
            (andI (len7_congr (to900v 800) (to900v 801) (to900v 602) (to900v 603) (eqSymm (weakHead assumeHead)) (eqSymm assumeHead) (andEL (andER (weakHead (weakHead assumeHead)))))
              (leRwR (.var 700) (congrAddL (.var 713) (eqSymm assumeHead)) (andER (andER (weakHead (weakHead assumeHead))))))))
        exact impE (ofDerives hRen) (weakHead assumeHead)
      refine exE2 602 603 (hFr1 602 (by omega) (by omega)) (hFr1 603 (by omega) (by omega)) (hGNF 602 (by omega)) (hGNF 603 (by omega)) hCondLow ?_
      let Δ2 := Form.and (Blocks7 (.var 711) (.var 602)) (.and (Len7 (.var 602) (.var 603)) (.le (.var 700) (.add (.var 603) (.var 713)))) :: Δ1
      have hFr2 : ∀ u, 604 ≤ u → u < 700 → FreshInCtx u Δ2 := fun u h1 h2 =>
        freshInCtx_cons (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (len7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (not_mem_freeVars_le (by simp [Term.vars]; omega) (by intro hm; simp [Term.vars] at hm; omega))))
          (hFr1 u (by omega) h2)
      -- Step 3: decompose `Blocks7 (consT 600 601) 602` → `604 = bXs`, `605 = lXs`, `606 = bB`, `607 = tq`, `608 = tail`, `609 = stream`, `610 = rOld`
      have hExBXs : Prov Δ2 (.ex 604 (.and (Blocks7 (.var 601) (.var 604)) (PushRun (.num dX) (.var 600) (push7 dP (.var 604)) (.var 602)))) :=
        blocks7_elim_cons 604 (by decide) (tbv 600) (tbv 601) (tbv 602) ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          (blocks7_congr (to900v 711) (to900v 602) (to900 (termBelow_consT (tbv 600) (tbv 601))) (to900v 602)
            (andEL (weakHead assumeHead)) (eqRefl _) (andEL assumeHead))
      refine exE 604 (hFr2 604 (by omega) (by omega)) (hGNF 604 (by omega)) hExBXs ?_
      let Δ3 := Form.and (Blocks7 (.var 601) (.var 604)) (PushRun (.num dX) (.var 600) (push7 dP (.var 604)) (.var 602)) :: Δ2
      have hNz604 : Prov Δ3 (Nz7 (.var 604)) := data7_to_nz7 (tbv 604) (blocks7_data7 (tbv 601) (tbv 604) (andER (weakHead (weakHead assumeHead))) (andEL assumeHead))
      have hExLXs : Prov Δ3 (.ex 605 (Len7 (.var 604) (.var 605))) := len7_total 605 (by decide) (tbv 604) (by simp [Term.vars]) hNz604
      refine exE 605 (freshInCtx_cons (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]))) (hFr2 605 (by omega) (by omega)))
        (hGNF 605 (by omega)) hExLXs ?_
      let Δ4 := Len7 (.var 604) (.var 605) :: Δ3
      have hExBB : Prov Δ4 (.ex 606 (Blocks7 (.var 710) (.var 606))) :=
        blocks7_total 606 (by decide) (tbv 710) (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
      refine exE 606 (freshInCtx_cons (len7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
            (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]))) (hFr2 606 (by omega) (by omega))))
        (hGNF 606 (by omega)) hExBB ?_
      let Δ5 := Blocks7 (.var 710) (.var 606) :: Δ4
      have hNz606 : Prov Δ5 (Nz7 (.var 606)) :=
        data7_to_nz7 (tbv 606) (blocks7_data7 (tbv 710) (tbv 606)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))) assumeHead)
      have hExTq : Prov Δ5 (.ex 607 (Tile7 (.var 606) (.var 713) (.var 607))) :=
        tile7_total 607 (by decide) (tbv 606) (tbv 713) ⟨by simp [Term.vars], by simp [Term.vars]⟩ hNz606
      refine exE 607 (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (len7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
              (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]))) (hFr2 607 (by omega) (by omega)))))
        (hGNF 607 (by omega)) hExTq ?_
      let Δ6 := Tile7 (.var 606) (.var 713) (.var 607) :: Δ5
      have hExTail : Prov Δ6 (.ex 608 (Push7 (.var 604) (.var 607) (.var 608))) :=
        push7_total 608 (by decide) (tbv 604) (tbv 607) ⟨by simp [Term.vars], by simp [Term.vars]⟩ (weakHead (weakHead (weakHead hNz604)))
      refine exE 608 (freshInCtx_cons (tile7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (len7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
              (freshInCtx_cons (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
                (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]))) (hFr2 608 (by omega) (by omega))))))
        (hGNF 608 (by omega)) hExTail ?_
      let Δ7 := Push7 (.var 604) (.var 607) (.var 608) :: Δ6
      have hExStr : Prov Δ7 (.ex 609 (PushRun (.num dX) (.var 600) (push7 dP (.var 608)) (.var 609))) :=
        pushRun_total 609 (by decide) (termBelow_num 800 dX) (tbv 600) (termBelow_push7 dP (tbv 608))
          ⟨by rw [term_vars_num]; simp, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩
      refine exE 609 (freshInCtx_cons (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (tile7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
              (freshInCtx_cons (len7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
                (freshInCtx_cons (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
                  (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]))) (hFr2 609 (by omega) (by omega)))))))
        (hGNF 609 (by omega)) hExStr ?_
      let Δ8 := PushRun (.num dX) (.var 600) (push7 dP (.var 608)) (.var 609) :: Δ7
      have hExROld : Prov Δ8 (.ex 610 (Rev (.var 712) (.var 610))) :=
        rev_total 610 (by decide) (tbv 712) (by simp [Term.vars])
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
      refine exE 610 (freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]))
          (freshInCtx_cons (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (tile7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
              (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
                (freshInCtx_cons (len7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
                  (freshInCtx_cons (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
                    (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]))) (hFr2 610 (by omega) (by omega))))))))
        (hGNF 610 (by omega)) hExROld ?_
      let Δ9 := Rev (.var 712) (.var 610) :: Δ8
      have hFr9 : ∀ u, 611 ≤ u → u < 700 → FreshInCtx u Δ9 := fun u h1 h2 =>
        freshInCtx_cons (rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
            (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (freshInCtx_cons (tile7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                  (freshInCtx_cons (len7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                    (freshInCtx_cons (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                      (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))) (hFr2 u (by omega) h2)))))))
      -- Common facts in `Δ9`:
      have hRevOld9 : Prov Δ9 (Rev (.var 712) (.var 610)) := assumeHead
      have hRunStr9 : Prov Δ9 (PushRun (.num dX) (.var 600) (push7 dP (.var 608)) (.var 609)) := weakHead assumeHead
      have hPushTail9 : Prov Δ9 (Push7 (.var 604) (.var 607) (.var 608)) := weakHead (weakHead assumeHead)
      have hTq9 : Prov Δ9 (Tile7 (.var 606) (.var 713) (.var 607)) := weakHead (weakHead (weakHead assumeHead))
      have hBB9 : Prov Δ9 (Blocks7 (.var 710) (.var 606)) := weakHead (weakHead (weakHead (weakHead assumeHead)))
      have hLXs9 : Prov Δ9 (Len7 (.var 604) (.var 605)) := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hBXs9 : Prov Δ9 (Blocks7 (.var 601) (.var 604)) := andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      have hRunCur9 : Prov Δ9 (PushRun (.num dX) (.var 600) (push7 dP (.var 604)) (.var 602)) := andER (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      have hBCur9 : Prov Δ9 (Blocks7 (.var 711) (.var 602)) := andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      have hLCur9 : Prov Δ9 (Len7 (.var 602) (.var 603)) := andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      have hLe9 : Prov Δ9 (.le (.var 700) (.add (.var 603) (.var 713))) := andER (andER (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      have hCurEq9 : Prov Δ9 (.eq (.var 711) (consT (.var 600) (.var 601))) := andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      have hWXs9 : Prov Δ9 (IsWord (.var 601)) := andER (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      have hWold9 : Prov Δ9 (IsWord (.var 712)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
      have hWcur9 : Prov Δ9 (IsWord (.var 711)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
      have hB0ne9 : Prov Δ9 (.neg (.eq (.var 710) .zero)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
      have hWB09 : Prov Δ9 (IsWord (.var 710)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))))
      have hIH9 : Prov Δ9 IH := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))))
      -- `Push7 bCur tq stream` via `push7_pushRun_left`!
      have hPushStr9 : Prov Δ9 (Push7 (.var 602) (.var 607) (.var 609)) :=
        push7_pushRun_left (termBelow_num 800 dX) (tbv 600) (termBelow_push7 dP (tbv 604)) (tbv 602) (tbv 607) (termBelow_push7 dP (tbv 608)) (tbv 609)
          (zero_lt_num (by decide)) (num_lt_radix (by decide)) hRunCur9
          (push7_cons_num (by decide) (by decide) (tbv 604) (tbv 607) (tbv 608) hPushTail9) hRunStr9
      -- `lCur = succ x + lXs`!
      have hEqLCur9 : Prov Δ9 (.eq (.var 603) (.add (.succ (.var 600)) (.var 605))) := by
        have hLp : Prov Δ9 (Len7 (push7 dP (.var 604)) (.succ (.var 605))) :=
          len7_cons (termBelow_num 800 dP) (tbv 604) (tbv 605) (zero_lt_num (by decide)) (num_lt_radix (by decide)) hLXs9
        have hLc : Prov Δ9 (Len7 (.var 602) (.add (.var 600) (.succ (.var 605)))) :=
          len7_pushRun (termBelow_num 800 dX) (tbv 600) (termBelow_push7 dP (tbv 604)) (tbv 602) (termBelow_succ (tbv 605))
            (zero_lt_num (by decide)) (num_lt_radix (by decide)) hRunCur9 hLp
        have hNz602 : Prov Δ9 (Nz7 (.var 602)) := data7_to_nz7 (tbv 602) (blocks7_data7 (tbv 711) (tbv 602) hWcur9 hBCur9)
        exact eqTrans (len7_unique (tbv 602) (tbv 603) (termBelow_add (tbv 600) (termBelow_succ (tbv 605))) hNz602 hLCur9 hLc)
          (eqTrans (addSucc (.var 600) (.var 605)) (eqSymm (succAdd (.var 600) (.var 605))))
      -- Step 4: branch on `j ≤ x ∨ x < j` (`leOrGt`)!
      refine leOrGt (.var 700) (.var 600) ?_ ?_
      · -- Branch A: `j ≤ x` (`700 ≤ 600`)
        let Δa := Form.le (.var 700) (.var 600) :: Δ9
        have hExXj : Prov Δa (.ex 611 (PushRun (.num dX) (.var 700) .zero (.var 611))) :=
          pushRun_total 611 (by decide) (termBelow_num 800 dX) (tbv 700) tb0 ⟨by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars]⟩
        refine exE 611 (freshInCtx_cons (not_mem_freeVars_le (by simp [Term.vars]) (by simp [Term.vars])) (hFr9 611 (by omega) (by omega))) (hGNF 611 (by omega)) hExXj ?_
        let Δa1 := PushRun (.num dX) (.var 700) .zero (.var 611) :: Δa
        have hWrOldA : Prov Δa1 (IsWord (.var 610)) := rev_isWord (tbv 712) (tbv 610) (weakHead (weakHead hWold9)) (weakHead (weakHead hRevOld9))
        have hExRExt : Prov Δa1 (.ex 612 (App (.var 610) (consT (.var 700) .zero) (.var 612))) :=
          app_total 612 (by decide) (tbv 610) (termBelow_consT (tbv 700) tb0) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) hWrOldA
        refine exE 612 (freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (not_mem_freeVars_le (by simp [Term.vars]) (by simp [Term.vars])) (hFr9 612 (by omega) (by omega)))) (hGNF 612 (by omega)) hExRExt ?_
        let Δa2 := App (.var 610) (consT (.var 700) .zero) (.var 612) :: Δa1
        have hTkA : Prov Δa2 (Take7 (.var 700) (.var 609) (.var 611)) :=
          take7_pushRun_le (termBelow_num 800 dX) (tbv 700) (tbv 600) (termBelow_push7 dP (tbv 608)) (tbv 609) (tbv 611)
            (zero_lt_num (by decide)) (num_lt_radix (by decide)) (weakHead (weakHead assumeHead)) (weakHead (weakHead (weakHead hRunStr9))) (weakHead assumeHead)
        have hExtA : Prov Δa2 (ExtendRev7 (.var 611) (consT .zero (.var 712)) (consT (.var 700) (.var 712))) :=
          extendRev7_congr (to900v 611) (to900 (termBelow_consT tb0 (tbv 712))) (to900 (termBelow_consT (termBelow_add tb0 (tbv 700)) (tbv 712)))
            (to900v 611) (to900 (termBelow_consT tb0 (tbv 712))) (to900 (termBelow_consT (tbv 700) (tbv 712)))
            (eqRefl _) (eqRefl _) (cons_congr (zeroAdd (.var 700)) (eqRefl _))
            (extendRev7_pushRun_dX (tbv 700) tb0 (tbv 712) (tbv 611) (weakHead assumeHead))
        have hRevA : Prov Δa2 (Rev (consT (.var 700) (.var 712)) (.var 612)) :=
          rev_cons (tbv 700) (tbv 712) (tbv 610) (tbv 612) (weakHead (weakHead (weakHead hWold9))) (weakHead (weakHead (weakHead hRevOld9))) assumeHead
        have hTscA : Prov Δa2 (TruncStreamCycle (.var 710) (.var 711) (.var 700) (consT (.var 700) .zero)) :=
          tsc_congr (to900v 710) (to900 (termBelow_consT (tbv 600) (tbv 601))) (to900v 700) (to900 (termBelow_consT (tbv 700) tb0))
            (to900v 710) (to900v 711) (to900v 700) (to900 (termBelow_consT (tbv 700) tb0))
            (eqRefl _) (eqSymm (weakHead (weakHead (weakHead hCurEq9)))) (eqRefl _) (eqRefl _)
            (tsc_le (tbv 710) (tbv 600) (tbv 601) (tbv 700) (weakHead (weakHead assumeHead)))
        exact clipClaim_intro (tbv 700) (tbv 710) (tbv 711) (tbv 712) (tbv 713)
          (tbv 606) (tbv 602) (tbv 607) (tbv 609) (tbv 611) (termBelow_consT (tbv 700) (tbv 712)) (tbv 612) (tbv 610) (termBelow_consT (tbv 700) tb0)
          (andI (weakHead (weakHead (weakHead hBB9))) (andI (weakHead (weakHead (weakHead hBCur9)))
            (andI (weakHead (weakHead (weakHead hTq9))) (andI (weakHead (weakHead (weakHead hPushStr9)))
              (andI hTkA (andI hExtA (andI hRevA (andI (weakHead (weakHead (weakHead hRevOld9))) (andI hTscA assumeHead)))))))))
      · -- Branch B: `x < j` (`600 < 700`): get `611 = j'` with `succ 600 + 611 = 700`, `611 < 700`, `611 ≤ 605 + 713`
        let Δb := Form.lt (.var 600) (.var 700) :: Δ9
        have hSubEx : Prov Δb (.ex 611 (.eq (.add (.succ (.var 600)) (.var 611)) (.var 700))) :=
          subExists 611 (by simp [Term.vars]) (by simp [Term.vars]) (succLeOfLt assumeHead)
        refine exE 611 (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars])) (hFr9 611 (by omega) (by omega))) (hGNF 611 (by omega)) hSubEx ?_
        let Δb1 := Form.eq (.add (.succ (.var 600)) (.var 611)) (.var 700) :: Δb
        have hFrB1 : ∀ u, 612 ≤ u → u < 700 → FreshInCtx u Δb1 := fun u h1 h2 =>
          freshInCtx_cons (not_mem_freeVars_eq_pair (by intro hm; simp [Term.vars] at hm; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr9 u (by omega) h2))
        have hLtJ' : Prov Δb1 (.lt (.var 611) (.var 700)) :=
          ltRwR (.var 611) assumeHead (lt_add_succ_right (.var 600) (.var 611))
        have hLeJ' : Prov Δb1 (.le (.var 611) (.add (.var 605) (.var 713))) := by
          have h1 : Prov Δb1 (.le (.add (.succ (.var 600)) (.var 611)) (.add (.add (.succ (.var 600)) (.var 605)) (.var 713))) :=
            leRwL _ (eqSymm assumeHead) (leRwR (.var 700) (congrAddL (.var 713) (weakHead (weakHead hEqLCur9))) (weakHead (weakHead hLe9)))
          exact addLeCancelL (leRwR _ (addAssoc (.succ (.var 600)) (.var 605) (.var 713)) h1)
        -- Obtain `612 = xx` (`PushRun dX x 0 xx`) once for all subbranches!
        have hExXX : Prov Δb1 (.ex 612 (PushRun (.num dX) (.var 600) .zero (.var 612))) :=
          pushRun_total 612 (by decide) (termBelow_num 800 dX) (tbv 600) tb0 ⟨by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars]⟩
        refine exE 612 (hFrB1 612 (by omega) (by omega)) (hGNF 612 (by omega)) hExXX ?_
        let Δb2 := PushRun (.num dX) (.var 600) .zero (.var 612) :: Δb1
        have hFrB2 : ∀ u, 613 ≤ u → u < 700 → FreshInCtx u Δb2 := fun u h1 h2 =>
          freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
            (hFrB1 u (by omega) h2)
        -- Split on `xs = 0 ∨ xs = consT 613 614` (`isWord_cases`)!
        refine isWord_cases 613 614 (by decide) (by decide) (by decide) (tbv 601) (by simp [Term.vars]) (by simp [Term.vars])
          (hFrB2 613 (by omega) (by omega)) (hFrB2 614 (by omega) (by omega)) (hGNF 613 (by omega)) (hGNF 614 (by omega))
          (weakHead (weakHead (weakHead hWXs9))) ?_ ?_
        · -- Subbranch B2: `xs = 0` (`601 = 0`)
          let Δz := Form.eq (.var 601) .zero :: Δb2
          have hFrZ : ∀ u, 613 ≤ u → u < 700 → FreshInCtx u Δz := fun u h1 h2 =>
            freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])) (hFrB2 u h1 h2)
          have hBXs0 : Prov Δz (.eq (.var 604) .zero) :=
            blocks7_elim_nil (tbv 604) (blocks7_congr (to900v 601) (to900v 604) (to900 tb0) (to900v 604) assumeHead (eqRefl _) (weakHead (weakHead (weakHead (weakHead hBXs9)))))
          have hLXs0 : Prov Δz (.eq (.var 605) .zero) :=
            len7_elim_nil (tbv 605) (len7_congr (to900v 604) (to900v 605) (to900 tb0) (to900v 605) hBXs0 (eqRefl _) (weakHead (weakHead (weakHead (weakHead hLXs9)))))
          have hTailEq : Prov Δz (.eq (.var 608) (.var 607)) :=
            push7_elim_nil (tbv 607) (tbv 608) (push7_form_congr (to900v 604) (to900v 607) (to900v 608) (to900 tb0) (to900v 607) (to900v 608)
              hBXs0 (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead (weakHead hPushTail9)))))
          have hLeK : Prov Δz (.le (.var 611) (.var 713)) :=
            leRwR (.var 611) (eqTrans (congrAddL (.var 713) hLXs0) (zeroAdd (.var 713))) (weakHead (weakHead hLeJ'))
          -- Split `j' = 0 ∨ j' = succ 613` (`casesNat`)!
          refine casesNat 613 (.var 611) (by simp [Term.vars]) (hFrZ 613 (by omega) (by omega)) (hGNF 613 (by omega)) ?_ ?_
          · -- Subbranch B2a: `j' = 0` (`611 = 0`)
            let Δz0 := Form.eq (.var 611) .zero :: Δz
            have hFrZ0 : ∀ u, 613 ≤ u → u < 700 → FreshInCtx u Δz0 := fun u h1 h2 =>
              freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])) (hFrZ u h1 h2)
            -- Get `613 = tk` (`PushRun dX x (push7 dP 0) tk`), `614 = rXOld` (`App rOld [x] rXOld`), `615 = rExt` (`App rXOld [0] rExt`)
            have hExTk0 : Prov Δz0 (.ex 613 (PushRun (.num dX) (.var 600) (push7 dP .zero) (.var 613))) :=
              pushRun_total 613 (by decide) (termBelow_num 800 dX) (tbv 600) (termBelow_push7 dP tb0)
                ⟨by rw [term_vars_num]; simp, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩
            refine exE 613 (hFrZ0 613 (by omega) (by omega)) (hGNF 613 (by omega)) hExTk0 ?_
            let Δz1 := PushRun (.num dX) (.var 600) (push7 dP .zero) (.var 613) :: Δz0
            have hWrOldZ : Prov Δz1 (IsWord (.var 610)) := rev_isWord (tbv 712) (tbv 610)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWold9))))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hRevOld9))))))
            have hExRX : Prov Δz1 (.ex 614 (App (.var 610) (consT (.var 600) .zero) (.var 614))) :=
              app_total 614 (by decide) (tbv 610) (termBelow_consT (tbv 600) tb0) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) hWrOldZ
            refine exE 614 (freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]))
                (hFrZ0 614 (by omega) (by omega))) (hGNF 614 (by omega)) hExRX ?_
            let Δz2 := App (.var 610) (consT (.var 600) .zero) (.var 614) :: Δz1
            have hWrX : Prov Δz2 (IsWord (.var 614)) :=
              app_isWord (tbv 610) (termBelow_consT (tbv 600) tb0) (tbv 614) (weakHead hWrOldZ) (isWord_cons (tbv 600) tb0 isWord_nil) assumeHead
            have hExRE : Prov Δz2 (.ex 615 (App (.var 614) (consT .zero .zero) (.var 615))) :=
              app_total 615 (by decide) (tbv 614) (termBelow_consT tb0 tb0) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) hWrX
            refine exE 615 (freshInCtx_cons (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
                (freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]))
                  (hFrZ0 615 (by omega) (by omega)))) (hGNF 615 (by omega)) hExRE ?_
            let Δz3 := App (.var 614) (consT .zero .zero) (.var 615) :: Δz2
            -- `TruncStreamCycle B0 B0 0 [0]` since `B0 ≠ 0`!
            have hTsc0 : Prov Δz3 (TruncStreamCycle (.var 710) (.var 710) .zero (consT .zero .zero)) := by
              have hFrB0 : ∀ u, 616 ≤ u → u ≤ 617 → FreshInCtx u Δz3 := fun u h1 h2 =>
                freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]; omega))
                  (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
                    (freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]; omega))
                      (hFrZ0 u (by omega) (by omega))))
              refine isWord_cases 616 617 (by decide) (by decide) (by decide) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars])
                (hFrB0 616 (by omega) (by omega)) (hFrB0 617 (by omega) (by omega))
                (tsc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
                (tsc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWB09)))))))) ?_ ?_
              · exact botE (negE (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hB0ne9))))))))) assumeHead)
              · exact tsc_congr (to900v 710) (to900 (termBelow_consT (tbv 616) (tbv 617))) (to900 tb0) (to900 (termBelow_consT tb0 tb0))
                  (to900v 710) (to900v 710) (to900 tb0) (to900 (termBelow_consT tb0 tb0))
                  (eqRefl _) (eqSymm (andEL assumeHead)) (eqRefl _) (eqRefl _)
                  (tsc_le (tbv 710) (tbv 616) (tbv 617) tb0 (zeroLe (.var 616)))
            have hTscZ : Prov Δz3 (TruncStreamCycle (.var 710) (.var 711) (.var 700) (consT (.var 600) (consT .zero .zero))) :=
              tsc_congr (to900v 710) (to900 (termBelow_consT (tbv 600) tb0)) (to900 (termBelow_add (termBelow_succ (tbv 600)) (tbv 611)))
                (to900 (termBelow_consT (tbv 600) (termBelow_consT tb0 tb0)))
                (to900v 710) (to900v 711) (to900v 700) (to900 (termBelow_consT (tbv 600) (termBelow_consT tb0 tb0)))
                (eqRefl _) (eqTrans (cons_congr (eqRefl _) (eqSymm (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (eqSymm (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hCurEq9))))))))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (eqRefl _)
                (tsc_gt_single (tbv 710) (tbv 600) (tbv 611) (termBelow_consT tb0 tb0)
                  (tsc_congr (to900v 710) (to900v 710) (to900 tb0) (to900 (termBelow_consT tb0 tb0))
                    (to900v 710) (to900v 710) (to900v 611) (to900 (termBelow_consT tb0 tb0))
                    (eqRefl _) (eqRefl _) (eqSymm (weakHead (weakHead (weakHead assumeHead)))) (eqRefl _) hTsc0))
            have hRevXOldZ : Prov Δz3 (Rev (consT (.var 600) (.var 712)) (.var 614)) :=
              rev_cons (tbv 600) (tbv 712) (tbv 610) (tbv 614)
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWold9))))))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hRevOld9)))))))) (weakHead assumeHead)
            have hRevExtZ : Prov Δz3 (Rev (consT .zero (consT (.var 600) (.var 712))) (.var 615)) :=
              rev_cons tb0 (termBelow_consT (tbv 600) (tbv 712)) (tbv 614) (tbv 615)
                (isWord_cons (tbv 600) (tbv 712) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWold9)))))))))
                hRevXOldZ assumeHead
            exact clip_step_lift (tbv 700) (tbv 600) (tbv 611) (tbv 710) (tbv 711) (tbv 712) (tbv 713)
              (tbv 606) (tbv 602) (tbv 607) (tbv 609) (tbv 608) tb0 (tbv 612) (tbv 613)
              (termBelow_consT tb0 (termBelow_consT (tbv 600) (tbv 712))) (tbv 615) (tbv 614) (tbv 610) (termBelow_consT tb0 tb0)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWold9))))))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hBB9))))))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hBCur9))))))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hTq9))))))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hPushStr9))))))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hRunStr9))))))))
              (take7_congr (to900 tb0) (to900v 608) (to900 tb0) (to900v 611) (to900v 608) (to900 tb0)
                (eqSymm (weakHead (weakHead (weakHead assumeHead)))) (eqRefl _) (eqRefl _) (take7_zero (tbv 608)))
              (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (weakHead (weakHead assumeHead))
              (extendRev7_nil (termBelow_consT tb0 (termBelow_consT (tbv 600) (tbv 712))))
              hRevExtZ hRevXOldZ
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hRevOld9))))))))
              hTscZ assumeHead
          · -- Subbranch B2b: `j' = succ 613`: `k = succ 614`, apply Strong IH to `(j', B0, B0, consT x old, k')`!
            let Δzs := Form.eq (.var 611) (.succ (.var 613)) :: Δz
            have hFrZs : ∀ u, 614 ≤ u → u < 700 → FreshInCtx u Δzs := fun u h1 h2 =>
              freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFrZ u (by omega) h2)
            refine casesNat 614 (.var 713) (by simp [Term.vars]) (hFrZs 614 (by omega) (by omega)) (hGNF 614 (by omega)) ?_ ?_
            · -- `k = 0` contradicts `succ 613 = 611 ≤ 713 = 0`!
              have hLe0 : Prov _ (.le (.succ (.var 613)) .zero) :=
                leRwR (.succ (.var 613)) assumeHead (leRwL (.var 713) (weakHead assumeHead) (weakHead (weakHead hLeK)))
              exact botE (negE (ltZeroCtx (.var 613)) (ltOfSuccLe hLe0))
            · let Δzk := Form.eq (.var 713) (.succ (.var 614)) :: Δzs
              have hFrZk : ∀ u, 615 ≤ u → u < 700 → FreshInCtx u Δzk := fun u h1 h2 =>
                freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFrZs u (by omega) h2)
              have hNz606K : Prov Δzk (Nz7 (.var 606)) :=
                data7_to_nz7 (tbv 606) (blocks7_data7 (tbv 710) (tbv 606)
                  (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWB09))))))
                  (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hBB9)))))))
              -- `Tile7 bB (succ k') tq` → `615 = tq'` with `Tile7 bB k' tq' ∧ Push7 bB tq' tq`!
              have hExTq' : Prov Δzk (.ex 615 (.and (Tile7 (.var 606) (.var 614) (.var 615)) (Push7 (.var 606) (.var 615) (.var 607)))) :=
                tile7_elim_succ 615 (by decide) (tbv 606) (tbv 614) (tbv 607) ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ hNz606K
                  (tile7_congr (to900v 606) (to900v 713) (to900v 607) (to900v 606) (to900 (termBelow_succ (tbv 614))) (to900v 607)
                    (eqRefl _) assumeHead (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hTq9)))))))
              refine exE 615 (hFrZk 615 (by omega) (by omega)) (hGNF 615 (by omega)) hExTq' ?_
              let Δzk1 := Form.and (Tile7 (.var 606) (.var 614) (.var 615)) (Push7 (.var 606) (.var 615) (.var 607)) :: Δzk
              have hExLB : Prov Δzk1 (.ex 616 (Len7 (.var 606) (.var 616))) :=
                len7_total 616 (by decide) (tbv 606) (by simp [Term.vars]) (weakHead hNz606K)
              refine exE 616 (freshInCtx_cons (not_mem_freeVars_and (tile7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
                  (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFrZk 616 (by omega) (by omega)))
                (hGNF 616 (by omega)) hExLB ?_
              let Δzk2 := Len7 (.var 606) (.var 616) :: Δzk1
              have hPosLB : Prov Δzk2 (.lt .zero (.var 616)) :=
                len7_pos_of_ne_zero (tbv 606) (tbv 616) (weakHead (weakHead hNz606K))
                  (blocks7_ne_zero (tbv 710) (tbv 606)
                    (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWB09))))))))
                    (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hB0ne9))))))))
                    (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hBB9))))))))) assumeHead
              have hLeIH : Prov Δzk2 (.le (.var 611) (.add (.var 616) (.var 614))) := by
                have h1 : Prov Δzk2 (.le (.var 611) (.add (.succ .zero) (.var 614))) :=
                  leRwR (.var 611) (eqTrans (weakHead (weakHead assumeHead)) (eqSymm (eqTrans (succAdd .zero (.var 614)) (congrSucc (zeroAdd (.var 614))))))
                    (weakHead (weakHead (weakHead (weakHead hLeK))))
                exact leTransCtx h1 (addLeAddR (.var 614) (succLeOfLt hPosLB))
              have hIHsub : Prov Δzk2 (F (.var 611) (.var 710) (.var 710) (consT (.var 600) (.var 712)) (.var 614)) :=
                inst_ball_fn4 F hFB hFFV (fun _ _ _ _ _ v hv s => hFSub _ _ _ _ _ v (by omega) s)
                  (tbv 611) (tbv 710) (tbv 710) (termBelow_consT (tbv 600) (tbv 712)) (tbv 614)
                  (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hIH9))))))))
                  (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hLtJ'))))))
              have hClipSub : Prov Δzk2 (ClipClaim (.var 611) (.var 710) (.var 710) (consT (.var 600) (.var 712)) (.var 614)) :=
                impE (impE (impE (impE (impE (impE hIHsub
                  (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWB09)))))))))
                  (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hB0ne9)))))))))
                  (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWB09)))))))))
                  (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hB0ne9)))))))))
                  (isWord_cons (tbv 600) (tbv 712) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWold9))))))))))
                  (hMkCond (tbv 611) (tbv 710) (tbv 614) (tbv 606) (tbv 616)
                    (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hBB9)))))))) assumeHead hLeIH)
              have hFrZk2 : ∀ u, 630 ≤ u → u < 700 → FreshInCtx u Δzk2 := fun u h1 h2 =>
                freshInCtx_cons (len7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                  (freshInCtx_cons (not_mem_freeVars_and (tile7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                    (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFrZk u (by omega) h2))
              refine clipClaim_elim 630 (by decide) (tbv 611) (tbv 710) (tbv 710) (termBelow_consT (tbv 600) (tbv 712)) (tbv 614)
                (fun i hi => ⟨by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars]; omega,
                  not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega), by simp [Term.vars]; omega⟩)
                (fun i hi => hFrZk2 (630 + i) (by omega) (by omega)) (fun i hi => hGNF (630 + i) (by omega)) hClipSub ?_
              let Δzk3 := clipBody (.var 611) (.var 710) (.var 710) (consT (.var 600) (.var 712)) (.var 614)
                (.var 630) (.var 631) (.var 632) (.var 633) (.var 634) (.var 635) (.var 636) (.var 637) (.var 638) :: Δzk2
              have hExTk : Prov Δzk3 (.ex 639 (PushRun (.num dX) (.var 600) (push7 dP (.var 634)) (.var 639))) :=
                pushRun_total 639 (by decide) (termBelow_num 800 dX) (tbv 600) (termBelow_push7 dP (tbv 634))
                  ⟨by rw [term_vars_num]; simp, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩
              refine exE 639 (freshInCtx_cons (by
                  intro hm; simp only [clipBody, Form.and, Form.freeVars, List.mem_append] at hm
                  rcases hm with h | h | h | h | h | h | h | h | h | h
                  · rcases blocks7_freeVars _ _ 639 h with h' | h' <;> simp [Term.vars] at h'
                  · rcases blocks7_freeVars _ _ 639 h with h' | h' <;> simp [Term.vars] at h'
                  · rcases tile7_freeVars _ _ _ 639 h with h' | h' | h' <;> simp [Term.vars] at h'
                  · rcases push7_freeVars _ _ _ 639 h with h' | h' | h' <;> simp [Term.vars] at h'
                  · rcases take7_freeVars _ _ _ 639 h with h' | h' | h' <;> simp [Term.vars] at h'
                  · rcases extendRev7_freeVars _ _ _ 639 h with h' | h' | h'
                    · simp [Term.vars] at h'
                    · rcases mem_consT_vars h' with h1 | h2
                      · simp [Term.vars] at h1
                      · rcases mem_consT_vars h2 with h3 | h4
                        · simp [Term.vars] at h3
                        · simp [Term.vars] at h4
                    · simp [Term.vars] at h'
                  · rcases rev_freeVars _ _ 639 h with h' | h' <;> simp [Term.vars] at h'
                  · rcases rev_freeVars _ _ 639 h with h' | h'
                    · rcases mem_consT_vars h' with h1 | h2
                      · simp [Term.vars] at h1
                      · simp [Term.vars] at h2
                    · simp [Term.vars] at h'
                  · rcases tsc_freeVars _ _ _ _ 639 h with h' | h' | h' | h' <;> simp [Term.vars] at h'
                  · rcases app_freeVars _ _ _ 639 h with h' | h' | h' <;> simp [Term.vars] at h')
                (hFrZk2 639 (by omega) (by omega))) (hGNF 639 (by omega)) hExTk ?_
              let Δzk4 := PushRun (.num dX) (.var 600) (push7 dP (.var 634)) (.var 639) :: Δzk3
              have hBsub : Prov Δzk4 _ := weakHead assumeHead
              have hEq630 : Prov Δzk4 (.eq (.var 630) (.var 606)) :=
                blocks7_unique (tbv 710) (tbv 630) (tbv 606)
                  (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWB09))))))))))
                  (andEL hBsub) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hBB9))))))))))
              have hEq631 : Prov Δzk4 (.eq (.var 631) (.var 606)) :=
                blocks7_unique (tbv 710) (tbv 631) (tbv 606)
                  (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWB09))))))))))
                  (andEL (andER hBsub)) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hBB9))))))))))
              have hEq632 : Prov Δzk4 (.eq (.var 632) (.var 615)) :=
                tile7_unique (tbv 606) (tbv 614) (tbv 632) (tbv 615) (weakHead (weakHead (weakHead (weakHead hNz606K))))
                  (tile7_congr (to900v 630) (to900v 614) (to900v 632) (to900v 606) (to900v 614) (to900v 632) hEq630 (eqRefl _) (eqRefl _) (andEL (andER (andER hBsub))))
                  (andEL (weakHead (weakHead (weakHead assumeHead))))
              have hEq633 : Prov Δzk4 (.eq (.var 633) (.var 608)) :=
                eqTrans (push7_unique (tbv 606) (tbv 615) (tbv 633) (tbv 607) (weakHead (weakHead (weakHead (weakHead hNz606K))))
                  (push7_form_congr (to900v 631) (to900v 632) (to900v 633) (to900v 606) (to900v 615) (to900v 633) hEq631 hEq632 (eqRefl _) (andEL (andER (andER (andER hBsub)))))
                  (andER (weakHead (weakHead (weakHead assumeHead)))))
                  (eqSymm (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hTailEq)))))))
              have hTscK : Prov Δzk4 (TruncStreamCycle (.var 710) (.var 711) (.var 700) (consT (.var 600) (.var 638))) :=
                tsc_congr (to900v 710) (to900 (termBelow_consT (tbv 600) tb0)) (to900 (termBelow_add (termBelow_succ (tbv 600)) (tbv 611)))
                  (to900 (termBelow_consT (tbv 600) (tbv 638)))
                  (to900v 710) (to900v 711) (to900v 700) (to900 (termBelow_consT (tbv 600) (tbv 638)))
                  (eqRefl _) (eqTrans (cons_congr (eqRefl _) (eqSymm (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
                    (eqSymm (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hCurEq9))))))))))))
                  (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) (eqRefl _)
                  (tsc_gt_single (tbv 710) (tbv 600) (tbv 611) (tbv 638) (andEL (andER (andER (andER (andER (andER (andER (andER (andER hBsub))))))))))
              exact clip_step_lift (tbv 700) (tbv 600) (tbv 611) (tbv 710) (tbv 711) (tbv 712) (tbv 713)
                (tbv 606) (tbv 602) (tbv 607) (tbv 609) (tbv 608) (tbv 634) (tbv 612) (tbv 639) (tbv 635) (tbv 636) (tbv 637) (tbv 610) (tbv 638)
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWold9))))))))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hBB9))))))))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hBCur9))))))))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hTq9))))))))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hPushStr9))))))))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hRunStr9))))))))))
                (take7_congr (to900v 611) (to900v 633) (to900v 634) (to900v 611) (to900v 608) (to900v 634) (eqRefl _) hEq633 (eqRefl _) (andEL (andER (andER (andER (andER hBsub))))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) assumeHead
                (andEL (andER (andER (andER (andER (andER hBsub))))))
                (andEL (andER (andER (andER (andER (andER (andER hBsub)))))))
                (andEL (andER (andER (andER (andER (andER (andER (andER hBsub))))))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hRevOld9))))))))))
                hTscK (andER (andER (andER (andER (andER (andER (andER (andER (andER hBsub)))))))))
        · -- Subbranch B1: `xs = consT 613 614` (`xs ≠ 0`): apply Strong IH to `(j', B0, xs, consT x old, k)`!
          let Δc := Form.and (.eq (.var 601) (consT (.var 613) (.var 614))) (IsWord (.var 614)) :: Δb2
          have hFrC : ∀ u, 615 ≤ u → u < 700 → FreshInCtx u Δc := fun u h1 h2 =>
            freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
              (isWord_not_free (by simp [Term.vars]; omega))) (hFrB2 u (by omega) h2)
          have hXsNe : Prov Δc (.neg (.eq (.var 601) .zero)) :=
            negI (negE (cons_ne_zero (.var 613) (.var 614)) (eqTrans (eqSymm (andEL (weakHead assumeHead))) assumeHead))
          have hIHsub : Prov Δc (F (.var 611) (.var 710) (.var 601) (consT (.var 600) (.var 712)) (.var 713)) :=
            inst_ball_fn4 F hFB hFFV (fun _ _ _ _ _ v hv s => hFSub _ _ _ _ _ v (by omega) s)
              (tbv 611) (tbv 710) (tbv 601) (termBelow_consT (tbv 600) (tbv 712)) (tbv 713)
              (weakHead (weakHead (weakHead (weakHead hIH9)))) (weakHead (weakHead hLtJ'))
          have hClipSub : Prov Δc (ClipClaim (.var 611) (.var 710) (.var 601) (consT (.var 600) (.var 712)) (.var 713)) :=
            impE (impE (impE (impE (impE (impE hIHsub
              (weakHead (weakHead (weakHead (weakHead hWB09)))))
              (weakHead (weakHead (weakHead (weakHead hB0ne9)))))
              (weakHead (weakHead (weakHead (weakHead hWXs9)))))
              hXsNe)
              (isWord_cons (tbv 600) (tbv 712) (weakHead (weakHead (weakHead (weakHead hWold9))))))
              (hMkCond (tbv 611) (tbv 601) (tbv 713) (tbv 604) (tbv 605)
                (weakHead (weakHead (weakHead (weakHead hBXs9)))) (weakHead (weakHead (weakHead (weakHead hLXs9))))
                (weakHead (weakHead hLeJ')))
          refine clipClaim_elim 630 (by decide) (tbv 611) (tbv 710) (tbv 601) (termBelow_consT (tbv 600) (tbv 712)) (tbv 713)
            (fun i hi => ⟨by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars]; omega,
              not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega), by simp [Term.vars]; omega⟩)
            (fun i hi => hFrC (630 + i) (by omega) (by omega)) (fun i hi => hGNF (630 + i) (by omega)) hClipSub ?_
          let Δc1 := clipBody (.var 611) (.var 710) (.var 601) (consT (.var 600) (.var 712)) (.var 713)
            (.var 630) (.var 631) (.var 632) (.var 633) (.var 634) (.var 635) (.var 636) (.var 637) (.var 638) :: Δc
          have hExTk : Prov Δc1 (.ex 639 (PushRun (.num dX) (.var 600) (push7 dP (.var 634)) (.var 639))) :=
            pushRun_total 639 (by decide) (termBelow_num 800 dX) (tbv 600) (termBelow_push7 dP (tbv 634))
              ⟨by rw [term_vars_num]; simp, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩
          refine exE 639 (freshInCtx_cons (by
              intro hm; simp only [clipBody, Form.and, Form.freeVars, List.mem_append] at hm
              rcases hm with h | h | h | h | h | h | h | h | h | h
              · rcases blocks7_freeVars _ _ 639 h with h' | h' <;> simp [Term.vars] at h'
              · rcases blocks7_freeVars _ _ 639 h with h' | h' <;> simp [Term.vars] at h'
              · rcases tile7_freeVars _ _ _ 639 h with h' | h' | h' <;> simp [Term.vars] at h'
              · rcases push7_freeVars _ _ _ 639 h with h' | h' | h' <;> simp [Term.vars] at h'
              · rcases take7_freeVars _ _ _ 639 h with h' | h' | h' <;> simp [Term.vars] at h'
              · rcases extendRev7_freeVars _ _ _ 639 h with h' | h' | h'
                · simp [Term.vars] at h'
                · rcases mem_consT_vars h' with h1 | h2
                  · simp [Term.vars] at h1
                  · rcases mem_consT_vars h2 with h3 | h4
                    · simp [Term.vars] at h3
                    · simp [Term.vars] at h4
                · simp [Term.vars] at h'
              · rcases rev_freeVars _ _ 639 h with h' | h' <;> simp [Term.vars] at h'
              · rcases rev_freeVars _ _ 639 h with h' | h'
                · rcases mem_consT_vars h' with h1 | h2
                  · simp [Term.vars] at h1
                  · simp [Term.vars] at h2
                · simp [Term.vars] at h'
              · rcases tsc_freeVars _ _ _ _ 639 h with h' | h' | h' | h' <;> simp [Term.vars] at h'
              · rcases app_freeVars _ _ _ 639 h with h' | h' | h' <;> simp [Term.vars] at h')
            (hFrC 639 (by omega) (by omega))) (hGNF 639 (by omega)) hExTk ?_
          let Δc2 := PushRun (.num dX) (.var 600) (push7 dP (.var 634)) (.var 639) :: Δc1
          have hBsub : Prov Δc2 _ := weakHead assumeHead
          have hEq630 : Prov Δc2 (.eq (.var 630) (.var 606)) :=
            blocks7_unique (tbv 710) (tbv 630) (tbv 606)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWB09))))))
              (andEL hBsub) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hBB9))))))
          have hEq631 : Prov Δc2 (.eq (.var 631) (.var 604)) :=
            blocks7_unique (tbv 601) (tbv 631) (tbv 604)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWXs9))))))
              (andEL (andER hBsub)) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hBXs9))))))
          have hNz606C : Prov Δc2 (Nz7 (.var 606)) :=
            data7_to_nz7 (tbv 606) (blocks7_data7 (tbv 710) (tbv 606)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWB09))))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hBB9)))))))
          have hNz604C : Prov Δc2 (Nz7 (.var 604)) :=
            data7_to_nz7 (tbv 604) (blocks7_data7 (tbv 601) (tbv 604)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWXs9))))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hBXs9)))))))
          have hEq632 : Prov Δc2 (.eq (.var 632) (.var 607)) :=
            tile7_unique (tbv 606) (tbv 713) (tbv 632) (tbv 607) hNz606C
              (tile7_congr (to900v 630) (to900v 713) (to900v 632) (to900v 606) (to900v 713) (to900v 632) hEq630 (eqRefl _) (eqRefl _) (andEL (andER (andER hBsub))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hTq9))))))
          have hEq633 : Prov Δc2 (.eq (.var 633) (.var 608)) :=
            push7_unique (tbv 604) (tbv 607) (tbv 633) (tbv 608) hNz604C
              (push7_form_congr (to900v 631) (to900v 632) (to900v 633) (to900v 604) (to900v 607) (to900v 633) hEq631 hEq632 (eqRefl _) (andEL (andER (andER (andER hBsub)))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hPushTail9))))))
          have hTscC : Prov Δc2 (TruncStreamCycle (.var 710) (.var 711) (.var 700) (consT (.var 600) (.var 638))) :=
            tsc_congr (to900v 710) (to900 (termBelow_consT (tbv 600) (termBelow_consT (tbv 613) (tbv 614))))
              (to900 (termBelow_add (termBelow_succ (tbv 600)) (tbv 611))) (to900 (termBelow_consT (tbv 600) (tbv 638)))
              (to900v 710) (to900v 711) (to900v 700) (to900 (termBelow_consT (tbv 600) (tbv 638)))
              (eqRefl _) (eqTrans (cons_congr (eqRefl _) (eqSymm (andEL (weakHead (weakHead assumeHead)))))
                (eqSymm (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hCurEq9))))))))
              (weakHead (weakHead (weakHead (weakHead assumeHead)))) (eqRefl _)
              (tsc_gt_cons (tbv 710) (tbv 600) (tbv 613) (tbv 614) (tbv 611) (tbv 638)
                (tsc_congr (to900v 710) (to900v 601) (to900v 611) (to900v 638)
                  (to900v 710) (to900 (termBelow_consT (tbv 613) (tbv 614))) (to900v 611) (to900v 638)
                  (eqRefl _) (andEL (weakHead (weakHead assumeHead))) (eqRefl _) (eqRefl _)
                  (andEL (andER (andER (andER (andER (andER (andER (andER (andER hBsub)))))))))))
          exact clip_step_lift (tbv 700) (tbv 600) (tbv 611) (tbv 710) (tbv 711) (tbv 712) (tbv 713)
            (tbv 606) (tbv 602) (tbv 607) (tbv 609) (tbv 608) (tbv 634) (tbv 612) (tbv 639) (tbv 635) (tbv 636) (tbv 637) (tbv 610) (tbv 638)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWold9))))))
            (weakHead (weakHead (weakHead (weakHead assumeHead))))
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hBB9))))))
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hBCur9))))))
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hTq9))))))
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hPushStr9))))))
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hRunStr9))))))
            (take7_congr (to900v 611) (to900v 633) (to900v 634) (to900v 611) (to900v 608) (to900v 634) (eqRefl _) hEq633 (eqRefl _) (andEL (andER (andER (andER (andER hBsub))))))
            (weakHead (weakHead (weakHead assumeHead))) assumeHead
            (andEL (andER (andER (andER (andER (andER hBsub))))))
            (andEL (andER (andER (andER (andER (andER (andER hBsub)))))))
            (andEL (andER (andER (andER (andER (andER (andER (andER hBsub))))))))
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hRevOld9))))))
            hTscC (andER (andER (andER (andER (andER (andER (andER (andER (andER hBsub)))))))))
  ) hj hB0 hcur hold hk
  exact impE (impE (impE (impE (impE (impE hAll hWB0) hB0ne) hWcur) hCurne) hWold) (hMkCond hj hcur hk hbCur hlCur hBC hLC hle)

/-! ## 3. `NextCutState` and `positive_canonical_pa` -/

/-- Canonical next-cut witness bundle: there exist `(wNext, wNext0, WNext)` such that
    `IsWord wNext ∧ IsWord WNext ∧ Rev wNext WNext ∧ App wNext [0] wNext0 ∧
     Blocks7 wNext0 posTape ∧ CandStepWorm W WNext`. -/
def nextCutBody (W posTape wNext wNext0 WNext : Term) : Form :=
  .and (IsWord wNext)
  (.and (IsWord WNext)
  (.and (Rev wNext WNext)
  (.and (App wNext (consT .zero .zero) wNext0)
  (.and (Blocks7 wNext0 posTape)
        (CandStepWorm W WNext)))))

def NextCutState (W posTape : Term) : Form :=
  .ex 934 (.ex 935 (.ex 936 (nextCutBody W posTape (.var 934) (.var 935) (.var 936))))

theorem nextCutBody_boundIn (W posTape wNext wNext0 WNext : Term) :
    AllBoundIn 800 934 (nextCutBody W posTape wNext wNext0 WNext) :=
  allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
  (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
  (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (rev_boundIn _ _))
  (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
  (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (blocks7_boundIn _ _))
                  (candStepWorm_boundIn _ _)))))

theorem nextCutBody_subst (W posTape wNext wNext0 WNext : Term)
    (v : Nat) (hv : v < 800 ∨ 934 ≤ v) (s : Term) :
    (nextCutBody W posTape wNext wNext0 WNext).subst v s =
      nextCutBody (W.subst v s) (posTape.subst v s) (wNext.subst v s) (wNext0.subst v s) (WNext.subst v s) := by
  have hva : v < 900 ∨ 906 ≤ v := by omega
  have hvb : v < 900 ∨ (906 ≤ v ∧ v < 920) ∨ 934 ≤ v := by omega
  simp only [nextCutBody, Form.and, Form.subst, consT_subst, Term.subst,
    isWord_subst _ v hva, rev_subst _ _ v hva, app_subst _ _ _ v hva,
    blocks7_subst _ _ v hva, candStepWorm_subst _ _ v hvb]

theorem nextCutState_boundIn (W posTape : Term) : AllBoundIn 800 937 (NextCutState W posTape) :=
  allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (nextCutBody_boundIn _ _ _ _ _))))

theorem nextCutState_freeVars (W posTape : Term) (u : Nat) (h : u ∈ (NextCutState W posTape).freeVars) :
    u ∈ W.vars ∨ u ∈ posTape.vars := by
  unfold NextCutState nextCutBody at h
  simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨hB, h36⟩, h35⟩, h34⟩
  rcases hB with h | h | h | h | h | h
  · have := isWord_freeVars _ u h; simp [Term.vars] at this; omega
  · have := isWord_freeVars _ u h; simp [Term.vars] at this; omega
  · rcases rev_freeVars _ _ u h with h' | h' <;> simp [Term.vars] at h' <;> omega
  · rcases app_freeVars _ _ _ u h with h' | h' | h'
    · simp [Term.vars] at h'; omega
    · exfalso; exact not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]) h'
    · simp [Term.vars] at h'; omega
  · rcases blocks7_freeVars _ _ u h with h' | h'
    · simp [Term.vars] at h'; omega
    · exact Or.inr h'
  · rcases candStepWorm_freeVars _ _ u h with h' | h'
    · exact Or.inl h'
    · simp [Term.vars] at h'; omega

theorem nextCutState_not_free {W posTape : Term} {u : Nat} (h1 : u ∉ W.vars) (h2 : u ∉ posTape.vars) :
    u ∉ (NextCutState W posTape).freeVars := fun hm =>
  (nextCutState_freeVars W posTape u hm).elim h1 h2

theorem nextCutState_subst (W posTape : Term) (v : Nat) (hv : v < 800 ∨ 937 ≤ v) (s : Term) :
    (NextCutState W posTape).subst v s = NextCutState (W.subst v s) (posTape.subst v s) := by
  unfold NextCutState
  simp only [Form.ex, Form.subst, show (934 : Nat) ≠ v by omega, show (935 : Nat) ≠ v by omega,
    show (936 : Nat) ≠ v by omega, ↓reduceIte, nextCutBody_subst _ _ _ _ _ v (by omega), Term.subst]

theorem nextCutState_intro {Γ : List Form} {W posTape wNext wNext0 WNext : Term}
    (hW : TermBelow 800 W) (hp : TermBelow 800 posTape)
    (hwn : TermBelow 800 wNext) (hwn0 : TermBelow 800 wNext0) (hWN : TermBelow 800 WNext)
    (hBody : Prov Γ (nextCutBody W posTape wNext wNext0 WNext)) :
    Prov Γ (NextCutState W posTape) := by
  have hNF : ∀ {t : Term} (v : Nat) (s : Term) (ht : TermBelow 800 t) (hv : 800 ≤ v), t.subst v s = t :=
    fun v s ht hv => term_subst_of_not_free _ v s (termBelow_not_mem ht hv)
  unfold NextCutState
  refine exI 934 wNext _ (safe_of_boundIn_below (lo := 800) (hi := 937)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (nextCutBody_boundIn _ _ _ _ _)))) hwn) ?_
  simp only [Form.ex, Form.subst, show (935 : Nat) ≠ 934 by decide, show (936 : Nat) ≠ 934 by decide, ↓reduceIte,
    nextCutBody_subst _ _ _ _ _ 934 (Or.inr (by decide)), Term.subst,
    hNF 934 wNext hW (by omega), hNF 934 wNext hp (by omega)]
  refine exI 935 wNext0 _ (safe_of_boundIn_below (lo := 800) (hi := 937)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (nextCutBody_boundIn _ _ _ _ _))) hwn0) ?_
  simp only [Form.subst, show (936 : Nat) ≠ 935 by decide, ↓reduceIte,
    nextCutBody_subst _ _ _ _ _ 935 (Or.inr (by decide)), Term.subst,
    hNF 935 wNext0 hW (by omega), hNF 935 wNext0 hp (by omega), hNF 935 wNext0 hwn (by omega)]
  refine exI 936 WNext _ (safe_of_boundIn_below (lo := 800) (hi := 934) (nextCutBody_boundIn _ _ _ _ _) hWN) ?_
  simp only [nextCutBody_subst _ _ _ _ _ 936 (Or.inr (by decide)), Term.subst, ↓reduceIte,
    hNF 936 WNext hW (by omega), hNF 936 WNext hp (by omega), hNF 936 WNext hwn (by omega), hNF 936 WNext hwn0 (by omega)]
  exact hBody

theorem nextCutState_elim {Γ : List Form} (wV w0V WV : Nat) {W posTape : Term} {G : Form}
    (hwV : wV < 800) (hw0V : w0V < 800) (hWV : WV < 800)
    (h12 : wV ≠ w0V) (h13 : wV ≠ WV) (h23 : w0V ≠ WV)
    (hW : TermBelow 800 W) (hp : TermBelow 800 posTape)
    (hnf1 : wV ∉ W.vars ∧ wV ∉ posTape.vars) (hnf2 : w0V ∉ W.vars ∧ w0V ∉ posTape.vars) (hnf3 : WV ∉ W.vars ∧ WV ∉ posTape.vars)
    (hFr1 : FreshInCtx wV Γ) (hFr2 : FreshInCtx w0V Γ) (hFr3 : FreshInCtx WV Γ)
    (hG1 : wV ∉ G.freeVars) (hG2 : w0V ∉ G.freeVars) (hG3 : WV ∉ G.freeVars)
    (hN : Prov Γ (NextCutState W posTape))
    (hBody : Prov (nextCutBody W posTape (.var wV) (.var w0V) (.var WV) :: Γ) G) :
    Prov Γ G := by
  have hRename : Prov [] (.imp (NextCutState W posTape)
      (.ex wV (.ex w0V (.ex WV (nextCutBody W posTape (.var wV) (.var w0V) (.var WV)))))) := by
    let B := nextCutBody W posTape (.var 934) (.var 935) (.var 936)
    let tgt := Form.ex wV (.ex w0V (.ex WV (nextCutBody W posTape (.var wV) (.var w0V) (.var WV))))
    have hTgt_hi : ∀ u, 934 ≤ u → u ≤ 936 → u ∉ tgt.freeVars := fun u h1 h2 => by
      intro hm
      simp only [tgt, Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
      rcases hm with ⟨⟨⟨hb, _⟩, _⟩, _⟩
      simp only [nextCutBody, Form.and, Form.freeVars, List.mem_append] at hb
      rcases hb with h | h | h | h | h | h
      · have := isWord_freeVars _ u h; simp [Term.vars] at this; omega
      · have := isWord_freeVars _ u h; simp [Term.vars] at this; omega
      · rcases rev_freeVars _ _ u h with h' | h' <;> simp [Term.vars] at h' <;> omega
      · rcases app_freeVars _ _ _ u h with h' | h' | h'
        · simp [Term.vars] at h'; omega
        · exact not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]) h'
        · simp [Term.vars] at h'; omega
      · rcases blocks7_freeVars _ _ u h with h' | h'
        · simp [Term.vars] at h'; omega
        · exact termBelow_not_mem hp (by omega) h'
      · rcases candStepWorm_freeVars _ _ u h with h' | h'
        · exact termBelow_not_mem hW (by omega) h'
        · simp [Term.vars] at h'; omega
    have hFrHi : ∀ u, 934 ≤ u → u ≤ 936 → FreshInCtx u [NextCutState W posTape] := fun u h1 h2 =>
      freshInCtx_cons (nextCutState_not_free (termBelow_not_mem hW (by omega)) (termBelow_not_mem hp (by omega))) (freshInCtx_nil _)
    refine impI ?_
    refine exE 934 (hFrHi 934 (by omega) (by omega)) (hTgt_hi 934 (by omega) (by omega)) assumeHead ?_
    refine exE 935 (freshInCtx_cons (not_mem_freeVars_ex_self 935 _) (hFrHi 935 (by omega) (by omega))) (hTgt_hi 935 (by omega) (by omega)) assumeHead ?_
    refine exE 936 (freshInCtx_cons (not_mem_freeVars_ex_self 936 _) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 936 _))) (hFrHi 936 (by omega) (by omega)))) (hTgt_hi 936 (by omega) (by omega)) assumeHead ?_
    let ΔB := B :: .ex 936 B :: .ex 935 (.ex 936 B) :: [NextCutState W posTape]
    have hFrLow : ∀ u, u < 800 → u ∉ W.vars → u ∉ posTape.vars → FreshInCtx u ΔB := fun u hu h1 h2 => by
      have hnb : u ∉ B.freeVars := by
        intro hm; simp only [B, nextCutBody, Form.and, Form.freeVars, List.mem_append] at hm
        rcases hm with h | h | h | h | h | h
        · have := isWord_freeVars _ u h; simp [Term.vars] at this; omega
        · have := isWord_freeVars _ u h; simp [Term.vars] at this; omega
        · rcases rev_freeVars _ _ u h with h' | h' <;> simp [Term.vars] at h' <;> omega
        · rcases app_freeVars _ _ _ u h with h' | h' | h'
          · simp [Term.vars] at h'; omega
          · exact not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]) h'
          · simp [Term.vars] at h'; omega
        · rcases blocks7_freeVars _ _ u h with h' | h'
          · simp [Term.vars] at h'; omega
          · exact h2 h'
        · rcases candStepWorm_freeVars _ _ u h with h' | h'
          · exact h1 h'
          · simp [Term.vars] at h'; omega
      exact freshInCtx_cons hnb (freshInCtx_cons (not_mem_freeVars_ex (Or.inr hnb))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hnb))))
          (freshInCtx_cons (nextCutState_not_free h1 h2) (freshInCtx_nil _))))
    refine exE wV (hFrLow wV hwV hnf1.1 hnf1.2) (not_mem_freeVars_ex_self wV _) (ex_eq_var wV (.var 934) (by simp [Term.vars]; omega)) ?_
    refine exE w0V (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFrLow w0V hw0V hnf2.1 hnf2.2))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self w0V _))) (ex_eq_var w0V (.var 935) (by simp [Term.vars]; omega)) ?_
    refine exE WV (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFrLow WV hWV hnf3.1 hnf3.2)))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self WV _))))) (ex_eq_var WV (.var 936) (by simp [Term.vars]; omega)) ?_
    let ΔF := Form.eq (.var WV) (.var 936) :: Form.eq (.var w0V) (.var 935) :: Form.eq (.var wV) (.var 934) :: ΔB
    have e3 : Prov ΔF (.eq (.var 936) (.var WV)) := eqSymm assumeHead
    have e2 : Prov ΔF (.eq (.var 935) (.var w0V)) := eqSymm (weakHead assumeHead)
    have e1 : Prov ΔF (.eq (.var 934) (.var wV)) := eqSymm (weakHead (weakHead assumeHead))
    have hBd : Prov ΔF B := weakHead (weakHead (weakHead assumeHead))
    have hCandW : Prov ΔF (CandStepWorm W (.var WV)) := by
      have hSub : Prov ΔF ((CandStepWorm W (.var 937)).subst 937 (.var WV)) :=
        eqSubstCtx 937 (.var 936) (.var WV) (CandStepWorm W (.var 937))
          (safe_of_boundIn_outside (candStepWorm_boundIn W (.var 937)) (termOutside_var_ge (by decide)))
          (safe_of_boundIn_outside (candStepWorm_boundIn W (.var 937)) (fun u hu => Or.inl (termBelow_var hWV u hu)))
          e3 (by
            rw [candStepWorm_subst W (.var 937) 937 (Or.inr (Or.inr (by decide))) (.var 936)]
            simp only [Term.subst, ↓reduceIte, term_subst_of_not_free W 937 (.var 936) (termBelow_not_mem hW (by omega))]
            exact andER (andER (andER (andER (andER hBd)))))
      rw [candStepWorm_subst W (.var 937) 937 (Or.inr (Or.inr (by decide))) (.var WV)] at hSub
      simpa only [Term.subst, ↓reduceIte, term_subst_of_not_free W 937 (.var WV) (termBelow_not_mem hW (by omega))] using hSub
    have hNew : Prov ΔF (nextCutBody W posTape (.var wV) (.var w0V) (.var WV)) :=
      andI (isWord_congr (termOutside_var_ge (by decide)) (to900 (termBelow_var hwV)) e1 (andEL hBd))
      (andI (isWord_congr (termOutside_var_ge (by decide)) (to900 (termBelow_var hWV)) e3 (andEL (andER hBd)))
      (andI (rev_congr (termOutside_var_ge (by decide)) (termOutside_var_ge (by decide)) (to900 (termBelow_var hwV)) (to900 (termBelow_var hWV)) e1 e3 (andEL (andER (andER hBd))))
      (andI (app_congr (termOutside_var_ge (by decide)) (to900 (termBelow_consT tb0 tb0)) (termOutside_var_ge (by decide))
              (to900 (termBelow_var hwV)) (to900 (termBelow_consT tb0 tb0)) (to900 (termBelow_var hw0V)) e1 (eqRefl _) e2 (andEL (andER (andER (andER hBd)))))
      (andI (blocks7_congr (termOutside_var_ge (by decide)) (to900 hp) (to900 (termBelow_var hw0V)) (to900 hp) e2 (eqRefl _) (andEL (andER (andER (andER (andER hBd))))))
            hCandW))))
    exact exI_self wV _ (exI_self w0V _ (exI_self WV _ hNew))
  have hEx := impE (ofDerives (Γ := Γ) hRename) hN
  refine exE3 wV w0V WV hFr1 hFr2 hFr3 hG1 hG2 hG3 hEx ?_
  exact impE (weakHead (impI hBody)) assumeHead

/-- Helper formula for the 15-premise canonical positive-cut bridge. -/
def posCanonForm (w W z c ds rz ds0 B rem bB bRem q1 q2 rq1 xc p1 p2 posTape : Term) : Form :=
  .imp (IsWord w) (.imp (Rev w W) (.imp (RepZero z rz) (.imp (App rz (consT (.succ c) ds) w)
  (.imp (IsWord ds) (.imp (App ds (consT .zero .zero) ds0) (.imp (Plan c (consT c .zero) ds0 B rem)
  (.imp (Blocks7 B bB) (.imp (Blocks7 rem bRem) (.imp (Paid7 (.succ z) bB q1 q2)
  (.imp (Rev7 q1 rq1) (.imp (XCount7 q1 xc) (.imp (Push7 q2 (push7 dP bRem) p1)
  (.imp (Push7 rq1 p1 p2) (.imp (PushRun (.num dP) xc p2 posTape) (NextCutState W posTape)))))))))))))))

theorem posCanonForm_boundIn (w W z c ds rz ds0 B rem bB bRem q1 q2 rq1 xc p1 p2 posTape : Term) :
    AllBoundIn 800 937 (posCanonForm w W z c ds rz ds0 B rem bB bRem q1 q2 rq1 xc p1 p2 posTape) :=
  allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
  (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (rev_boundIn _ _))
  (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (repZero_boundIn _ _))
  (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
  (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
  (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
  (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (plan_boundIn _ _ _ _ _))
  (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (blocks7_boundIn _ _))
  (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (blocks7_boundIn _ _))
  (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (paid7_boundIn _ _ _ _))
  (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (rev7_boundIn _ _))
  (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (xCount7_boundIn _ _))
  (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (push7_boundIn _ _ _))
  (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (push7_boundIn _ _ _))
  (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (pushRun_boundIn _ _ _ _))
                  (nextCutState_boundIn _ _)))))))))))))))

theorem posCanonForm_subst (w W z c ds rz ds0 B rem bB bRem q1 q2 rq1 xc p1 p2 posTape : Term)
    (v : Nat) (hv : v < 800 ∨ 937 ≤ v) (s : Term) :
    (posCanonForm w W z c ds rz ds0 B rem bB bRem q1 q2 rq1 xc p1 p2 posTape).subst v s =
      posCanonForm (w.subst v s) (W.subst v s) (z.subst v s) (c.subst v s) (ds.subst v s) (rz.subst v s)
        (ds0.subst v s) (B.subst v s) (rem.subst v s) (bB.subst v s) (bRem.subst v s) (q1.subst v s)
        (q2.subst v s) (rq1.subst v s) (xc.subst v s) (p1.subst v s) (p2.subst v s) (posTape.subst v s) := by
  have hva : v < 900 ∨ 906 ≤ v := by omega
  simp only [posCanonForm, Form.subst, consT_subst, push7_subst, term_subst_num, Term.subst,
    isWord_subst _ v hva, rev_subst _ _ v hva, repZero_subst _ _ v hva, app_subst _ _ _ v hva,
    plan_subst _ _ _ _ _ v hva, blocks7_subst _ _ v hva, paid7_subst _ _ _ _ v hva,
    rev7_subst _ _ v hva, xCount7_subst _ _ v hva, push7_subst_form _ _ _ v hva,
    pushRun_subst _ _ _ _ v hva, nextCutState_subst _ _ v hv]

/-- Core proof of `positive_canonical_pa` on fixed free variables `700..717`. -/
theorem positive_canonical_core :
    Prov [] (posCanonForm (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705)
      (.var 706) (.var 707) (.var 708) (.var 709) (.var 710) (.var 711)
      (.var 712) (.var 713) (.var 714) (.var 715) (.var 716) (.var 717)) := by
  -- 700=w, 701=W, 702=z, 703=c, 704=ds, 705=rz, 706=ds0, 707=B, 708=rem, 709=bB, 710=bRem,
  -- 711=q1, 712=q2, 713=rq1, 714=xc, 715=p1, 716=p2, 717=posTape
  refine impI (impI (impI (impI (impI (impI (impI (impI (impI (impI (impI (impI (impI (impI (impI ?_))))))))))))))
  let Δ0 : List Form := [
    PushRun (.num dP) (.var 714) (.var 716) (.var 717),
    Push7 (.var 713) (.var 715) (.var 716),
    Push7 (.var 712) (push7 dP (.var 710)) (.var 715),
    XCount7 (.var 711) (.var 714),
    Rev7 (.var 711) (.var 713),
    Paid7 (.succ (.var 702)) (.var 709) (.var 711) (.var 712),
    Blocks7 (.var 708) (.var 710),
    Blocks7 (.var 707) (.var 709),
    Plan (.var 703) (consT (.var 703) .zero) (.var 706) (.var 707) (.var 708),
    App (.var 704) (consT .zero .zero) (.var 706),
    IsWord (.var 704),
    App (.var 705) (consT (.succ (.var 703)) (.var 704)) (.var 700),
    RepZero (.var 702) (.var 705),
    Rev (.var 700) (.var 701),
    IsWord (.var 700)]
  have hFr0 : ∀ u, u < 700 → FreshInCtx u Δ0 := fun u hu =>
    freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
    (freshInCtx_cons (xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    (freshInCtx_cons (rev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    (freshInCtx_cons (paid7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    (freshInCtx_cons (plan_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]; omega))
    (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
    (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
    (freshInCtx_cons (repZero_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    (freshInCtx_cons (rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))))))))))))
  have hGNF : ∀ u, u < 700 → u ∉ (NextCutState (.var 701) (.var 717)).freeVars := fun u hu =>
    nextCutState_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
  -- Step 1: `plan_guarded_all` → `600=B', 601=rem', 602=older, 603=highs, 604=highsRev`
  have hExPlan : Prov Δ0 _ := plan_guarded_all 600 601 602 603 604
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (tbv 703) (termBelow_consT (tbv 703) tb0) (tbv 704) (tbv 706)
    ⟨by simp [Term.vars], not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]), by simp [Term.vars], by simp [Term.vars]⟩
    ⟨by simp [Term.vars], not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]), by simp [Term.vars], by simp [Term.vars]⟩
    ⟨by simp [Term.vars], not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]), by simp [Term.vars], by simp [Term.vars]⟩
    ⟨by simp [Term.vars], not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]), by simp [Term.vars], by simp [Term.vars]⟩
    ⟨by simp [Term.vars], not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]), by simp [Term.vars], by simp [Term.vars]⟩
    (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
    (isWord_cons (tbv 703) tb0 isWord_nil)
    (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
  refine exE5 600 601 602 603 604 (hFr0 600 (by omega)) (hFr0 601 (by omega)) (hFr0 602 (by omega)) (hFr0 603 (by omega)) (hFr0 604 (by omega))
    (hGNF 600 (by omega)) (hGNF 601 (by omega)) (hGNF 602 (by omega)) (hGNF 603 (by omega)) (hGNF 604 (by omega)) hExPlan ?_
  let bPl := Form.and (IsWord (.var 602)) (.and (IsWord (.var 603)) (.and (App (.var 602) (consT .zero .zero) (.var 601))
    (.and (Plan (.var 703) (consT (.var 703) .zero) (.var 706) (.var 600) (.var 601))
      (.and (App (.var 603) (.var 602) (.var 704)) (.and (Rev (.var 603) (.var 604))
        (.and (App (.var 604) (consT (.var 703) .zero) (.var 600)) (.and (AllGt (.var 703) (.var 603)) (HeadLe (.var 703) (.var 602)))))))))
  let Δ1 := bPl :: Δ0
  have hFr1 : ∀ u, 605 ≤ u → u < 700 → FreshInCtx u Δ1 := fun u h1 h2 =>
    freshInCtx_cons (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
      (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
      (not_mem_freeVars_and (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]; omega))
      (not_mem_freeVars_and (plan_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (not_mem_freeVars_and (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (not_mem_freeVars_and (rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (not_mem_freeVars_and (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
      (not_mem_freeVars_and (allGt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (headLe_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))))))) (hFr0 u h2)
  -- Basic facts in `Δ1`:
  have hPlUniq : Prov Δ1 (.and (.eq (.var 600) (.var 707)) (.eq (.var 601) (.var 708))) :=
    plan_unique (tbv 703) (termBelow_consT (tbv 703) tb0) (tbv 706) (tbv 600) (tbv 601) (tbv 707) (tbv 708)
      (app_isWord (tbv 704) (termBelow_consT tb0 tb0) (tbv 706) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))) (isWord_cons tb0 tb0 isWord_nil) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
      (andEL (andER (andER (andER assumeHead)))) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
  have hWolder1 : Prov Δ1 (IsWord (.var 602)) := andEL assumeHead
  have hWhighs1 : Prov Δ1 (IsWord (.var 603)) := andEL (andER assumeHead)
  have hAppRem1 : Prov Δ1 (App (.var 602) (consT .zero .zero) (.var 708)) :=
    app_congr (to900v 602) (to900 (termBelow_consT tb0 tb0)) (to900v 601) (to900v 602) (to900 (termBelow_consT tb0 tb0)) (to900v 708)
      (eqRefl _) (eqRefl _) (andER hPlUniq) (andEL (andER (andER assumeHead)))
  have hAppDs1 : Prov Δ1 (App (.var 603) (.var 602) (.var 704)) := andEL (andER (andER (andER (andER assumeHead))))
  have hRevHi1 : Prov Δ1 (Rev (.var 603) (.var 604)) := andEL (andER (andER (andER (andER (andER assumeHead)))))
  have hAppB1 : Prov Δ1 (App (.var 604) (consT (.var 703) .zero) (.var 707)) :=
    app_congr (to900v 604) (to900 (termBelow_consT (tbv 703) tb0)) (to900v 600) (to900v 604) (to900 (termBelow_consT (tbv 703) tb0)) (to900v 707)
      (eqRefl _) (eqRefl _) (andEL hPlUniq) (andEL (andER (andER (andER (andER (andER (andER assumeHead)))))))
  have hAllGtHi1 : Prov Δ1 (AllGt (.var 703) (.var 603)) := andEL (andER (andER (andER (andER (andER (andER (andER assumeHead)))))))
  have hHeadLe1 : Prov Δ1 (HeadLe (.var 703) (.var 602)) := andER (andER (andER (andER (andER (andER (andER (andER assumeHead)))))))
  have hWhighsRev1 : Prov Δ1 (IsWord (.var 604)) := rev_isWord (tbv 603) (tbv 604) hWhighs1 hRevHi1
  have hWB1 : Prov Δ1 (IsWord (.var 707)) := app_isWord (tbv 604) (termBelow_consT (tbv 703) tb0) (tbv 707) hWhighsRev1 (isWord_cons (tbv 703) tb0 isWord_nil) hAppB1
  have hBne1 : Prov Δ1 (.neg (.eq (.var 707) .zero)) := negI (negE (cons_ne_zero (.var 703) .zero)
    (andER (app_eq_nil_800 (tbv 604) (termBelow_consT (tbv 703) tb0)
      (app_congr (to900v 604) (to900 (termBelow_consT (tbv 703) tb0)) (to900v 707) (to900v 604) (to900 (termBelow_consT (tbv 703) tb0)) (to900 tb0) (eqRefl _) (eqRefl _) assumeHead (weakHead hAppB1)))))
  have hWrem1 : Prov Δ1 (IsWord (.var 708)) := app_isWord (tbv 602) (termBelow_consT tb0 tb0) (tbv 708) hWolder1 (isWord_cons tb0 tb0 isWord_nil) hAppRem1
  have hAllGtHR1 : Prov Δ1 (AllGt (.var 703) (.var 604)) := allGt_rev (tbv 703) (tbv 603) (tbv 604) hWhighs1 hRevHi1 hAllGtHi1
  have hDbB1 : Prov Δ1 (Data7 (.var 709)) := blocks7_data7 (tbv 707) (tbv 709) hWB1 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
  have hNzbB1 : Prov Δ1 (Nz7 (.var 709)) := data7_to_nz7 (tbv 709) hDbB1
  have hbBne1 : Prov Δ1 (.neg (.eq (.var 709) .zero)) := blocks7_ne_zero (tbv 707) (tbv 709) hWB1 hBne1 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
  have hDq12_1 : Prov Δ1 (.and (Data7 (.var 711)) (Data7 (.var 712))) :=
    paid7_data7 (termBelow_succ (tbv 702)) (tbv 709) (tbv 711) (tbv 712) hDbB1 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
  have hNzq12_1 : Prov Δ1 (.and (Nz7 (.var 711)) (Nz7 (.var 712))) :=
    paid7_nz7 (termBelow_succ (tbv 702)) (tbv 709) (tbv 711) (tbv 712) hNzbB1 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
  -- Step 2: allocate witnesses `605..614` (`rB, rold, rds, tmpW, rcds, bsum, bsz, old, pred, lB`)
  have hEx605 : Prov Δ1 (.ex 605 (Rev (.var 707) (.var 605))) := rev_total 605 (by decide) (tbv 707) (by simp [Term.vars]) hWB1
  refine exE 605 (hFr1 605 (by omega) (by omega)) (hGNF 605 (by omega)) hEx605 ?_
  let Δ2 := Rev (.var 707) (.var 605) :: Δ1
  have hEx606 : Prov Δ2 (.ex 606 (Rev (.var 602) (.var 606))) := rev_total 606 (by decide) (tbv 602) (by simp [Term.vars]) (weakHead hWolder1)
  refine exE 606 (freshInCtx_cons (rev_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFr1 606 (by omega) (by omega))) (hGNF 606 (by omega)) hEx606 ?_
  let Δ3 := Rev (.var 602) (.var 606) :: Δ2
  have hWrold3 : Prov Δ3 (IsWord (.var 606)) := rev_isWord (tbv 602) (tbv 606) (weakHead (weakHead hWolder1)) assumeHead
  have hEx607 : Prov Δ3 (.ex 607 (App (.var 606) (.var 604) (.var 607))) :=
    app_total 607 (by decide) (tbv 606) (tbv 604) (by simp [Term.vars]) (by simp [Term.vars]) hWrold3
  refine exE 607 (freshInCtx_cons (rev_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_cons (rev_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFr1 607 (by omega) (by omega)))) (hGNF 607 (by omega)) hEx607 ?_
  let Δ4 := App (.var 606) (.var 604) (.var 607) :: Δ3
  have hWrds4 : Prov Δ4 (IsWord (.var 607)) := app_isWord (tbv 606) (tbv 604) (tbv 607) (weakHead hWrold3) (weakHead (weakHead (weakHead hWhighsRev1))) assumeHead
  have hEx608 : Prov Δ4 (.ex 608 (App (.var 607) (consT (.succ (.var 703)) (.var 705)) (.var 608))) :=
    app_total 608 (by decide) (tbv 607) (termBelow_consT (termBelow_succ (tbv 703)) (tbv 705)) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) hWrds4
  refine exE 608 (freshInCtx_cons (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
    (freshInCtx_cons (rev_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_cons (rev_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFr1 608 (by omega) (by omega))))) (hGNF 608 (by omega)) hEx608 ?_
  let Δ5 := App (.var 607) (consT (.succ (.var 703)) (.var 705)) (.var 608) :: Δ4
  have hEx609 : Prov Δ5 (.ex 609 (App (.var 607) (consT (.succ (.var 703)) .zero) (.var 609))) :=
    app_total 609 (by decide) (tbv 607) (termBelow_consT (termBelow_succ (tbv 703)) tb0) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (weakHead hWrds4)
  refine exE 609 (freshInCtx_cons (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
    (freshInCtx_cons (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
    (freshInCtx_cons (rev_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_cons (rev_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFr1 609 (by omega) (by omega)))))) (hGNF 609 (by omega)) hEx609 ?_
  let Δ6 := App (.var 607) (consT (.succ (.var 703)) .zero) (.var 609) :: Δ5
  have hEx610 : Prov Δ6 (.ex 610 (.ex 611 (SumSize (.var 707) (.var 610) (.var 611)))) :=
    sumSize_total 610 611 (by decide) (by decide) (by decide) (tbv 707) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead (weakHead hWB1)))))
  have hFr6 : ∀ u, 610 ≤ u → u < 700 → FreshInCtx u Δ6 := fun u h1 h2 =>
    freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
    (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
    (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    (freshInCtx_cons (rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    (freshInCtx_cons (rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr1 u (by omega) h2)))))
  refine exE2 610 611 (hFr6 610 (by omega) (by omega)) (hFr6 611 (by omega) (by omega)) (hGNF 610 (by omega)) (hGNF 611 (by omega)) hEx610 ?_
  let Δ7 := SumSize (.var 707) (.var 610) (.var 611) :: Δ6
  have hWrB7 : Prov Δ7 (IsWord (.var 605)) := rev_isWord (tbv 707) (tbv 605) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWB1)))))) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
  have hEx612 : Prov Δ7 (.ex 612 (App (.var 605) (.var 602) (.var 612))) :=
    app_total 612 (by decide) (tbv 605) (tbv 602) (by simp [Term.vars]) (by simp [Term.vars]) hWrB7
  refine exE 612 (freshInCtx_cons (sumSize_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (hFr6 612 (by omega) (by omega))) (hGNF 612 (by omega)) hEx612 ?_
  let Δ8 := App (.var 605) (.var 602) (.var 612) :: Δ7
  have hEx613 : Prov Δ8 (.ex 613 (App (.var 606) (.var 707) (.var 613))) :=
    app_total 613 (by decide) (tbv 606) (tbv 707) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead (weakHead hWrold3)))))
  refine exE 613 (freshInCtx_cons (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
    (freshInCtx_cons (sumSize_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (hFr6 613 (by omega) (by omega)))) (hGNF 613 (by omega)) hEx613 ?_
  let Δ9 := App (.var 606) (.var 707) (.var 613) :: Δ8
  have hEx614 : Prov Δ9 (.ex 614 (Len7 (.var 709) (.var 614))) :=
    len7_total 614 (by decide) (tbv 709) (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hNzbB1))))))))
  refine exE 614 (freshInCtx_cons (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
    (freshInCtx_cons (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
    (freshInCtx_cons (sumSize_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (hFr6 614 (by omega) (by omega))))) (hGNF 614 (by omega)) hEx614 ?_
  let Δ10 := Len7 (.var 709) (.var 614) :: Δ9
  have hFr10 : ∀ u, 615 ≤ u → u < 700 → FreshInCtx u Δ10 := fun u h1 h2 =>
    freshInCtx_cons (len7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    (freshInCtx_cons (sumSize_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr6 u (by omega) h2))))
  -- Step 3: apply `clipping_cycle` at `(succ z, B, B, old=612, z)` and unpack `630..638`!
  have hLift1 : ∀ {f : Form}, Prov Δ1 f → Prov Δ10 f := fun h =>
    weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead h))))))))
  have hPosLB : Prov Δ10 (.lt .zero (.var 614)) :=
    len7_pos_of_ne_zero (tbv 709) (tbv 614) (hLift1 hNzbB1) (hLift1 hbBne1) assumeHead
  have hLeClip : Prov Δ10 (.le (.succ (.var 702)) (.add (.var 614) (.var 702))) :=
    leTransCtx (leRwR (.succ (.var 702)) (eqSymm (eqTrans (succAdd .zero (.var 702)) (congrSucc (zeroAdd (.var 702))))) (leRefl (.succ (.var 702))))
      (addLeAddR (.var 702) (succLeOfLt hPosLB))
  have hWold10 : Prov Δ10 (IsWord (.var 612)) :=
    app_isWord (tbv 605) (tbv 602) (tbv 612) (weakHead (weakHead (weakHead hWrB7))) (hLift1 hWolder1) (weakHead (weakHead assumeHead))
  have hClip10 : Prov Δ10 (ClipClaim (.succ (.var 702)) (.var 707) (.var 707) (.var 612) (.var 702)) :=
    clipping_cycle (termBelow_succ (tbv 702)) (tbv 707) (tbv 707) (tbv 612) (tbv 702) (tbv 709) (tbv 614)
      (hLift1 hWB1) (hLift1 hBne1) (hLift1 hWB1) (hLift1 hBne1) hWold10
      (hLift1 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))) assumeHead hLeClip
  refine clipClaim_elim 630 (by decide) (termBelow_succ (tbv 702)) (tbv 707) (tbv 707) (tbv 612) (tbv 702)
    (fun i hi => ⟨by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars]; omega⟩)
    (fun i hi => hFr10 (630 + i) (by omega) (by omega)) (fun i hi => hGNF (630 + i) (by omega)) hClip10 ?_
  -- `630=bB', 631=bB'', 632=tqZ, 633=stream, 634=tk, 635=ext, 636=cand, 637=pred', 638=tsc`
  let Δ11 := clipBody (.succ (.var 702)) (.var 707) (.var 707) (.var 612) (.var 702)
    (.var 630) (.var 631) (.var 632) (.var 633) (.var 634) (.var 635) (.var 636) (.var 637) (.var 638) :: Δ10
  have hFr11 : ∀ u, 615 ≤ u → u ≤ 627 → FreshInCtx u Δ11 := fun u h1 h2 =>
    freshInCtx_cons (by
      intro hm; simp only [clipBody, Form.and, Form.freeVars, List.mem_append] at hm
      rcases hm with h | h | h | h | h | h | h | h | h | h
      · rcases blocks7_freeVars _ _ u h with h' | h' <;> simp [Term.vars] at h' <;> omega
      · rcases blocks7_freeVars _ _ u h with h' | h' <;> simp [Term.vars] at h' <;> omega
      · rcases tile7_freeVars _ _ _ u h with h' | h' | h' <;> simp [Term.vars] at h' <;> omega
      · rcases push7_freeVars _ _ _ u h with h' | h' | h' <;> simp [Term.vars] at h' <;> omega
      · rcases take7_freeVars _ _ _ u h with h' | h' | h' <;> simp [Term.vars] at h' <;> omega
      · rcases extendRev7_freeVars _ _ _ u h with h' | h' | h'
        · simp [Term.vars] at h'; omega
        · rcases mem_consT_vars h' with h' | h' <;> simp [Term.vars] at h' <;> omega
        · simp [Term.vars] at h'; omega
      · rcases rev_freeVars _ _ u h with h' | h' <;> simp [Term.vars] at h' <;> omega
      · rcases rev_freeVars _ _ u h with h' | h' <;> simp [Term.vars] at h' <;> omega
      · rcases tsc_freeVars _ _ _ _ u h with h' | h' | h' | h' <;> simp [Term.vars] at h' <;> omega
      · rcases app_freeVars _ _ _ u h with h' | h' | h' <;> simp [Term.vars] at h' <;> omega) (hFr10 u (by omega) (by omega))
  -- Step 4: connect `634=tk` to `Rev7 q2` via `615=rq2` (`paid7_periodic`), then allocate `616..627`!
  have hEx615 : Prov Δ11 (.ex 615 (Rev7 (.var 712) (.var 615))) :=
    rev7_total 615 (by decide) (tbv 712) (by simp [Term.vars]) (andER (weakHead (hLift1 hNzq12_1)))
  refine exE 615 (hFr11 615 (by omega) (by omega)) (hGNF 615 (by omega)) hEx615 ?_
  let Δ12 := Rev7 (.var 712) (.var 615) :: Δ11
  -- Prove `Data7 634`, `IsWord 635`, `Rev 635 636`, `IsWord 636` in `Δ12`:
  have hCB12 : Prov Δ12 _ := weakHead assumeHead
  have hEq630 : Prov Δ12 (.eq (.var 630) (.var 709)) :=
    blocks7_unique (tbv 707) (tbv 630) (tbv 709) (weakHead (weakHead (hLift1 hWB1))) (andEL hCB12)
      (weakHead (weakHead (hLift1 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
  have hEq631 : Prov Δ12 (.eq (.var 631) (.var 709)) :=
    blocks7_unique (tbv 707) (tbv 631) (tbv 709) (weakHead (weakHead (hLift1 hWB1))) (andEL (andER hCB12))
      (weakHead (weakHead (hLift1 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
  have hTqZ12 : Prov Δ12 (Tile7 (.var 709) (.var 702) (.var 632)) :=
    tile7_congr (to900v 630) (to900v 702) (to900v 632) (to900v 709) (to900v 702) (to900v 632) hEq630 (eqRefl _) (eqRefl _) (andEL (andER (andER hCB12)))
  have hPushStr12 : Prov Δ12 (Push7 (.var 709) (.var 632) (.var 633)) :=
    push7_form_congr (to900v 631) (to900v 632) (to900v 633) (to900v 709) (to900v 632) (to900v 633) hEq631 (eqRefl _) (eqRefl _) (andEL (andER (andER (andER hCB12))))
  have hTileSz12 : Prov Δ12 (Tile7 (.var 709) (.succ (.var 702)) (.var 633)) :=
    tile7_succ (tbv 709) (tbv 702) (tbv 632) (tbv 633) (weakHead (weakHead (hLift1 hNzbB1))) hTqZ12 hPushStr12
  have hDstr12 : Prov Δ12 (Data7 (.var 633)) :=
    tile7_data7 (tbv 709) (termBelow_succ (tbv 702)) (tbv 633) (weakHead (weakHead (hLift1 hDbB1))) hTileSz12
  have hNzStr12 : Prov Δ12 (Nz7 (.var 633)) := data7_to_nz7 (tbv 633) hDstr12
  have hDtk12 : Prov Δ12 (Data7 (.var 634)) :=
    take7_data7 (termBelow_succ (tbv 702)) (tbv 633) (tbv 634) hDstr12 (andEL (andER (andER (andER (andER hCB12)))))
  have hEqRq2 : Prov Δ12 (.eq (.var 615) (.var 634)) :=
    take7_unique (termBelow_succ (tbv 702)) (tbv 633) (tbv 615) (tbv 634) hNzStr12
      (paid7_periodic (termBelow_succ (tbv 702)) (tbv 709) (tbv 711) (tbv 712) (tbv 615) (tbv 633)
        (weakHead (weakHead (hLift1 hNzbB1))) (weakHead (weakHead (hLift1 hbBne1)))
        (weakHead (weakHead (hLift1 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))) assumeHead hTileSz12)
      (andEL (andER (andER (andER (andER hCB12)))))
  have hRevTk12 : Prov Δ12 (Rev7 (.var 634) (.var 712)) :=
    rev7_rev7 (tbv 712) (tbv 634) (andER (weakHead (weakHead (hLift1 hNzq12_1))))
      (rev7_congr (to900v 712) (to900v 615) (to900v 712) (to900v 634) (eqRefl _) hEqRq2 assumeHead)
  have hWextNe12 : Prov Δ12 (.and (IsWord (.var 635)) (.neg (.eq (.var 635) .zero))) :=
    extendRev7_isWord_ne (tbv 634) (termBelow_consT tb0 (tbv 612)) (tbv 635) hDtk12
      (isWord_cons tb0 (tbv 612) (weakHead (weakHead hWold10))) (cons_ne_zero .zero (.var 612))
      (andEL (andER (andER (andER (andER (andER hCB12))))))
  have hWcand12 : Prov Δ12 (IsWord (.var 636)) :=
    rev_isWord (tbv 635) (tbv 636) (andEL hWextNe12) (andEL (andER (andER (andER (andER (andER (andER hCB12)))))))
  -- Allocate `616=rpad`, `617=wNext`, `618=wNext0`, `619=WNext`, `620=rbB`, `621=brB`, `622=oldRem`, `623=bOldRem`, `624=ext0`, `625=bExt0`, `626=bPad`, `627=midTape`!
  have hEx616 : Prov Δ12 (.ex 616 (RepZero (.var 610) (.var 616))) := repZero_total 616 (by decide) (tbv 610) (by simp [Term.vars])
  refine exE 616 (freshInCtx_cons (rev7_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFr11 616 (by omega) (by omega))) (hGNF 616 (by omega)) hEx616 ?_
  let Δ13 := RepZero (.var 610) (.var 616) :: Δ12
  have hWrpad13 : Prov Δ13 (IsWord (.var 616)) := repZero_isWord (tbv 610) (tbv 616) assumeHead
  have hEx617 : Prov Δ13 (.ex 617 (App (.var 616) (.var 635) (.var 617))) := app_total 617 (by decide) (tbv 616) (tbv 635) (by simp [Term.vars]) (by simp [Term.vars]) hWrpad13
  refine exE 617 (freshInCtx_cons (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_cons (rev7_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFr11 617 (by omega) (by omega)))) (hGNF 617 (by omega)) hEx617 ?_
  let Δ14 := App (.var 616) (.var 635) (.var 617) :: Δ13
  have hWwNext14 : Prov Δ14 (IsWord (.var 617)) := app_isWord (tbv 616) (tbv 635) (tbv 617) (weakHead hWrpad13) (andEL (weakHead (weakHead hWextNe12))) assumeHead
  have hEx618 : Prov Δ14 (.ex 618 (App (.var 617) (consT .zero .zero) (.var 618))) :=
    app_total 618 (by decide) (tbv 617) (termBelow_consT tb0 tb0) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) hWwNext14
  refine exE 618 (freshInCtx_cons (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_cons (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_cons (rev7_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFr11 618 (by omega) (by omega))))) (hGNF 618 (by omega)) hEx618 ?_
  let Δ15 := App (.var 617) (consT .zero .zero) (.var 618) :: Δ14
  have hEx619 : Prov Δ15 (.ex 619 (App (.var 636) (.var 616) (.var 619))) :=
    app_total 619 (by decide) (tbv 636) (tbv 616) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead (weakHead hWcand12)))
  have hFr15 : ∀ u, 619 ≤ u → u ≤ 627 → FreshInCtx u Δ15 := fun u h1 h2 =>
    freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]; omega))
    (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    (freshInCtx_cons (repZero_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    (freshInCtx_cons (rev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr11 u (by omega) h2))))
  refine exE 619 (hFr15 619 (by omega) (by omega)) (hGNF 619 (by omega)) hEx619 ?_
  let Δ16 := App (.var 636) (.var 616) (.var 619) :: Δ15
  have hEx620 : Prov Δ16 (.ex 620 (Rev7 (.var 709) (.var 620))) :=
    rev7_total 620 (by decide) (tbv 709) (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (hLift1 hNzbB1)))))))
  refine exE 620 (freshInCtx_cons (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (hFr15 620 (by omega) (by omega))) (hGNF 620 (by omega)) hEx620 ?_
  let Δ17 := Rev7 (.var 709) (.var 620) :: Δ16
  have hEx621 : Prov Δ17 (.ex 621 (Blocks7 (.var 605) (.var 621))) :=
    blocks7_total 621 (by decide) (tbv 605) (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWrB7))))))))))
  refine exE 621 (freshInCtx_cons (rev7_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_cons (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (hFr15 621 (by omega) (by omega)))) (hGNF 621 (by omega)) hEx621 ?_
  let Δ18 := Blocks7 (.var 605) (.var 621) :: Δ17
  have hEx622 : Prov Δ18 (.ex 622 (App (.var 605) (.var 708) (.var 622))) :=
    app_total 622 (by decide) (tbv 605) (tbv 708) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWrB7)))))))))))
  refine exE 622 (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_cons (rev7_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_cons (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (hFr15 622 (by omega) (by omega))))) (hGNF 622 (by omega)) hEx622 ?_
  let Δ19 := App (.var 605) (.var 708) (.var 622) :: Δ18
  have hWoldRem19 : Prov Δ19 (IsWord (.var 622)) :=
    app_isWord (tbv 605) (tbv 708) (tbv 622) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWrB7))))))))))))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (hLift1 hWrem1)))))))))) assumeHead
  have hEx623 : Prov Δ19 (.ex 623 (Blocks7 (.var 622) (.var 623))) := blocks7_total 623 (by decide) (tbv 622) (by simp [Term.vars]) hWoldRem19
  have hFr19 : ∀ u, 623 ≤ u → u ≤ 627 → FreshInCtx u Δ19 := fun u h1 h2 =>
    freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    (freshInCtx_cons (rev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr15 u (by omega) h2))))
  refine exE 623 (hFr19 623 (by omega) (by omega)) (hGNF 623 (by omega)) hEx623 ?_
  let Δ20 := Blocks7 (.var 622) (.var 623) :: Δ19
  have hEx624 : Prov Δ20 (.ex 624 (App (.var 635) (consT .zero .zero) (.var 624))) :=
    app_total 624 (by decide) (tbv 635) (termBelow_consT tb0 tb0) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))
      (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWextNe12)))))))))
  refine exE 624 (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFr19 624 (by omega) (by omega))) (hGNF 624 (by omega)) hEx624 ?_
  let Δ21 := App (.var 635) (consT .zero .zero) (.var 624) :: Δ20
  have hWext0_21 : Prov Δ21 (IsWord (.var 624)) :=
    app_isWord (tbv 635) (termBelow_consT tb0 tb0) (tbv 624) (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWextNe12)))))))))) (isWord_cons tb0 tb0 isWord_nil) assumeHead
  have hEx625 : Prov Δ21 (.ex 625 (Blocks7 (.var 624) (.var 625))) := blocks7_total 625 (by decide) (tbv 624) (by simp [Term.vars]) hWext0_21
  refine exE 625 (freshInCtx_cons (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
    (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFr19 625 (by omega) (by omega)))) (hGNF 625 (by omega)) hEx625 ?_
  let Δ22 := Blocks7 (.var 624) (.var 625) :: Δ21
  have hEx626 : Prov Δ22 (.ex 626 (Blocks7 (.var 616) (.var 626))) :=
    blocks7_total 626 (by decide) (tbv 616) (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWrpad13)))))))))
  refine exE 626 (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
    (freshInCtx_cons (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
    (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFr19 626 (by omega) (by omega))))) (hGNF 626 (by omega)) hEx626 ?_
  let Δ23 := Blocks7 (.var 616) (.var 626) :: Δ22
  have hNzRq1_23 : Prov Δ23 (Nz7 (.var 713)) :=
    rev7_nz7 (tbv 711) (tbv 713) (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (hLift1 hNzq12_1)))))))))))))))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (hLift1 (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))))))))))
  have hEx627 : Prov Δ23 (.ex 627 (Push7 (.var 713) (.var 712) (.var 627))) :=
    push7_total 627 (by decide) (tbv 713) (tbv 712) ⟨by simp [Term.vars], by simp [Term.vars]⟩ hNzRq1_23
  refine exE 627 (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
    (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
    (freshInCtx_cons (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
    (freshInCtx_cons (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFr19 627 (by omega) (by omega)))))) (hGNF 627 (by omega)) hEx627 ?_
  -- Final context `ΔF` with all witnesses in scope!
  let ΔF := Push7 (.var 713) (.var 712) (.var 627) :: Δ23
  have hLift12 : ∀ {f : Form}, Prov Δ12 f → Prov ΔF f := fun h =>
    weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead h)))))))))))
  have hLift1F : ∀ {f : Form}, Prov Δ1 f → Prov ΔF f := fun h => hLift12 (weakHead (weakHead (hLift1 h)))
  have hLift0F : ∀ {f : Form}, Prov Δ0 f → Prov ΔF f := fun h => hLift1F (weakHead h)
  -- Local handles in `ΔF`:
  have fMidTape : Prov ΔF (Push7 (.var 713) (.var 712) (.var 627)) := assumeHead
  have fBPad : Prov ΔF (Blocks7 (.var 616) (.var 626)) := weakHead assumeHead
  have fBExt0 : Prov ΔF (Blocks7 (.var 624) (.var 625)) := weakHead (weakHead assumeHead)
  have fAppExt0 : Prov ΔF (App (.var 635) (consT .zero .zero) (.var 624)) := weakHead (weakHead (weakHead assumeHead))
  have fBOldRem : Prov ΔF (Blocks7 (.var 622) (.var 623)) := weakHead (weakHead (weakHead (weakHead assumeHead)))
  have fAppOldRem : Prov ΔF (App (.var 605) (.var 708) (.var 622)) := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
  have fBrB : Prov ΔF (Blocks7 (.var 605) (.var 621)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
  have fRbB : Prov ΔF (Rev7 (.var 709) (.var 620)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
  have fAppWN : Prov ΔF (App (.var 636) (.var 616) (.var 619)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
  have fAppWn0 : Prov ΔF (App (.var 617) (consT .zero .zero) (.var 618)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
  have fAppWn : Prov ΔF (App (.var 616) (.var 635) (.var 617)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
  have fRpad : Prov ΔF (RepZero (.var 610) (.var 616)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
  have fCB : Prov ΔF _ := hLift12 hCB12
  have fAppPred : Prov ΔF (App (.var 606) (.var 707) (.var 613)) := hLift12 (weakHead (weakHead (weakHead assumeHead)))
  have fAppOld : Prov ΔF (App (.var 605) (.var 602) (.var 612)) := hLift12 (weakHead (weakHead (weakHead (weakHead assumeHead))))
  have fSumB : Prov ΔF (SumSize (.var 707) (.var 610) (.var 611)) := hLift12 (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
  have fAppRcds : Prov ΔF (App (.var 607) (consT (.succ (.var 703)) .zero) (.var 609)) := hLift12 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
  have fAppTmpW : Prov ΔF (App (.var 607) (consT (.succ (.var 703)) (.var 705)) (.var 608)) := hLift12 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
  have fAppRds : Prov ΔF (App (.var 606) (.var 604) (.var 607)) := hLift12 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
  have fRevOld : Prov ΔF (Rev (.var 602) (.var 606)) := hLift12 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
  have fRevB : Prov ΔF (Rev (.var 707) (.var 605)) := hLift12 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
  -- Handles from `Δ0`:
  have fPosTape : Prov ΔF (PushRun (.num dP) (.var 714) (.var 716) (.var 717)) := hLift0F assumeHead
  have fP2 : Prov ΔF (Push7 (.var 713) (.var 715) (.var 716)) := hLift0F (weakHead assumeHead)
  have fP1 : Prov ΔF (Push7 (.var 712) (push7 dP (.var 710)) (.var 715)) := hLift0F (weakHead (weakHead assumeHead))
  have fXc : Prov ΔF (XCount7 (.var 711) (.var 714)) := hLift0F (weakHead (weakHead (weakHead assumeHead)))
  have fRevQ1 : Prov ΔF (Rev7 (.var 711) (.var 713)) := hLift0F (weakHead (weakHead (weakHead (weakHead assumeHead))))
  have fPaid : Prov ΔF (Paid7 (.succ (.var 702)) (.var 709) (.var 711) (.var 712)) := hLift0F (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
  have fBRem : Prov ΔF (Blocks7 (.var 708) (.var 710)) := hLift0F (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
  have fBB : Prov ΔF (Blocks7 (.var 707) (.var 709)) := hLift0F (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
  have fWds : Prov ΔF (IsWord (.var 704)) := hLift0F (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
  have fAppW : Prov ΔF (App (.var 705) (consT (.succ (.var 703)) (.var 704)) (.var 700)) := hLift0F (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
  have fRz : Prov ΔF (RepZero (.var 702) (.var 705)) := hLift0F (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
  have fRevW : Prov ΔF (Rev (.var 700) (.var 701)) := hLift0F (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))))
  have fWw : Prov ΔF (IsWord (.var 700)) := hLift0F (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))))
  -- A. Prove `App rds (consT (succ c) rz) W`!
  have fRevDs : Prov ΔF (Rev (.var 704) (.var 607)) :=
    rev_app (tbv 603) (tbv 602) (tbv 704) (tbv 604) (tbv 606) (tbv 607)
      (hLift1F hWhighs1) (hLift1F hWolder1) (hLift1F hAppDs1) (hLift1F hRevHi1) fRevOld fAppRds
  have fRevCds : Prov ΔF (Rev (consT (.succ (.var 703)) (.var 704)) (.var 609)) :=
    rev_cons (termBelow_succ (tbv 703)) (tbv 704) (tbv 607) (tbv 609) fWds fRevDs fAppRcds
  have fAppRcdsRz : Prov ΔF (App (.var 609) (.var 705) (.var 608)) :=
    app_assoc_rev (tbv 607) (termBelow_consT (termBelow_succ (tbv 703)) tb0) (tbv 705) (tbv 609)
      (termBelow_consT (termBelow_succ (tbv 703)) (tbv 705)) (tbv 608)
      fAppRcds (app_cons (termBelow_succ (tbv 703)) tb0 (tbv 705) (tbv 705) (app_nil (tbv 705))) fAppTmpW
  have fRevTmpW : Prov ΔF (Rev (.var 700) (.var 608)) :=
    rev_app (tbv 705) (termBelow_consT (termBelow_succ (tbv 703)) (tbv 704)) (tbv 700) (tbv 705) (tbv 609) (tbv 608)
      (repZero_isWord (tbv 702) (tbv 705) fRz) (isWord_cons (termBelow_succ (tbv 703)) (tbv 704) fWds)
      fAppW (repZero_rev (tbv 702) (tbv 705) fRz) fRevCds fAppRcdsRz
  have fAppWFinal : Prov ΔF (App (.var 607) (consT (.succ (.var 703)) (.var 705)) (.var 701)) :=
    app_congr (to900v 607) (to900 (termBelow_consT (termBelow_succ (tbv 703)) (tbv 705))) (to900v 608)
      (to900v 607) (to900 (termBelow_consT (termBelow_succ (tbv 703)) (tbv 705))) (to900v 701)
      (eqRefl _) (eqRefl _) (rev_unique (tbv 700) (tbv 608) (tbv 701) fWw fRevTmpW fRevW) fAppTmpW
  -- B. Prove `App pred tsc cand`!
  have fRevOldPred : Prov ΔF (Rev (.var 612) (.var 613)) :=
    rev_app (tbv 605) (tbv 602) (tbv 612) (tbv 707) (tbv 606) (tbv 613)
      (rev_isWord (tbv 707) (tbv 605) (hLift1F hWB1) fRevB) (hLift1F hWolder1) fAppOld
      (rev_rev (tbv 707) (tbv 605) (hLift1F hWB1) fRevB) fRevOld fAppPred
  have fEqPred : Prov ΔF (.eq (.var 637) (.var 613)) :=
    rev_unique (tbv 612) (tbv 637) (tbv 613) (hLift12 (weakHead (weakHead hWold10)))
      (andEL (andER (andER (andER (andER (andER (andER (andER fCB)))))))) fRevOldPred
  have fAppCand : Prov ΔF (App (.var 613) (.var 638) (.var 636)) :=
    app_congr (to900v 637) (to900v 638) (to900v 636) (to900v 613) (to900v 638) (to900v 636)
      fEqPred (eqRefl _) (eqRefl _) (andER (andER (andER (andER (andER (andER (andER (andER (andER fCB)))))))))
  -- C. Prove `CandStepWorm W WNext`, `IsWord wNext`, `IsWord WNext`, `Rev wNext WNext`!
  have fCandStep : Prov ΔF (CandStepWorm (.var 701) (.var 619)) :=
    candStepWorm_intro (tbv 701) (tbv 619) (tbv 702) (tbv 703) (tbv 607) (tbv 606) (tbv 604) (tbv 707)
      (tbv 705) (tbv 613) (tbv 638) (tbv 636) (tbv 610) (tbv 611) (tbv 616) (tbv 602)
      (andI (hLift1F hWolder1) (andI (hLift1F hWhighsRev1) (andI fRevOld (andI (hLift1F hHeadLe1)
        (andI (hLift1F hAllGtHR1) (andI fRz (andI fAppRds (andI fAppWFinal
          (andI (hLift1F hAppB1) (andI fAppPred (andI (andEL (andER (andER (andER (andER (andER (andER (andER (andER fCB)))))))))
            (andI fAppCand (andI fSumB (andI fRpad fAppWN))))))))))))))
  have fWwNext : Prov ΔF (IsWord (.var 617)) :=
    app_isWord (tbv 616) (tbv 635) (tbv 617) (repZero_isWord (tbv 610) (tbv 616) fRpad) (andEL (hLift12 hWextNe12)) fAppWn
  have fWWN : Prov ΔF (IsWord (.var 619)) :=
    app_isWord (tbv 636) (tbv 616) (tbv 619) (hLift12 hWcand12) (repZero_isWord (tbv 610) (tbv 616) fRpad) fAppWN
  have fRevNext : Prov ΔF (Rev (.var 617) (.var 619)) :=
    rev_app (tbv 616) (tbv 635) (tbv 617) (tbv 616) (tbv 636) (tbv 619)
      (repZero_isWord (tbv 610) (tbv 616) fRpad) (andEL (hLift12 hWextNe12)) fAppWn
      (repZero_rev (tbv 610) (tbv 616) fRpad) (andEL (andER (andER (andER (andER (andER (andER fCB))))))) fAppWN
  -- D. Prove `Blocks7 wNext0 posTape`!
  have fEqXc : Prov ΔF (.eq (.var 610) (.var 714)) :=
    xCount7_unique (tbv 711) (tbv 610) (tbv 714) (andEL (hLift1F hDq12_1))
      (paid7_xcount7 (termBelow_succ (tbv 702)) (tbv 709) (tbv 711) (tbv 712) (tbv 610) (hLift1F hDbB1) fPaid
        (blocks7_xcount7 (tbv 707) (tbv 610) (tbv 611) (tbv 709) (hLift1F hWB1) fSumB fBB)) fXc
  have fPushQ2Rb : Prov ΔF (Push7 (.var 712) (.var 620) (.var 627)) :=
    paid7_tape (termBelow_succ (tbv 702)) (tbv 709) (tbv 711) (tbv 712) (tbv 620) (tbv 713) (tbv 627)
      (hLift1F hNzbB1) fPaid fRbB fRevQ1 fMidTape
  have fPushMidP2 : Prov ΔF (Push7 (.var 627) (push7 dP (.var 710)) (.var 716)) :=
    push7_assoc (tbv 713) (tbv 712) (termBelow_push7 dP (tbv 710)) (tbv 627) (tbv 715) (tbv 716)
      (weakHead hNzRq1_23) fMidTape fP1 fP2
  have fPushBrB : Prov ΔF (Push7 (.var 621) (.var 710) (.var 623)) :=
    blocks7_app (tbv 605) (tbv 708) (tbv 622) (tbv 621) (tbv 710) (tbv 623)
      (rev_isWord (tbv 707) (tbv 605) (hLift1F hWB1) fRevB) (hLift1F hWrem1) fAppOldRem fBrB fBRem fBOldRem
  have fRevBlocksB : Prov ΔF (Push7 (.var 620) (push7 dP .zero) (push7 dP (.var 621))) :=
    blocks7_rev (tbv 707) (tbv 605) (tbv 709) (tbv 621) (tbv 620) (hLift1F hWB1) fRevB fBB fBrB fRbB
  have fNzRbB : Prov ΔF (Nz7 (.var 620)) := rev7_nz7 (tbv 709) (tbv 620) (hLift1F hNzbB1) fRbB
  have fPushRbB : Prov ΔF (Push7 (.var 620) (push7 dP (.var 710)) (push7 dP (.var 623))) :=
    push7_assoc_rev (tbv 620) (termBelow_push7 dP tb0) (tbv 710) (termBelow_push7 dP (tbv 621)) (termBelow_push7 dP (tbv 710)) (termBelow_push7 dP (tbv 623))
      fNzRbB (nz7_cons (termBelow_num 800 dP) tb0 (zero_lt_num (by decide)) (num_lt_radix (by decide)) nz7_nil)
      fRevBlocksB (push7_cons_num (by decide) (by decide) tb0 (tbv 710) (tbv 710) (push7_nil (tbv 710)))
      (push7_cons_num (by decide) (by decide) (tbv 621) (tbv 710) (tbv 623) fPushBrB)
  have fPushQ2P2 : Prov ΔF (Push7 (.var 712) (push7 dP (.var 623)) (.var 716)) :=
    push7_assoc_rev (tbv 712) (tbv 620) (termBelow_push7 dP (tbv 710)) (tbv 627) (termBelow_push7 dP (tbv 623)) (tbv 716)
      (andER (hLift1F hNzq12_1)) fNzRbB fPushQ2Rb fPushRbB fPushMidP2
  have fAppOld0 : Prov ΔF (App (.var 612) (consT .zero .zero) (.var 622)) :=
    app_assoc_rev (tbv 605) (tbv 602) (termBelow_consT tb0 tb0) (tbv 612) (tbv 708) (tbv 622)
      fAppOld (hLift1F hAppRem1) fAppOldRem
  have fExt0 : Prov ΔF (ExtendRev7 (.var 634) (consT .zero (.var 622)) (.var 624)) :=
    extendRev7_retains (tbv 634) (termBelow_consT tb0 (tbv 612)) (termBelow_consT tb0 tb0) (termBelow_consT tb0 (tbv 622)) (tbv 635) (tbv 624)
      (hLift12 hDtk12) (isWord_cons tb0 (tbv 612) (hLift12 (weakHead (weakHead hWold10)))) (cons_ne_zero .zero (.var 612))
      (app_cons tb0 (tbv 612) (termBelow_consT tb0 tb0) (tbv 622) fAppOld0)
      (andEL (andER (andER (andER (andER (andER fCB)))))) fAppExt0
  have fPushQ2Ext0 : Prov ΔF (Push7 (.var 712) (push7 dP (.var 623)) (.var 625)) :=
    extendRev7_blocks7 (tbv 634) (termBelow_consT tb0 (tbv 622)) (tbv 624) (tbv 712) (termBelow_push7 dP (tbv 623)) (tbv 625)
      (hLift12 hDtk12) (isWord_cons tb0 (tbv 622) (weakHead (weakHead (weakHead (weakHead (weakHead hWoldRem19))))))
      (cons_ne_zero .zero (.var 622)) fExt0 (hLift12 hRevTk12) (blocks7_cons_zero (tbv 622) (tbv 623) fBOldRem) fBExt0
  have fBExt0P2 : Prov ΔF (Blocks7 (.var 624) (.var 716)) :=
    blocks7_congr (to900v 624) (to900v 625) (to900v 624) (to900v 716) (eqRefl _)
      (push7_unique (tbv 712) (termBelow_push7 dP (tbv 623)) (tbv 625) (tbv 716) (andER (hLift1F hNzq12_1)) fPushQ2Ext0 fPushQ2P2) fBExt0
  have fRunBPad : Prov ΔF (PushRun (.num dP) (.var 610) .zero (.var 626)) :=
    blocks7_repZero (tbv 610) (tbv 616) (tbv 626) fRpad fBPad
  have fPushPadPos : Prov ΔF (Push7 (.var 626) (.var 716) (.var 717)) :=
    push7_pushRun (termBelow_num 800 dP) (tbv 610) (tbv 626) (tbv 716) (tbv 717)
      (zero_lt_num (by decide)) (num_lt_radix (by decide)) fRunBPad
      (pushRun_congr (to900 (termBelow_num 800 dP)) (to900v 714) (to900v 716) (to900v 717)
        (to900 (termBelow_num 800 dP)) (to900v 610) (to900v 716) (to900v 717) (eqRefl _) (eqSymm fEqXc) (eqRefl _) (eqRefl _) fPosTape)
  have fAppRpadExt0 : Prov ΔF (App (.var 616) (.var 624) (.var 618)) :=
    app_assoc_800 (tbv 616) (tbv 635) (termBelow_consT tb0 tb0) (tbv 617) (tbv 624) (tbv 618) fAppWn fAppWn0 fAppExt0
  have fBPosTape : Prov ΔF (Blocks7 (.var 618) (.var 717)) :=
    blocks7_app_out (tbv 616) (tbv 624) (tbv 618) (tbv 626) (tbv 716) (tbv 717)
      (repZero_isWord (tbv 610) (tbv 616) fRpad) (weakHead (weakHead (weakHead hWext0_21))) fAppRpadExt0 fBPad fBExt0P2 fPushPadPos
  exact nextCutState_intro (tbv 701) (tbv 717) (tbv 617) (tbv 618) (tbv 619)
    (andI fWwNext (andI fWWN (andI fRevNext (andI fAppWn0 (andI fBPosTape fCandStep)))))

/-- Generic closed-variable instantiation helper: replaces free variable `x` with `s` in a closed proof
    whose bound variables are all in `[800, hi)` (`s` outside `[800, hi)`). -/
theorem inst_var_outside {x hi : Nat} {s : Term} {f : Form}
    (hB : AllBoundIn 800 hi f) (hs : TermOutside 800 hi s) (h : Prov [] f) :
    Prov [] (f.subst x s) :=
  allE x s f (safe_of_boundIn_outside hB hs) (allI x (freshInCtx_nil x) h)

/-- Canonical positive-cut theorem inside `BeeperPA.Spec.PA` (`Word.lean` `positive_canonical`):
    for arbitrary `TermBelow 800` terms satisfying the positive-cut plan, paid queue, and output tape
    relations, constructs `(wNext, wNext0, WNext)` with `Rev wNext WNext ∧ CandStepWorm W WNext ∧
    Blocks7 (wNext ++ [0]) posTape`. -/
theorem positive_canonical_pa {Γ : List Form}
    {w W z c ds rz ds0 B rem bB bRem q1 q2 rq1 xc p1 p2 posTape : Term}
    (hw : TermBelow 800 w) (hW : TermBelow 800 W) (hz : TermBelow 800 z) (hc : TermBelow 800 c)
    (hds : TermBelow 800 ds) (hrz : TermBelow 800 rz) (hds0 : TermBelow 800 ds0) (hB : TermBelow 800 B)
    (hrem : TermBelow 800 rem) (hbB : TermBelow 800 bB) (hbRem : TermBelow 800 bRem) (hq1 : TermBelow 800 q1)
    (hq2 : TermBelow 800 q2) (hrq1 : TermBelow 800 rq1) (hxc : TermBelow 800 xc) (hp1 : TermBelow 800 p1)
    (hp2 : TermBelow 800 p2) (hpos : TermBelow 800 posTape)
    (hWw : Prov Γ (IsWord w)) (hRevW : Prov Γ (Rev w W)) (hRz : Prov Γ (RepZero z rz))
    (hAppW : Prov Γ (App rz (consT (.succ c) ds) w)) (hWds : Prov Γ (IsWord ds))
    (hAppDs0 : Prov Γ (App ds (consT .zero .zero) ds0)) (hPlan : Prov Γ (Plan c (consT c .zero) ds0 B rem))
    (hBB : Prov Γ (Blocks7 B bB)) (hBRem : Prov Γ (Blocks7 rem bRem))
    (hPaid : Prov Γ (Paid7 (.succ z) bB q1 q2)) (hRevQ1 : Prov Γ (Rev7 q1 rq1))
    (hXc : Prov Γ (XCount7 q1 xc)) (hP1 : Prov Γ (Push7 q2 (push7 dP bRem) p1))
    (hP2 : Prov Γ (Push7 rq1 p1 p2)) (hPosTape : Prov Γ (PushRun (.num dP) xc p2 posTape)) :
    Prov Γ (NextCutState W posTape) := by
  -- Step 1: bounce `700..717 ↦ 940..957` (outside `[800, 937)`), then instantiate `940..957 ↦ w..posTape` (`TermBelow 800`)!
  have bStep : ∀ {v y : Nat} {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 : Term},
      (v < 800 ∨ 937 ≤ v) → 937 ≤ y →
      Prov [] (posCanonForm t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17) →
      Prov [] (posCanonForm (t0.subst v (.var y)) (t1.subst v (.var y)) (t2.subst v (.var y)) (t3.subst v (.var y))
        (t4.subst v (.var y)) (t5.subst v (.var y)) (t6.subst v (.var y)) (t7.subst v (.var y)) (t8.subst v (.var y))
        (t9.subst v (.var y)) (t10.subst v (.var y)) (t11.subst v (.var y)) (t12.subst v (.var y)) (t13.subst v (.var y))
        (t14.subst v (.var y)) (t15.subst v (.var y)) (t16.subst v (.var y)) (t17.subst v (.var y))) := by
    intro v y t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 hv hy h
    have h' := inst_var_outside (x := v) (hi := 937) (s := .var y) (posCanonForm_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (termOutside_var_ge hy) h
    rwa [posCanonForm_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v hv] at h'
  have iStep : ∀ {v : Nat} {s t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 : Term},
      937 ≤ v → TermBelow 800 s →
      Prov [] (posCanonForm t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17) →
      Prov [] (posCanonForm (t0.subst v s) (t1.subst v s) (t2.subst v s) (t3.subst v s)
        (t4.subst v s) (t5.subst v s) (t6.subst v s) (t7.subst v s) (t8.subst v s)
        (t9.subst v s) (t10.subst v s) (t11.subst v s) (t12.subst v s) (t13.subst v s)
        (t14.subst v s) (t15.subst v s) (t16.subst v s) (t17.subst v s)) := by
    intro v s t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 hv hs h
    have h' := inst_var_outside (x := v) (hi := 937) (s := s) (posCanonForm_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (fun u hu => Or.inl (hs u hu)) h
    rwa [posCanonForm_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v (Or.inr hv)] at h'
  have h00 := positive_canonical_core
  have h01 := bStep (v := 700) (y := 940) (Or.inl (by decide)) (by decide) h00; simp only [Term.subst, ↓reduceIte, show (701:Nat)≠700 by decide, show (702:Nat)≠700 by decide, show (703:Nat)≠700 by decide, show (704:Nat)≠700 by decide, show (705:Nat)≠700 by decide, show (706:Nat)≠700 by decide, show (707:Nat)≠700 by decide, show (708:Nat)≠700 by decide, show (709:Nat)≠700 by decide, show (710:Nat)≠700 by decide, show (711:Nat)≠700 by decide, show (712:Nat)≠700 by decide, show (713:Nat)≠700 by decide, show (714:Nat)≠700 by decide, show (715:Nat)≠700 by decide, show (716:Nat)≠700 by decide, show (717:Nat)≠700 by decide] at h01
  have h02 := bStep (v := 701) (y := 941) (Or.inl (by decide)) (by decide) h01; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠701 by decide, show (702:Nat)≠701 by decide, show (703:Nat)≠701 by decide, show (704:Nat)≠701 by decide, show (705:Nat)≠701 by decide, show (706:Nat)≠701 by decide, show (707:Nat)≠701 by decide, show (708:Nat)≠701 by decide, show (709:Nat)≠701 by decide, show (710:Nat)≠701 by decide, show (711:Nat)≠701 by decide, show (712:Nat)≠701 by decide, show (713:Nat)≠701 by decide, show (714:Nat)≠701 by decide, show (715:Nat)≠701 by decide, show (716:Nat)≠701 by decide, show (717:Nat)≠701 by decide] at h02
  have h03 := bStep (v := 702) (y := 942) (Or.inl (by decide)) (by decide) h02; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠702 by decide, show (941:Nat)≠702 by decide, show (703:Nat)≠702 by decide, show (704:Nat)≠702 by decide, show (705:Nat)≠702 by decide, show (706:Nat)≠702 by decide, show (707:Nat)≠702 by decide, show (708:Nat)≠702 by decide, show (709:Nat)≠702 by decide, show (710:Nat)≠702 by decide, show (711:Nat)≠702 by decide, show (712:Nat)≠702 by decide, show (713:Nat)≠702 by decide, show (714:Nat)≠702 by decide, show (715:Nat)≠702 by decide, show (716:Nat)≠702 by decide, show (717:Nat)≠702 by decide] at h03
  have h04 := bStep (v := 703) (y := 943) (Or.inl (by decide)) (by decide) h03; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠703 by decide, show (941:Nat)≠703 by decide, show (942:Nat)≠703 by decide, show (704:Nat)≠703 by decide, show (705:Nat)≠703 by decide, show (706:Nat)≠703 by decide, show (707:Nat)≠703 by decide, show (708:Nat)≠703 by decide, show (709:Nat)≠703 by decide, show (710:Nat)≠703 by decide, show (711:Nat)≠703 by decide, show (712:Nat)≠703 by decide, show (713:Nat)≠703 by decide, show (714:Nat)≠703 by decide, show (715:Nat)≠703 by decide, show (716:Nat)≠703 by decide, show (717:Nat)≠703 by decide] at h04
  have h05 := bStep (v := 704) (y := 944) (Or.inl (by decide)) (by decide) h04; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠704 by decide, show (941:Nat)≠704 by decide, show (942:Nat)≠704 by decide, show (943:Nat)≠704 by decide, show (705:Nat)≠704 by decide, show (706:Nat)≠704 by decide, show (707:Nat)≠704 by decide, show (708:Nat)≠704 by decide, show (709:Nat)≠704 by decide, show (710:Nat)≠704 by decide, show (711:Nat)≠704 by decide, show (712:Nat)≠704 by decide, show (713:Nat)≠704 by decide, show (714:Nat)≠704 by decide, show (715:Nat)≠704 by decide, show (716:Nat)≠704 by decide, show (717:Nat)≠704 by decide] at h05
  have h06 := bStep (v := 705) (y := 945) (Or.inl (by decide)) (by decide) h05; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠705 by decide, show (941:Nat)≠705 by decide, show (942:Nat)≠705 by decide, show (943:Nat)≠705 by decide, show (944:Nat)≠705 by decide, show (706:Nat)≠705 by decide, show (707:Nat)≠705 by decide, show (708:Nat)≠705 by decide, show (709:Nat)≠705 by decide, show (710:Nat)≠705 by decide, show (711:Nat)≠705 by decide, show (712:Nat)≠705 by decide, show (713:Nat)≠705 by decide, show (714:Nat)≠705 by decide, show (715:Nat)≠705 by decide, show (716:Nat)≠705 by decide, show (717:Nat)≠705 by decide] at h06
  have h07 := bStep (v := 706) (y := 946) (Or.inl (by decide)) (by decide) h06; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠706 by decide, show (941:Nat)≠706 by decide, show (942:Nat)≠706 by decide, show (943:Nat)≠706 by decide, show (944:Nat)≠706 by decide, show (945:Nat)≠706 by decide, show (707:Nat)≠706 by decide, show (708:Nat)≠706 by decide, show (709:Nat)≠706 by decide, show (710:Nat)≠706 by decide, show (711:Nat)≠706 by decide, show (712:Nat)≠706 by decide, show (713:Nat)≠706 by decide, show (714:Nat)≠706 by decide, show (715:Nat)≠706 by decide, show (716:Nat)≠706 by decide, show (717:Nat)≠706 by decide] at h07
  have h08 := bStep (v := 707) (y := 947) (Or.inl (by decide)) (by decide) h07; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠707 by decide, show (941:Nat)≠707 by decide, show (942:Nat)≠707 by decide, show (943:Nat)≠707 by decide, show (944:Nat)≠707 by decide, show (945:Nat)≠707 by decide, show (946:Nat)≠707 by decide, show (708:Nat)≠707 by decide, show (709:Nat)≠707 by decide, show (710:Nat)≠707 by decide, show (711:Nat)≠707 by decide, show (712:Nat)≠707 by decide, show (713:Nat)≠707 by decide, show (714:Nat)≠707 by decide, show (715:Nat)≠707 by decide, show (716:Nat)≠707 by decide, show (717:Nat)≠707 by decide] at h08
  have h09 := bStep (v := 708) (y := 948) (Or.inl (by decide)) (by decide) h08; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠708 by decide, show (941:Nat)≠708 by decide, show (942:Nat)≠708 by decide, show (943:Nat)≠708 by decide, show (944:Nat)≠708 by decide, show (945:Nat)≠708 by decide, show (946:Nat)≠708 by decide, show (947:Nat)≠708 by decide, show (709:Nat)≠708 by decide, show (710:Nat)≠708 by decide, show (711:Nat)≠708 by decide, show (712:Nat)≠708 by decide, show (713:Nat)≠708 by decide, show (714:Nat)≠708 by decide, show (715:Nat)≠708 by decide, show (716:Nat)≠708 by decide, show (717:Nat)≠708 by decide] at h09
  have h10 := bStep (v := 709) (y := 949) (Or.inl (by decide)) (by decide) h09; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠709 by decide, show (941:Nat)≠709 by decide, show (942:Nat)≠709 by decide, show (943:Nat)≠709 by decide, show (944:Nat)≠709 by decide, show (945:Nat)≠709 by decide, show (946:Nat)≠709 by decide, show (947:Nat)≠709 by decide, show (948:Nat)≠709 by decide, show (710:Nat)≠709 by decide, show (711:Nat)≠709 by decide, show (712:Nat)≠709 by decide, show (713:Nat)≠709 by decide, show (714:Nat)≠709 by decide, show (715:Nat)≠709 by decide, show (716:Nat)≠709 by decide, show (717:Nat)≠709 by decide] at h10
  have h11 := bStep (v := 710) (y := 950) (Or.inl (by decide)) (by decide) h10; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠710 by decide, show (941:Nat)≠710 by decide, show (942:Nat)≠710 by decide, show (943:Nat)≠710 by decide, show (944:Nat)≠710 by decide, show (945:Nat)≠710 by decide, show (946:Nat)≠710 by decide, show (947:Nat)≠710 by decide, show (948:Nat)≠710 by decide, show (949:Nat)≠710 by decide, show (711:Nat)≠710 by decide, show (712:Nat)≠710 by decide, show (713:Nat)≠710 by decide, show (714:Nat)≠710 by decide, show (715:Nat)≠710 by decide, show (716:Nat)≠710 by decide, show (717:Nat)≠710 by decide] at h11
  have h12 := bStep (v := 711) (y := 951) (Or.inl (by decide)) (by decide) h11; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠711 by decide, show (941:Nat)≠711 by decide, show (942:Nat)≠711 by decide, show (943:Nat)≠711 by decide, show (944:Nat)≠711 by decide, show (945:Nat)≠711 by decide, show (946:Nat)≠711 by decide, show (947:Nat)≠711 by decide, show (948:Nat)≠711 by decide, show (949:Nat)≠711 by decide, show (950:Nat)≠711 by decide, show (712:Nat)≠711 by decide, show (713:Nat)≠711 by decide, show (714:Nat)≠711 by decide, show (715:Nat)≠711 by decide, show (716:Nat)≠711 by decide, show (717:Nat)≠711 by decide] at h12
  have h13 := bStep (v := 712) (y := 952) (Or.inl (by decide)) (by decide) h12; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠712 by decide, show (941:Nat)≠712 by decide, show (942:Nat)≠712 by decide, show (943:Nat)≠712 by decide, show (944:Nat)≠712 by decide, show (945:Nat)≠712 by decide, show (946:Nat)≠712 by decide, show (947:Nat)≠712 by decide, show (948:Nat)≠712 by decide, show (949:Nat)≠712 by decide, show (950:Nat)≠712 by decide, show (951:Nat)≠712 by decide, show (713:Nat)≠712 by decide, show (714:Nat)≠712 by decide, show (715:Nat)≠712 by decide, show (716:Nat)≠712 by decide, show (717:Nat)≠712 by decide] at h13
  have h14 := bStep (v := 713) (y := 953) (Or.inl (by decide)) (by decide) h13; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠713 by decide, show (941:Nat)≠713 by decide, show (942:Nat)≠713 by decide, show (943:Nat)≠713 by decide, show (944:Nat)≠713 by decide, show (945:Nat)≠713 by decide, show (946:Nat)≠713 by decide, show (947:Nat)≠713 by decide, show (948:Nat)≠713 by decide, show (949:Nat)≠713 by decide, show (950:Nat)≠713 by decide, show (951:Nat)≠713 by decide, show (952:Nat)≠713 by decide, show (714:Nat)≠713 by decide, show (715:Nat)≠713 by decide, show (716:Nat)≠713 by decide, show (717:Nat)≠713 by decide] at h14
  have h15 := bStep (v := 714) (y := 954) (Or.inl (by decide)) (by decide) h14; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠714 by decide, show (941:Nat)≠714 by decide, show (942:Nat)≠714 by decide, show (943:Nat)≠714 by decide, show (944:Nat)≠714 by decide, show (945:Nat)≠714 by decide, show (946:Nat)≠714 by decide, show (947:Nat)≠714 by decide, show (948:Nat)≠714 by decide, show (949:Nat)≠714 by decide, show (950:Nat)≠714 by decide, show (951:Nat)≠714 by decide, show (952:Nat)≠714 by decide, show (953:Nat)≠714 by decide, show (715:Nat)≠714 by decide, show (716:Nat)≠714 by decide, show (717:Nat)≠714 by decide] at h15
  have h16 := bStep (v := 715) (y := 955) (Or.inl (by decide)) (by decide) h15; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠715 by decide, show (941:Nat)≠715 by decide, show (942:Nat)≠715 by decide, show (943:Nat)≠715 by decide, show (944:Nat)≠715 by decide, show (945:Nat)≠715 by decide, show (946:Nat)≠715 by decide, show (947:Nat)≠715 by decide, show (948:Nat)≠715 by decide, show (949:Nat)≠715 by decide, show (950:Nat)≠715 by decide, show (951:Nat)≠715 by decide, show (952:Nat)≠715 by decide, show (953:Nat)≠715 by decide, show (954:Nat)≠715 by decide, show (716:Nat)≠715 by decide, show (717:Nat)≠715 by decide] at h16
  have h17 := bStep (v := 716) (y := 956) (Or.inl (by decide)) (by decide) h16; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠716 by decide, show (941:Nat)≠716 by decide, show (942:Nat)≠716 by decide, show (943:Nat)≠716 by decide, show (944:Nat)≠716 by decide, show (945:Nat)≠716 by decide, show (946:Nat)≠716 by decide, show (947:Nat)≠716 by decide, show (948:Nat)≠716 by decide, show (949:Nat)≠716 by decide, show (950:Nat)≠716 by decide, show (951:Nat)≠716 by decide, show (952:Nat)≠716 by decide, show (953:Nat)≠716 by decide, show (954:Nat)≠716 by decide, show (955:Nat)≠716 by decide, show (717:Nat)≠716 by decide] at h17
  have h18 := bStep (v := 717) (y := 957) (Or.inl (by decide)) (by decide) h17; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠717 by decide, show (941:Nat)≠717 by decide, show (942:Nat)≠717 by decide, show (943:Nat)≠717 by decide, show (944:Nat)≠717 by decide, show (945:Nat)≠717 by decide, show (946:Nat)≠717 by decide, show (947:Nat)≠717 by decide, show (948:Nat)≠717 by decide, show (949:Nat)≠717 by decide, show (950:Nat)≠717 by decide, show (951:Nat)≠717 by decide, show (952:Nat)≠717 by decide, show (953:Nat)≠717 by decide, show (954:Nat)≠717 by decide, show (955:Nat)≠717 by decide, show (956:Nat)≠717 by decide] at h18
  have nf : ∀ {t : Term} (v : Nat) (s : Term) (ht : TermBelow 800 t) (hv : 800 ≤ v), t.subst v s = t :=
    fun v s ht hv => term_subst_of_not_free _ v s (termBelow_not_mem ht hv)
  have j01 := iStep (v := 940) (s := w) (by decide) hw h18; simp only [Term.subst, ↓reduceIte, show (941:Nat)≠940 by decide, show (942:Nat)≠940 by decide, show (943:Nat)≠940 by decide, show (944:Nat)≠940 by decide, show (945:Nat)≠940 by decide, show (946:Nat)≠940 by decide, show (947:Nat)≠940 by decide, show (948:Nat)≠940 by decide, show (949:Nat)≠940 by decide, show (950:Nat)≠940 by decide, show (951:Nat)≠940 by decide, show (952:Nat)≠940 by decide, show (953:Nat)≠940 by decide, show (954:Nat)≠940 by decide, show (955:Nat)≠940 by decide, show (956:Nat)≠940 by decide, show (957:Nat)≠940 by decide] at j01
  have j02 := iStep (v := 941) (s := W) (by decide) hW j01; simp only [Term.subst, ↓reduceIte, nf 941 W hw (by omega), show (942:Nat)≠941 by decide, show (943:Nat)≠941 by decide, show (944:Nat)≠941 by decide, show (945:Nat)≠941 by decide, show (946:Nat)≠941 by decide, show (947:Nat)≠941 by decide, show (948:Nat)≠941 by decide, show (949:Nat)≠941 by decide, show (950:Nat)≠941 by decide, show (951:Nat)≠941 by decide, show (952:Nat)≠941 by decide, show (953:Nat)≠941 by decide, show (954:Nat)≠941 by decide, show (955:Nat)≠941 by decide, show (956:Nat)≠941 by decide, show (957:Nat)≠941 by decide] at j02
  have j03 := iStep (v := 942) (s := z) (by decide) hz j02; simp only [Term.subst, ↓reduceIte, nf 942 z hw (by omega), nf 942 z hW (by omega), show (943:Nat)≠942 by decide, show (944:Nat)≠942 by decide, show (945:Nat)≠942 by decide, show (946:Nat)≠942 by decide, show (947:Nat)≠942 by decide, show (948:Nat)≠942 by decide, show (949:Nat)≠942 by decide, show (950:Nat)≠942 by decide, show (951:Nat)≠942 by decide, show (952:Nat)≠942 by decide, show (953:Nat)≠942 by decide, show (954:Nat)≠942 by decide, show (955:Nat)≠942 by decide, show (956:Nat)≠942 by decide, show (957:Nat)≠942 by decide] at j03
  have j04 := iStep (v := 943) (s := c) (by decide) hc j03; simp only [Term.subst, ↓reduceIte, nf 943 c hw (by omega), nf 943 c hW (by omega), nf 943 c hz (by omega), show (944:Nat)≠943 by decide, show (945:Nat)≠943 by decide, show (946:Nat)≠943 by decide, show (947:Nat)≠943 by decide, show (948:Nat)≠943 by decide, show (949:Nat)≠943 by decide, show (950:Nat)≠943 by decide, show (951:Nat)≠943 by decide, show (952:Nat)≠943 by decide, show (953:Nat)≠943 by decide, show (954:Nat)≠943 by decide, show (955:Nat)≠943 by decide, show (956:Nat)≠943 by decide, show (957:Nat)≠943 by decide] at j04
  have j05 := iStep (v := 944) (s := ds) (by decide) hds j04; simp only [Term.subst, ↓reduceIte, nf 944 ds hw (by omega), nf 944 ds hW (by omega), nf 944 ds hz (by omega), nf 944 ds hc (by omega), show (945:Nat)≠944 by decide, show (946:Nat)≠944 by decide, show (947:Nat)≠944 by decide, show (948:Nat)≠944 by decide, show (949:Nat)≠944 by decide, show (950:Nat)≠944 by decide, show (951:Nat)≠944 by decide, show (952:Nat)≠944 by decide, show (953:Nat)≠944 by decide, show (954:Nat)≠944 by decide, show (955:Nat)≠944 by decide, show (956:Nat)≠944 by decide, show (957:Nat)≠944 by decide] at j05
  have j06 := iStep (v := 945) (s := rz) (by decide) hrz j05; simp only [Term.subst, ↓reduceIte, nf 945 rz hw (by omega), nf 945 rz hW (by omega), nf 945 rz hz (by omega), nf 945 rz hc (by omega), nf 945 rz hds (by omega), show (946:Nat)≠945 by decide, show (947:Nat)≠945 by decide, show (948:Nat)≠945 by decide, show (949:Nat)≠945 by decide, show (950:Nat)≠945 by decide, show (951:Nat)≠945 by decide, show (952:Nat)≠945 by decide, show (953:Nat)≠945 by decide, show (954:Nat)≠945 by decide, show (955:Nat)≠945 by decide, show (956:Nat)≠945 by decide, show (957:Nat)≠945 by decide] at j06
  have j07 := iStep (v := 946) (s := ds0) (by decide) hds0 j06; simp only [Term.subst, ↓reduceIte, nf 946 ds0 hw (by omega), nf 946 ds0 hW (by omega), nf 946 ds0 hz (by omega), nf 946 ds0 hc (by omega), nf 946 ds0 hds (by omega), nf 946 ds0 hrz (by omega), show (947:Nat)≠946 by decide, show (948:Nat)≠946 by decide, show (949:Nat)≠946 by decide, show (950:Nat)≠946 by decide, show (951:Nat)≠946 by decide, show (952:Nat)≠946 by decide, show (953:Nat)≠946 by decide, show (954:Nat)≠946 by decide, show (955:Nat)≠946 by decide, show (956:Nat)≠946 by decide, show (957:Nat)≠946 by decide] at j07
  have j08 := iStep (v := 947) (s := B) (by decide) hB j07; simp only [Term.subst, ↓reduceIte, nf 947 B hw (by omega), nf 947 B hW (by omega), nf 947 B hz (by omega), nf 947 B hc (by omega), nf 947 B hds (by omega), nf 947 B hrz (by omega), nf 947 B hds0 (by omega), show (948:Nat)≠947 by decide, show (949:Nat)≠947 by decide, show (950:Nat)≠947 by decide, show (951:Nat)≠947 by decide, show (952:Nat)≠947 by decide, show (953:Nat)≠947 by decide, show (954:Nat)≠947 by decide, show (955:Nat)≠947 by decide, show (956:Nat)≠947 by decide, show (957:Nat)≠947 by decide] at j08
  have j09 := iStep (v := 948) (s := rem) (by decide) hrem j08; simp only [Term.subst, ↓reduceIte, nf 948 rem hw (by omega), nf 948 rem hW (by omega), nf 948 rem hz (by omega), nf 948 rem hc (by omega), nf 948 rem hds (by omega), nf 948 rem hrz (by omega), nf 948 rem hds0 (by omega), nf 948 rem hB (by omega), show (949:Nat)≠948 by decide, show (950:Nat)≠948 by decide, show (951:Nat)≠948 by decide, show (952:Nat)≠948 by decide, show (953:Nat)≠948 by decide, show (954:Nat)≠948 by decide, show (955:Nat)≠948 by decide, show (956:Nat)≠948 by decide, show (957:Nat)≠948 by decide] at j09
  have j10 := iStep (v := 949) (s := bB) (by decide) hbB j09; simp only [Term.subst, ↓reduceIte, nf 949 bB hw (by omega), nf 949 bB hW (by omega), nf 949 bB hz (by omega), nf 949 bB hc (by omega), nf 949 bB hds (by omega), nf 949 bB hrz (by omega), nf 949 bB hds0 (by omega), nf 949 bB hB (by omega), nf 949 bB hrem (by omega), show (950:Nat)≠949 by decide, show (951:Nat)≠949 by decide, show (952:Nat)≠949 by decide, show (953:Nat)≠949 by decide, show (954:Nat)≠949 by decide, show (955:Nat)≠949 by decide, show (956:Nat)≠949 by decide, show (957:Nat)≠949 by decide] at j10
  have j11 := iStep (v := 950) (s := bRem) (by decide) hbRem j10; simp only [Term.subst, ↓reduceIte, nf 950 bRem hw (by omega), nf 950 bRem hW (by omega), nf 950 bRem hz (by omega), nf 950 bRem hc (by omega), nf 950 bRem hds (by omega), nf 950 bRem hrz (by omega), nf 950 bRem hds0 (by omega), nf 950 bRem hB (by omega), nf 950 bRem hrem (by omega), nf 950 bRem hbB (by omega), show (951:Nat)≠950 by decide, show (952:Nat)≠950 by decide, show (953:Nat)≠950 by decide, show (954:Nat)≠950 by decide, show (955:Nat)≠950 by decide, show (956:Nat)≠950 by decide, show (957:Nat)≠950 by decide] at j11
  have j12 := iStep (v := 951) (s := q1) (by decide) hq1 j11; simp only [Term.subst, ↓reduceIte, nf 951 q1 hw (by omega), nf 951 q1 hW (by omega), nf 951 q1 hz (by omega), nf 951 q1 hc (by omega), nf 951 q1 hds (by omega), nf 951 q1 hrz (by omega), nf 951 q1 hds0 (by omega), nf 951 q1 hB (by omega), nf 951 q1 hrem (by omega), nf 951 q1 hbB (by omega), nf 951 q1 hbRem (by omega), show (952:Nat)≠951 by decide, show (953:Nat)≠951 by decide, show (954:Nat)≠951 by decide, show (955:Nat)≠951 by decide, show (956:Nat)≠951 by decide, show (957:Nat)≠951 by decide] at j12
  have j13 := iStep (v := 952) (s := q2) (by decide) hq2 j12; simp only [Term.subst, ↓reduceIte, nf 952 q2 hw (by omega), nf 952 q2 hW (by omega), nf 952 q2 hz (by omega), nf 952 q2 hc (by omega), nf 952 q2 hds (by omega), nf 952 q2 hrz (by omega), nf 952 q2 hds0 (by omega), nf 952 q2 hB (by omega), nf 952 q2 hrem (by omega), nf 952 q2 hbB (by omega), nf 952 q2 hbRem (by omega), nf 952 q2 hq1 (by omega), show (953:Nat)≠952 by decide, show (954:Nat)≠952 by decide, show (955:Nat)≠952 by decide, show (956:Nat)≠952 by decide, show (957:Nat)≠952 by decide] at j13
  have j14 := iStep (v := 953) (s := rq1) (by decide) hrq1 j13; simp only [Term.subst, ↓reduceIte, nf 953 rq1 hw (by omega), nf 953 rq1 hW (by omega), nf 953 rq1 hz (by omega), nf 953 rq1 hc (by omega), nf 953 rq1 hds (by omega), nf 953 rq1 hrz (by omega), nf 953 rq1 hds0 (by omega), nf 953 rq1 hB (by omega), nf 953 rq1 hrem (by omega), nf 953 rq1 hbB (by omega), nf 953 rq1 hbRem (by omega), nf 953 rq1 hq1 (by omega), nf 953 rq1 hq2 (by omega), show (954:Nat)≠953 by decide, show (955:Nat)≠953 by decide, show (956:Nat)≠953 by decide, show (957:Nat)≠953 by decide] at j14
  have j15 := iStep (v := 954) (s := xc) (by decide) hxc j14; simp only [Term.subst, ↓reduceIte, nf 954 xc hw (by omega), nf 954 xc hW (by omega), nf 954 xc hz (by omega), nf 954 xc hc (by omega), nf 954 xc hds (by omega), nf 954 xc hrz (by omega), nf 954 xc hds0 (by omega), nf 954 xc hB (by omega), nf 954 xc hrem (by omega), nf 954 xc hbB (by omega), nf 954 xc hbRem (by omega), nf 954 xc hq1 (by omega), nf 954 xc hq2 (by omega), nf 954 xc hrq1 (by omega), show (955:Nat)≠954 by decide, show (956:Nat)≠954 by decide, show (957:Nat)≠954 by decide] at j15
  have j16 := iStep (v := 955) (s := p1) (by decide) hp1 j15; simp only [Term.subst, ↓reduceIte, nf 955 p1 hw (by omega), nf 955 p1 hW (by omega), nf 955 p1 hz (by omega), nf 955 p1 hc (by omega), nf 955 p1 hds (by omega), nf 955 p1 hrz (by omega), nf 955 p1 hds0 (by omega), nf 955 p1 hB (by omega), nf 955 p1 hrem (by omega), nf 955 p1 hbB (by omega), nf 955 p1 hbRem (by omega), nf 955 p1 hq1 (by omega), nf 955 p1 hq2 (by omega), nf 955 p1 hrq1 (by omega), nf 955 p1 hxc (by omega), show (956:Nat)≠955 by decide, show (957:Nat)≠955 by decide] at j16
  have j17 := iStep (v := 956) (s := p2) (by decide) hp2 j16; simp only [Term.subst, ↓reduceIte, nf 956 p2 hw (by omega), nf 956 p2 hW (by omega), nf 956 p2 hz (by omega), nf 956 p2 hc (by omega), nf 956 p2 hds (by omega), nf 956 p2 hrz (by omega), nf 956 p2 hds0 (by omega), nf 956 p2 hB (by omega), nf 956 p2 hrem (by omega), nf 956 p2 hbB (by omega), nf 956 p2 hbRem (by omega), nf 956 p2 hq1 (by omega), nf 956 p2 hq2 (by omega), nf 956 p2 hrq1 (by omega), nf 956 p2 hxc (by omega), nf 956 p2 hp1 (by omega), show (957:Nat)≠956 by decide] at j17
  have j18 := iStep (v := 957) (s := posTape) (by decide) hpos j17; simp only [Term.subst, ↓reduceIte, nf 957 posTape hw (by omega), nf 957 posTape hW (by omega), nf 957 posTape hz (by omega), nf 957 posTape hc (by omega), nf 957 posTape hds (by omega), nf 957 posTape hrz (by omega), nf 957 posTape hds0 (by omega), nf 957 posTape hB (by omega), nf 957 posTape hrem (by omega), nf 957 posTape hbB (by omega), nf 957 posTape hbRem (by omega), nf 957 posTape hq1 (by omega), nf 957 posTape hq2 (by omega), nf 957 posTape hrq1 (by omega), nf 957 posTape hxc (by omega), nf 957 posTape hp1 (by omega), nf 957 posTape hp2 (by omega)] at j18
  exact impE (impE (impE (impE (impE (impE (impE (impE (impE (impE (impE (impE (impE (impE (impE (ofDerives j18) hWw) hRevW) hRz) hAppW) hWds) hAppDs0) hPlan) hBB) hBRem) hPaid) hRevQ1) hXc) hP1) hP2) hPosTape

end Stair28ToHardy.ClippingPA
