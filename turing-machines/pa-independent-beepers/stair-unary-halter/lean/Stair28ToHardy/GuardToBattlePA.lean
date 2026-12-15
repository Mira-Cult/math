import Stair28ToHardy.GuardSimulationPA

/-!
# Guard Machine Totality Forces Terminating `CandStepWorm` Battle Inside `BeeperPA.Spec.PA`

Connects `Stair28.SeededUnaryPA.total` (for the exact original 6-state, 6-symbol, 30-arm guarded
unary machine `Stair28.SeededUnaryEntry.guard`) to a Gödel-β-coded terminating `CandStepWorm`
battle starting from `[seedTerm n]`:

  `total_implies_seeded_battle : Derives (.imp Stair28.SeededUnaryPA.total (.all 0 (.ex 3 (.ex 4 (.ex 5 (WormBattleRunAt (.var 3) (.var 4) (.var 5) (seedTerm (.var 0))))))))`

where `WormBattleRunAt b c D (seedTerm n)` is definitionally identical to
`Stair28ToHardy.WormBattlePA.WormBattleRun b c D n`.
-/
namespace Stair28ToHardy.GuardToBattlePA

open BeeperPA.Spec.PA
open PAKit.ND PAKit.Code PAKit.Horn
open Stair28ToHardy.Radix7Tape Stair28ToHardy.GuardStepPA
open Stair28ToHardy.WormOpsPA Stair28ToHardy.BattleOpsPA
open Stair28ToHardy.PlanCyclePA Stair28ToHardy.CycleCandPA
open Stair28ToHardy.RadixOpsPA Stair28ToHardy.RadixOps2PA
open Stair28ToHardy.BlocksPaidPA Stair28ToHardy.PaidQueuePA
open Stair28ToHardy.ClippingPA Stair28ToHardy.GuardSimulationPA
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## 1. Definitions (`seedTerm`, `BattleSteps`, `WormBattleRunAt`, `ExBattleAt`, `LiveCutAt`) -/

def seedTerm (n : Term) : Term := .mul (.num 640) (.add (.mul (.num 2) n) (.num 20))

/-- Prefix of a β-coded `CandStepWorm` battle of length `k` starting at `[s]`. -/
def BattleSteps (b c k s : Term) : Form :=
  .and (betaAt 860 b c .zero (consT s .zero))
    (.bAll 861 k
      (.ex 862 (.ex 863
        (.and (betaAt 860 b c (.var 861) (.var 862))
        (.and (betaAt 860 b c (.succ (.var 861)) (.var 863))
              (CandStepWorm (.var 862) (.var 863)))))))

/-- β-coded terminating `CandStepWorm` battle of length `D` starting at `[s]` and ending in `AllZero`. -/
def WormBattleRunAt (b c D s : Term) : Form :=
  .and (betaAt 860 b c .zero (consT s .zero))
  (.and
    (.bAll 861 D
      (.ex 862 (.ex 863
        (.and (betaAt 860 b c (.var 861) (.var 862))
        (.and (betaAt 860 b c (.succ (.var 861)) (.var 863))
              (CandStepWorm (.var 862) (.var 863)))))))
    (.ex 864 (.and (betaAt 860 b c D (.var 864)) (AllZero (.var 864)))))

/-- Existential bundle: there exists a terminating `CandStepWorm` battle starting from `[s]`. -/
def ExBattleAt (s : Term) : Form :=
  .ex 3 (.ex 4 (.ex 5 (WormBattleRunAt (.var 3) (.var 4) (.var 5) s)))

/-- Live canonical cut state at battle step `k` with `k ≤ t ≤ T` and `AtRow t qFETCH 0 (dG :: pos)`. -/
def LiveCutBody (k s b c w w0 W pos t : Term) : Form :=
  .and (BattleSteps b c k s)
  (.and (betaAt 860 b c k W)
  (.and (IsWord w)
  (.and (Rev w W)
  (.and (App w (consT .zero .zero) w0)
  (.and (Blocks7 w0 pos)
  (.and (.le k t)
        (AtRow t (.num qFETCH) .zero (push7 dG pos))))))))

/-- Existential live cut state at battle step `k` (`870..876` disjoint from `800..864` and `900..939`). -/
def LiveCutAt (k s : Term) : Form :=
  .ex 870 (.ex 871 (.ex 872 (.ex 873 (.ex 874 (.ex 875 (.ex 876
    (LiveCutBody k s (.var 870) (.var 871) (.var 872) (.var 873) (.var 874) (.var 875) (.var 876))))))))

/-! ## 2. Structural Safety, Substitution, and Freshness Lemmas -/

theorem safeSubst_of_vars_subset_self {x : Nat} {s : Term} (hs : ∀ v ∈ s.vars, v = x) :
    ∀ f : Form, SafeSubst x s f
  | .eq _ _ | .lt _ _ => trivial
  | .neg p => safeSubst_of_vars_subset_self hs p
  | .imp p q => ⟨safeSubst_of_vars_subset_self hs p, safeSubst_of_vars_subset_self hs q⟩
  | .all y p =>
      if h : y = x then Or.inl h
      else Or.inr ⟨fun hm => h (hs y hm), safeSubst_of_vars_subset_self hs p⟩

theorem seedTerm_pos {Γ : List Form} (n : Term) : Prov Γ (.lt .zero (seedTerm n)) := by
  have h1 : Prov Γ (.eq (.add (.mul (.num 2) n) (.num 20)) (.succ (.add (.mul (.num 2) n) (.num 19)))) :=
    addSucc (.mul (.num 2) n) (.num 19)
  have h2 : Prov Γ (.eq (seedTerm n) (.add (.mul (.num 640) (.add (.mul (.num 2) n) (.num 19))) (.num 640))) :=
    eqTrans (congrMulR (.num 640) h1) (mulSucc (.num 640) (.add (.mul (.num 2) n) (.num 19)))
  have h3 : Prov Γ (.lt (.mul (.num 640) (.add (.mul (.num 2) n) (.num 19)))
                        (.add (.mul (.num 640) (.add (.mul (.num 2) n) (.num 19))) (.num 640))) :=
    ltRwL _ (addZero _) (addLtAddL (.mul (.num 640) (.add (.mul (.num 2) n) (.num 19))) (numLt (m := 0) (n := 640) (by decide)))
  exact ltRwR .zero (eqSymm h2) (leLtTransCtx (zeroLe _) h3)

theorem battleSteps_boundIn (b c k s : Term) : AllBoundIn 800 934 (BattleSteps b c k s) := by
  have hB : ∀ a d i v, AllBoundIn 800 934 (betaAt 860 a d i v) := fun _ _ _ _ =>
    allBoundIn_and (allBoundIn_lt _ _ _ _)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_eq _ _ _ _)))
  exact allBoundIn_and (hB _ _ _ _)
    (allBoundIn_bAll (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (hB _ _ _ _) (allBoundIn_and (hB _ _ _ _) (candStepWorm_boundIn _ _))))))

theorem battleSteps_subst (b c k s : Term) (v : Nat) (hv : v < 800 ∨ 934 ≤ v) (u : Term) :
    (BattleSteps b c k s).subst v u = BattleSteps (b.subst v u) (c.subst v u) (k.subst v u) (s.subst v u) := by
  have hvb : v < 900 ∨ (906 ≤ v ∧ v < 920) ∨ 934 ≤ v := by omega
  simp only [BattleSteps, Form.and, Form.bAll, Form.ex, Form.subst,
    show (861:Nat)≠v by omega, show (862:Nat)≠v by omega, show (863:Nat)≠v by omega, ↓reduceIte,
    betaAt_subst (x := v) (qVar := 860) (by omega), candStepWorm_subst _ _ v hvb, consT_subst, Term.subst]

theorem battleSteps_not_free {u : Nat} {b c k s : Term}
    (hb : u ∉ b.vars) (hc : u ∉ c.vars) (hk : u ∉ k.vars) (hs : u ∉ s.vars) :
    u ∉ (BattleSteps b c k s).freeVars := by
  refine not_mem_freeVars_and (betaAt_not_free hb hc (by simp [Term.vars]) (not_mem_consT hs (by simp [Term.vars]))) ?_
  by_cases h61 : u = 861
  · subst h61; exact not_mem_freeVars_bAll (Or.inl rfl)
  refine not_mem_freeVars_bAll (Or.inr ⟨hk, ?_⟩)
  by_cases h62 : u = 862
  · subst h62; exact not_mem_freeVars_ex_self 862 _
  refine not_mem_freeVars_ex (Or.inr ?_)
  by_cases h63 : u = 863
  · subst h63; exact not_mem_freeVars_ex_self 863 _
  exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
    (betaAt_not_free hb hc (by simp [Term.vars, h61]) (by simp [Term.vars, h62]))
    (not_mem_freeVars_and
      (betaAt_not_free hb hc (by simp [Term.vars, h61]) (by simp [Term.vars, h63]))
      (candStepWorm_not_free (by simp [Term.vars, h62]) (by simp [Term.vars, h63])))))

theorem wormBattleRunAt_boundIn (b c D s : Term) : AllBoundIn 800 934 (WormBattleRunAt b c D s) := by
  have hB : ∀ a d i v, AllBoundIn 800 934 (betaAt 860 a d i v) := fun _ _ _ _ =>
    allBoundIn_and (allBoundIn_lt _ _ _ _)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_eq _ _ _ _)))
  exact allBoundIn_and (hB _ _ _ _)
    (allBoundIn_and
      (allBoundIn_bAll (by omega) (by omega)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_and (hB _ _ _ _) (allBoundIn_and (hB _ _ _ _) (candStepWorm_boundIn _ _))))))
      (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (hB _ _ _ _) (allBoundIn_mono (by omega) (by omega) (allZero_boundIn _)))))

theorem wormBattleRunAt_subst (b c D s : Term) (v : Nat) (hv : v < 800 ∨ 934 ≤ v) (u : Term) :
    (WormBattleRunAt b c D s).subst v u = WormBattleRunAt (b.subst v u) (c.subst v u) (D.subst v u) (s.subst v u) := by
  have hva : v < 900 ∨ 906 ≤ v := by omega
  have hvb : v < 900 ∨ (906 ≤ v ∧ v < 920) ∨ 934 ≤ v := by omega
  simp only [WormBattleRunAt, Form.and, Form.bAll, Form.ex, Form.subst,
    show (861:Nat)≠v by omega, show (862:Nat)≠v by omega, show (863:Nat)≠v by omega, show (864:Nat)≠v by omega, ↓reduceIte,
    betaAt_subst (x := v) (qVar := 860) (by omega), candStepWorm_subst _ _ v hvb, allZero_subst _ v hva, consT_subst, Term.subst]

theorem wormBattleRunAt_not_free {u : Nat} {b c D s : Term}
    (hb : u ∉ b.vars) (hc : u ∉ c.vars) (hD : u ∉ D.vars) (hs : u ∉ s.vars) :
    u ∉ (WormBattleRunAt b c D s).freeVars := by
  have hStep : u ∉ (Form.bAll 861 D (.ex 862 (.ex 863
      (.and (betaAt 860 b c (.var 861) (.var 862))
      (.and (betaAt 860 b c (.succ (.var 861)) (.var 863))
            (CandStepWorm (.var 862) (.var 863))))))).freeVars := by
    by_cases h61 : u = 861; · subst h61; exact not_mem_freeVars_bAll (Or.inl rfl)
    refine not_mem_freeVars_bAll (Or.inr ⟨hD, ?_⟩)
    by_cases h62 : u = 862; · subst h62; exact not_mem_freeVars_ex_self 862 _
    refine not_mem_freeVars_ex (Or.inr ?_)
    by_cases h63 : u = 863; · subst h63; exact not_mem_freeVars_ex_self 863 _
    exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
      (betaAt_not_free hb hc (by simp [Term.vars, h61]) (by simp [Term.vars, h62]))
      (not_mem_freeVars_and (betaAt_not_free hb hc (by simp [Term.vars, h61]) (by simp [Term.vars, h63]))
        (candStepWorm_not_free (by simp [Term.vars, h62]) (by simp [Term.vars, h63])))))
  have hEnd : u ∉ (Form.ex 864 (.and (betaAt 860 b c D (.var 864)) (AllZero (.var 864)))).freeVars := by
    by_cases h64 : u = 864; · subst h64; exact not_mem_freeVars_ex_self 864 _
    exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
      (betaAt_not_free hb hc hD (by simp [Term.vars, h64])) (allZero_not_free (by simp [Term.vars, h64]))))
  exact not_mem_freeVars_and (betaAt_not_free hb hc (by simp [Term.vars]) (not_mem_consT hs (by simp [Term.vars])))
    (not_mem_freeVars_and hStep hEnd)

theorem exBattleAt_not_free {u : Nat} {s : Term} (hs : u ∉ s.vars) : u ∉ (ExBattleAt s).freeVars := by
  unfold ExBattleAt
  by_cases h3 : u = 3; · subst h3; exact not_mem_freeVars_ex_self 3 _
  refine not_mem_freeVars_ex (Or.inr ?_)
  by_cases h4 : u = 4; · subst h4; exact not_mem_freeVars_ex_self 4 _
  refine not_mem_freeVars_ex (Or.inr ?_)
  by_cases h5 : u = 5; · subst h5; exact not_mem_freeVars_ex_self 5 _
  exact not_mem_freeVars_ex (Or.inr (wormBattleRunAt_not_free
    (by simp [Term.vars, h3]) (by simp [Term.vars, h4]) (by simp [Term.vars, h5]) hs))

theorem exBattleAt_subst (s : Term) (v : Nat) (hv : (v < 800 ∧ v ≠ 3 ∧ v ≠ 4 ∧ v ≠ 5) ∨ 934 ≤ v) (u : Term) :
    (ExBattleAt s).subst v u = ExBattleAt (s.subst v u) := by
  unfold ExBattleAt
  simp only [Form.ex, Form.subst, show (3:Nat)≠v by omega, show (4:Nat)≠v by omega, show (5:Nat)≠v by omega, ↓reduceIte,
    wormBattleRunAt_subst _ _ _ _ v (by omega), Term.subst]

theorem exBattleAt_intro {Γ : List Form} {b c D s : Term}
    (hb : TermBelow 800 b) (hc : TermBelow 800 c) (hD : TermBelow 800 D) (_hs : TermBelow 800 s)
    (hb45 : 4 ∉ b.vars ∧ 5 ∉ b.vars) (hc5 : 5 ∉ c.vars)
    (hs345 : 3 ∉ s.vars ∧ 4 ∉ s.vars ∧ 5 ∉ s.vars)
    (h : Prov Γ (WormBattleRunAt b c D s)) : Prov Γ (ExBattleAt s) := by
  unfold ExBattleAt
  refine exI 3 b _ (Or.inr ⟨hb45.1, Or.inr ⟨hb45.2, safe_of_boundIn_below (wormBattleRunAt_boundIn _ _ _ _) hb⟩⟩) ?_
  simp only [Form.ex, Form.subst, show (4:Nat)≠3 by decide, show (5:Nat)≠3 by decide, ↓reduceIte,
    wormBattleRunAt_subst _ _ _ _ 3 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free s 3 b hs345.1]
  refine exI 4 c _ (Or.inr ⟨hc5, safe_of_boundIn_below (wormBattleRunAt_boundIn _ _ _ _) hc⟩) ?_
  simp only [Form.subst, show (5:Nat)≠4 by decide, ↓reduceIte,
    wormBattleRunAt_subst _ _ _ _ 4 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free b 4 c hb45.1, term_subst_of_not_free s 4 c hs345.2.1]
  refine exI 5 D _ (safe_of_boundIn_below (wormBattleRunAt_boundIn _ _ _ _) hD) ?_
  simpa only [wormBattleRunAt_subst _ _ _ _ 5 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free b 5 D hb45.2, term_subst_of_not_free c 5 D hc5,
    term_subst_of_not_free s 5 D hs345.2.2] using h

theorem liveCutBody_safe (k s b c w w0 W pos t : Term) (v : Nat) (u : Term)
    (hu11 : 11 ∉ u.vars) (huOut : TermOutside 800 934 u) :
    SafeSubst v u (LiveCutBody k s b c w w0 W pos t) := by
  have hOut06 : TermOutside 800 906 u := fun z hz => (huOut z hz).elim Or.inl (fun h => Or.inr (by omega))
  have h860 : 860 ∉ u.vars := fun hm => by rcases huOut 860 hm with h | h <;> omega
  exact ⟨safe_of_boundIn_outside (battleSteps_boundIn _ _ _ _) huOut,
    betaAt_safe (Or.inr h860),
    safe_of_boundIn_outside (isWord_boundIn _) hOut06,
    safe_of_boundIn_outside (rev_boundIn _ _) hOut06,
    safe_of_boundIn_outside (app_boundIn _ _ _) hOut06,
    safe_of_boundIn_outside (blocks7_boundIn _ _) hOut06,
    trivial, safeSubst_atRow v u _ _ _ _ hu11⟩

theorem liveCutBody_subst (k s b c w w0 W pos t : Term) (v : Nat) (hv : (12 ≤ v ∧ v < 800) ∨ 934 ≤ v) (u : Term) :
    (LiveCutBody k s b c w w0 W pos t).subst v u =
      LiveCutBody (k.subst v u) (s.subst v u) (b.subst v u) (c.subst v u)
        (w.subst v u) (w0.subst v u) (W.subst v u) (pos.subst v u) (t.subst v u) := by
  have hv12 : 12 ≤ v := by omega
  have hv800 : v < 800 ∨ 934 ≤ v := by omega
  have hv900 : v < 900 ∨ 906 ≤ v := by omega
  simp only [LiveCutBody, Form.and, Form.le, Form.subst,
    battleSteps_subst _ _ _ _ v hv800, betaAt_subst (x := v) (qVar := 860) (by omega),
    isWord_subst _ v hv900, rev_subst _ _ v hv900, app_subst _ _ _ v hv900, blocks7_subst _ _ v hv900,
    consT_subst, subst_atRow v u _ _ _ _ hv12, push7_subst, term_subst_num, Term.subst]

theorem liveCutBody_not_free {u : Nat} {k s b c w w0 W pos t : Term}
    (hlo : 8 ≤ u) (hk : u ∉ k.vars) (hs : u ∉ s.vars) (hb : u ∉ b.vars) (hc : u ∉ c.vars)
    (hw : u ∉ w.vars) (hw0 : u ∉ w0.vars) (hW : u ∉ W.vars) (hpos : u ∉ pos.vars) (ht : u ∉ t.vars) :
    u ∉ (LiveCutBody k s b c w w0 W pos t).freeVars :=
  not_mem_freeVars_and (battleSteps_not_free hb hc hk hs)
  (not_mem_freeVars_and (betaAt_not_free hb hc hk hW)
  (not_mem_freeVars_and (isWord_not_free hw)
  (not_mem_freeVars_and (rev_not_free hw hW)
  (not_mem_freeVars_and (app_not_free hw (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) hw0)
  (not_mem_freeVars_and (blocks7_not_free hw0 hpos)
  (not_mem_freeVars_and (not_mem_freeVars_le hk ht)
    (not_mem_freeVars_atRow hlo ht (not_mem_vars_num u qFETCH) (by simp [Term.vars]) (not_mem_push7 hpos))))))))

theorem liveCutAt_safe (k s : Term) (v : Nat) (u : Term)
    (hu11 : 11 ∉ u.vars) (huOut : TermOutside 800 934 u) :
    SafeSubst v u (LiveCutAt k s) := by
  have hnm : ∀ y, 870 ≤ y → y ≤ 876 → y ∉ u.vars := fun y h1 h2 hm => by rcases huOut y hm with h | h <;> omega
  unfold LiveCutAt
  exact Or.inr ⟨hnm 870 (by omega) (by omega), Or.inr ⟨hnm 871 (by omega) (by omega),
    Or.inr ⟨hnm 872 (by omega) (by omega), Or.inr ⟨hnm 873 (by omega) (by omega),
    Or.inr ⟨hnm 874 (by omega) (by omega), Or.inr ⟨hnm 875 (by omega) (by omega),
    Or.inr ⟨hnm 876 (by omega) (by omega), liveCutBody_safe _ _ _ _ _ _ _ _ _ v u hu11 huOut⟩⟩⟩⟩⟩⟩⟩

theorem liveCutAt_subst (k s : Term) (v : Nat) (hv : (12 ≤ v ∧ v < 800) ∨ 934 ≤ v) (u : Term) :
    (LiveCutAt k s).subst v u = LiveCutAt (k.subst v u) (s.subst v u) := by
  unfold LiveCutAt
  simp only [Form.ex, Form.subst, show (870:Nat)≠v by omega, show (871:Nat)≠v by omega,
    show (872:Nat)≠v by omega, show (873:Nat)≠v by omega, show (874:Nat)≠v by omega,
    show (875:Nat)≠v by omega, show (876:Nat)≠v by omega, ↓reduceIte,
    liveCutBody_subst _ _ _ _ _ _ _ _ _ v hv, Term.subst]

theorem liveCutAt_not_free {u : Nat} {k s : Term} (hlo : 8 ≤ u) (hk : u ∉ k.vars) (hs : u ∉ s.vars) :
    u ∉ (LiveCutAt k s).freeVars := by
  unfold LiveCutAt
  by_cases h0 : u = 870; · subst h0; exact not_mem_freeVars_ex_self 870 _
  refine not_mem_freeVars_ex (Or.inr ?_)
  by_cases h1 : u = 871; · subst h1; exact not_mem_freeVars_ex_self 871 _
  refine not_mem_freeVars_ex (Or.inr ?_)
  by_cases h2 : u = 872; · subst h2; exact not_mem_freeVars_ex_self 872 _
  refine not_mem_freeVars_ex (Or.inr ?_)
  by_cases h3 : u = 873; · subst h3; exact not_mem_freeVars_ex_self 873 _
  refine not_mem_freeVars_ex (Or.inr ?_)
  by_cases h4 : u = 874; · subst h4; exact not_mem_freeVars_ex_self 874 _
  refine not_mem_freeVars_ex (Or.inr ?_)
  by_cases h5 : u = 875; · subst h5; exact not_mem_freeVars_ex_self 875 _
  refine not_mem_freeVars_ex (Or.inr ?_)
  by_cases h6 : u = 876; · subst h6; exact not_mem_freeVars_ex_self 876 _
  exact not_mem_freeVars_ex (Or.inr (liveCutBody_not_free hlo hk hs
    (by simp [Term.vars, h0]) (by simp [Term.vars, h1]) (by simp [Term.vars, h2])
    (by simp [Term.vars, h3]) (by simp [Term.vars, h4]) (by simp [Term.vars, h5]) (by simp [Term.vars, h6])))

theorem liveCutAt_intro {Γ : List Form} {k s b c w w0 W pos t : Term}
    (hk : CleanBelow k) (hs : CleanBelow s) (hb : CleanBelow b) (hc : CleanBelow c)
    (hw : CleanBelow w) (hw0 : CleanBelow w0) (hW : CleanBelow W) (hpos : CleanBelow pos) (ht : CleanBelow t)
    (hBody : Prov Γ (LiveCutBody k s b c w w0 W pos t)) :
    Prov Γ (LiveCutAt k s) := by
  have nfB : ∀ {a : Term} (v : Nat) (u : Term), CleanBelow a → 800 ≤ v → a.subst v u = a :=
    fun v u ha hv => term_subst_of_not_free _ v u (termBelow_not_mem ha.2 hv)
  have outB : ∀ {a : Term}, CleanBelow a → TermOutside 800 934 a := fun ha z hz => Or.inl (ha.2 z hz)
  have hsubBody : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 v u, 870 ≤ v → v ≤ 876 →
      (LiveCutBody a0 a1 a2 a3 a4 a5 a6 a7 a8).subst v u =
      LiveCutBody (a0.subst v u) (a1.subst v u) (a2.subst v u) (a3.subst v u)
        (a4.subst v u) (a5.subst v u) (a6.subst v u) (a7.subst v u) (a8.subst v u) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 v u h1 h2
    have hvb : v < 900 ∨ (906 ≤ v ∧ v < 920) ∨ 934 ≤ v := Or.inl (by omega)
    have hva : v < 900 ∨ 906 ≤ v := Or.inl (by omega)
    simp only [LiveCutBody, BattleSteps, Form.and, Form.le, Form.bAll, Form.ex, Form.subst,
      show (861:Nat)≠v by omega, show (862:Nat)≠v by omega, show (863:Nat)≠v by omega, ↓reduceIte,
      betaAt_subst (x := v) (qVar := 860) (by omega), candStepWorm_subst _ _ v hvb,
      isWord_subst _ v hva, rev_subst _ _ v hva, app_subst _ _ _ v hva, blocks7_subst _ _ v hva,
      consT_subst, subst_atRow v u _ _ _ _ (by omega), push7_subst, term_subst_num, Term.subst]
  unfold LiveCutAt
  refine exI 870 b _ (Or.inr ⟨termBelow_not_mem hb.2 (by omega), Or.inr ⟨termBelow_not_mem hb.2 (by omega),
    Or.inr ⟨termBelow_not_mem hb.2 (by omega), Or.inr ⟨termBelow_not_mem hb.2 (by omega),
    Or.inr ⟨termBelow_not_mem hb.2 (by omega), Or.inr ⟨termBelow_not_mem hb.2 (by omega),
      liveCutBody_safe _ _ _ _ _ _ _ _ _ 870 b hb.1.1 (outB hb)⟩⟩⟩⟩⟩⟩) ?_
  simp only [Form.ex, Form.subst, show (871:Nat)≠870 by decide, show (872:Nat)≠870 by decide,
    show (873:Nat)≠870 by decide, show (874:Nat)≠870 by decide, show (875:Nat)≠870 by decide,
    show (876:Nat)≠870 by decide, ↓reduceIte, hsubBody _ _ _ _ _ _ _ _ _ 870 b (by omega) (by omega),
    Term.subst, nfB 870 b hk (by omega), nfB 870 b hs (by omega)]
  refine exI 871 c _ (Or.inr ⟨termBelow_not_mem hc.2 (by omega), Or.inr ⟨termBelow_not_mem hc.2 (by omega),
    Or.inr ⟨termBelow_not_mem hc.2 (by omega), Or.inr ⟨termBelow_not_mem hc.2 (by omega),
    Or.inr ⟨termBelow_not_mem hc.2 (by omega), liveCutBody_safe _ _ _ _ _ _ _ _ _ 871 c hc.1.1 (outB hc)⟩⟩⟩⟩⟩) ?_
  simp only [Form.subst, show (872:Nat)≠871 by decide, show (873:Nat)≠871 by decide,
    show (874:Nat)≠871 by decide, show (875:Nat)≠871 by decide, show (876:Nat)≠871 by decide, ↓reduceIte,
    hsubBody _ _ _ _ _ _ _ _ _ 871 c (by omega) (by omega), Term.subst,
    nfB 871 c hk (by omega), nfB 871 c hs (by omega), nfB 871 c hb (by omega)]
  refine exI 872 w _ (Or.inr ⟨termBelow_not_mem hw.2 (by omega), Or.inr ⟨termBelow_not_mem hw.2 (by omega),
    Or.inr ⟨termBelow_not_mem hw.2 (by omega), Or.inr ⟨termBelow_not_mem hw.2 (by omega),
      liveCutBody_safe _ _ _ _ _ _ _ _ _ 872 w hw.1.1 (outB hw)⟩⟩⟩⟩) ?_
  simp only [Form.subst, show (873:Nat)≠872 by decide, show (874:Nat)≠872 by decide,
    show (875:Nat)≠872 by decide, show (876:Nat)≠872 by decide, ↓reduceIte,
    hsubBody _ _ _ _ _ _ _ _ _ 872 w (by omega) (by omega), Term.subst,
    nfB 872 w hk (by omega), nfB 872 w hs (by omega), nfB 872 w hb (by omega), nfB 872 w hc (by omega)]
  refine exI 873 w0 _ (Or.inr ⟨termBelow_not_mem hw0.2 (by omega), Or.inr ⟨termBelow_not_mem hw0.2 (by omega),
    Or.inr ⟨termBelow_not_mem hw0.2 (by omega), liveCutBody_safe _ _ _ _ _ _ _ _ _ 873 w0 hw0.1.1 (outB hw0)⟩⟩⟩) ?_
  simp only [Form.subst, show (874:Nat)≠873 by decide, show (875:Nat)≠873 by decide, show (876:Nat)≠873 by decide, ↓reduceIte,
    hsubBody _ _ _ _ _ _ _ _ _ 873 w0 (by omega) (by omega), Term.subst,
    nfB 873 w0 hk (by omega), nfB 873 w0 hs (by omega), nfB 873 w0 hb (by omega), nfB 873 w0 hc (by omega), nfB 873 w0 hw (by omega)]
  refine exI 874 W _ (Or.inr ⟨termBelow_not_mem hW.2 (by omega), Or.inr ⟨termBelow_not_mem hW.2 (by omega),
    liveCutBody_safe _ _ _ _ _ _ _ _ _ 874 W hW.1.1 (outB hW)⟩⟩) ?_
  simp only [Form.subst, show (875:Nat)≠874 by decide, show (876:Nat)≠874 by decide, ↓reduceIte,
    hsubBody _ _ _ _ _ _ _ _ _ 874 W (by omega) (by omega), Term.subst,
    nfB 874 W hk (by omega), nfB 874 W hs (by omega), nfB 874 W hb (by omega), nfB 874 W hc (by omega),
    nfB 874 W hw (by omega), nfB 874 W hw0 (by omega)]
  refine exI 875 pos _ (Or.inr ⟨termBelow_not_mem hpos.2 (by omega),
    liveCutBody_safe _ _ _ _ _ _ _ _ _ 875 pos hpos.1.1 (outB hpos)⟩) ?_
  simp only [Form.subst, show (876:Nat)≠875 by decide, ↓reduceIte,
    hsubBody _ _ _ _ _ _ _ _ _ 875 pos (by omega) (by omega), Term.subst,
    nfB 875 pos hk (by omega), nfB 875 pos hs (by omega), nfB 875 pos hb (by omega), nfB 875 pos hc (by omega),
    nfB 875 pos hw (by omega), nfB 875 pos hw0 (by omega), nfB 875 pos hW (by omega)]
  refine exI 876 t _ (liveCutBody_safe _ _ _ _ _ _ _ _ _ 876 t ht.1.1 (outB ht)) ?_
  simpa only [hsubBody _ _ _ _ _ _ _ _ _ 876 t (by omega) (by omega), Term.subst, ↓reduceIte,
    nfB 876 t hk (by omega), nfB 876 t hs (by omega), nfB 876 t hb (by omega), nfB 876 t hc (by omega),
    nfB 876 t hw (by omega), nfB 876 t hw0 (by omega), nfB 876 t hW (by omega), nfB 876 t hpos (by omega)] using hBody

theorem liveCutAt_elim {Γ : List Form} {k s : Term} {G : Form}
    (hk : CleanBelow k) (hs : CleanBelow s)
    (hNotIn : ∀ u, 60 ≤ u → u ≤ 66 → u ∉ k.vars ∧ u ∉ s.vars)
    (hFr : ∀ u, (60 ≤ u ∧ u ≤ 66) ∨ (870 ≤ u ∧ u ≤ 876) → FreshInCtx u Γ)
    (hG : ∀ u, (60 ≤ u ∧ u ≤ 66) ∨ (870 ≤ u ∧ u ≤ 876) → u ∉ G.freeVars)
    (hL : Prov Γ (LiveCutAt k s))
    (hCont : Prov (LiveCutBody k s (.var 60) (.var 61) (.var 62) (.var 63) (.var 64) (.var 65) (.var 66) :: Γ) G) :
    Prov Γ G := by
  have nfB : ∀ {a : Term} (v : Nat) (u : Term), CleanBelow a → 800 ≤ v → a.subst v u = a :=
    fun v u ha hv => term_subst_of_not_free _ v u (termBelow_not_mem ha.2 hv)
  have outV : ∀ {u : Nat}, u < 800 → TermOutside 800 934 (.var u) := fun hu z hz => Or.inl (termBelow_var hu z hz)
  have hsubBody : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 v u, 870 ≤ v → v ≤ 876 →
      (LiveCutBody a0 a1 a2 a3 a4 a5 a6 a7 a8).subst v u =
      LiveCutBody (a0.subst v u) (a1.subst v u) (a2.subst v u) (a3.subst v u)
        (a4.subst v u) (a5.subst v u) (a6.subst v u) (a7.subst v u) (a8.subst v u) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 v u h1 h2
    have hvb : v < 900 ∨ (906 ≤ v ∧ v < 920) ∨ 934 ≤ v := Or.inl (by omega)
    have hva : v < 900 ∨ 906 ≤ v := Or.inl (by omega)
    simp only [LiveCutBody, BattleSteps, Form.and, Form.le, Form.bAll, Form.ex, Form.subst,
      show (861:Nat)≠v by omega, show (862:Nat)≠v by omega, show (863:Nat)≠v by omega, ↓reduceIte,
      betaAt_subst (x := v) (qVar := 860) (by omega), candStepWorm_subst _ _ v hvb,
      isWord_subst _ v hva, rev_subst _ _ v hva, app_subst _ _ _ v hva, blocks7_subst _ _ v hva,
      consT_subst, subst_atRow v u _ _ _ _ (by omega), push7_subst, term_subst_num, Term.subst]
  have nEx : ∀ {x u : Nat} {f : Form}, u ∉ f.freeVars → u ∉ (Form.ex x f).freeVars := fun h => not_mem_freeVars_ex (Or.inr h)
  have nv : ∀ {a u : Nat}, a ≠ u → u ∉ (Term.var a).vars := fun h => by simp [Term.vars, Ne.symm h]
  have hBnf : ∀ {a2 a3 a4 a5 a6 a7 a8 : Term} {u : Nat}, 60 ≤ u → u ≤ 66 →
      u ∉ a2.vars → u ∉ a3.vars → u ∉ a4.vars → u ∉ a5.vars → u ∉ a6.vars → u ∉ a7.vars → u ∉ a8.vars →
      u ∉ (LiveCutBody k s a2 a3 a4 a5 a6 a7 a8).freeVars := by
    intro _ _ _ _ _ _ _ u h1 h2 b2 b3 b4 b5 b6 b7 b8
    exact liveCutBody_not_free (by omega) (hNotIn u h1 h2).1 (hNotIn u h1 h2).2 b2 b3 b4 b5 b6 b7 b8
  refine exE_below_eq 60 870 hL
    (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
      Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
        liveCutBody_safe _ _ _ _ _ _ _ _ _ 870 (.var 60) (by decide) (outV (by decide))⟩⟩⟩⟩⟩⟩)
    (by simp only [Form.ex, Form.subst, show (871:Nat)≠870 by decide, show (872:Nat)≠870 by decide,
          show (873:Nat)≠870 by decide, show (874:Nat)≠870 by decide, show (875:Nat)≠870 by decide, show (876:Nat)≠870 by decide, ↓reduceIte,
          hsubBody _ _ _ _ _ _ _ _ _ 870 _ (by omega) (by omega), Term.subst, nfB 870 _ hk (by omega), nfB 870 _ hs (by omega)]; rfl)
    (hFr 870 (Or.inr ⟨by omega, by omega⟩)) (hG 870 (Or.inr ⟨by omega, by omega⟩))
    (hFr 60 (Or.inl ⟨by omega, by omega⟩))
    (nEx (nEx (nEx (nEx (nEx (nEx (hBnf (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)))))))))
    (hG 60 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have e1 : ∀ u, 61 ≤ u → u ≤ 66 → u ∉ (Form.ex 871 (.ex 872 (.ex 873 (.ex 874 (.ex 875 (.ex 876
      (LiveCutBody k s (.var 60) (.var 871) (.var 872) (.var 873) (.var 874) (.var 875) (.var 876)))))))).freeVars := fun u h1 h2 =>
    nEx (nEx (nEx (nEx (nEx (nEx (hBnf (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega))))))))
  refine exE_below_eq 61 871 assumeHead
    (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
      Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
        liveCutBody_safe _ _ _ _ _ _ _ _ _ 871 (.var 61) (by decide) (outV (by decide))⟩⟩⟩⟩⟩)
    (by simp only [Form.subst, show (872:Nat)≠871 by decide, show (873:Nat)≠871 by decide, show (874:Nat)≠871 by decide,
          show (875:Nat)≠871 by decide, show (876:Nat)≠871 by decide, show (60:Nat)≠871 by decide, ↓reduceIte,
          hsubBody _ _ _ _ _ _ _ _ _ 871 _ (by omega) (by omega), Term.subst, nfB 871 _ hk (by omega), nfB 871 _ hs (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 871 _) (hFr 871 (Or.inr ⟨by omega, by omega⟩))) (hG 871 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons (e1 61 (by omega) (by omega)) (hFr 61 (Or.inl ⟨by omega, by omega⟩)))
    (nEx (nEx (nEx (nEx (nEx (hBnf (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega))))))))
    (hG 61 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have e2 : ∀ u, 62 ≤ u → u ≤ 66 → u ∉ (Form.ex 872 (.ex 873 (.ex 874 (.ex 875 (.ex 876
      (LiveCutBody k s (.var 60) (.var 61) (.var 872) (.var 873) (.var 874) (.var 875) (.var 876))))))).freeVars := fun u h1 h2 =>
    nEx (nEx (nEx (nEx (nEx (hBnf (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)))))))
  refine exE_below_eq 62 872 assumeHead
    (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
      Or.inr ⟨by simp [Term.vars], liveCutBody_safe _ _ _ _ _ _ _ _ _ 872 (.var 62) (by decide) (outV (by decide))⟩⟩⟩⟩)
    (by simp only [Form.subst, show (873:Nat)≠872 by decide, show (874:Nat)≠872 by decide, show (875:Nat)≠872 by decide,
          show (876:Nat)≠872 by decide, show (60:Nat)≠872 by decide, show (61:Nat)≠872 by decide, ↓reduceIte,
          hsubBody _ _ _ _ _ _ _ _ _ 872 _ (by omega) (by omega), Term.subst, nfB 872 _ hk (by omega), nfB 872 _ hs (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 872 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 872 _)) (hFr 872 (Or.inr ⟨by omega, by omega⟩))))
    (hG 872 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons (e2 62 (by omega) (by omega)) (freshInCtx_cons (e1 62 (by omega) (by omega)) (hFr 62 (Or.inl ⟨by omega, by omega⟩))))
    (nEx (nEx (nEx (nEx (hBnf (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)))))))
    (hG 62 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have e3 : ∀ u, 63 ≤ u → u ≤ 66 → u ∉ (Form.ex 873 (.ex 874 (.ex 875 (.ex 876
      (LiveCutBody k s (.var 60) (.var 61) (.var 62) (.var 873) (.var 874) (.var 875) (.var 876)))))).freeVars := fun u h1 h2 =>
    nEx (nEx (nEx (nEx (hBnf (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega))))))
  refine exE_below_eq 63 873 assumeHead
    (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
      liveCutBody_safe _ _ _ _ _ _ _ _ _ 873 (.var 63) (by decide) (outV (by decide))⟩⟩⟩)
    (by simp only [Form.subst, show (874:Nat)≠873 by decide, show (875:Nat)≠873 by decide, show (876:Nat)≠873 by decide,
          show (60:Nat)≠873 by decide, show (61:Nat)≠873 by decide, show (62:Nat)≠873 by decide, ↓reduceIte,
          hsubBody _ _ _ _ _ _ _ _ _ 873 _ (by omega) (by omega), Term.subst, nfB 873 _ hk (by omega), nfB 873 _ hs (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 873 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 873 _))
      (freshInCtx_cons (nEx (nEx (not_mem_freeVars_ex_self 873 _))) (hFr 873 (Or.inr ⟨by omega, by omega⟩)))))
    (hG 873 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons (e3 63 (by omega) (by omega)) (freshInCtx_cons (e2 63 (by omega) (by omega))
      (freshInCtx_cons (e1 63 (by omega) (by omega)) (hFr 63 (Or.inl ⟨by omega, by omega⟩)))))
    (nEx (nEx (nEx (hBnf (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega))))))
    (hG 63 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have e4 : ∀ u, 64 ≤ u → u ≤ 66 → u ∉ (Form.ex 874 (.ex 875 (.ex 876
      (LiveCutBody k s (.var 60) (.var 61) (.var 62) (.var 63) (.var 874) (.var 875) (.var 876))))).freeVars := fun u h1 h2 =>
    nEx (nEx (nEx (hBnf (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)))))
  refine exE_below_eq 64 874 assumeHead
    (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
      liveCutBody_safe _ _ _ _ _ _ _ _ _ 874 (.var 64) (by decide) (outV (by decide))⟩⟩)
    (by simp only [Form.subst, show (875:Nat)≠874 by decide, show (876:Nat)≠874 by decide,
          show (60:Nat)≠874 by decide, show (61:Nat)≠874 by decide, show (62:Nat)≠874 by decide, show (63:Nat)≠874 by decide, ↓reduceIte,
          hsubBody _ _ _ _ _ _ _ _ _ 874 _ (by omega) (by omega), Term.subst, nfB 874 _ hk (by omega), nfB 874 _ hs (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 874 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 874 _))
      (freshInCtx_cons (nEx (nEx (not_mem_freeVars_ex_self 874 _)))
        (freshInCtx_cons (nEx (nEx (nEx (not_mem_freeVars_ex_self 874 _)))) (hFr 874 (Or.inr ⟨by omega, by omega⟩))))))
    (hG 874 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons (e4 64 (by omega) (by omega)) (freshInCtx_cons (e3 64 (by omega) (by omega))
      (freshInCtx_cons (e2 64 (by omega) (by omega)) (freshInCtx_cons (e1 64 (by omega) (by omega)) (hFr 64 (Or.inl ⟨by omega, by omega⟩))))))
    (nEx (nEx (hBnf (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)))))
    (hG 64 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have e5 : ∀ u, 65 ≤ u → u ≤ 66 → u ∉ (Form.ex 875 (.ex 876
      (LiveCutBody k s (.var 60) (.var 61) (.var 62) (.var 63) (.var 64) (.var 875) (.var 876)))).freeVars := fun u h1 h2 =>
    nEx (nEx (hBnf (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega))))
  refine exE_below_eq 65 875 assumeHead
    (Or.inr ⟨by simp [Term.vars], liveCutBody_safe _ _ _ _ _ _ _ _ _ 875 (.var 65) (by decide) (outV (by decide))⟩)
    (by simp only [Form.subst, show (876:Nat)≠875 by decide, show (60:Nat)≠875 by decide, show (61:Nat)≠875 by decide,
          show (62:Nat)≠875 by decide, show (63:Nat)≠875 by decide, show (64:Nat)≠875 by decide, ↓reduceIte,
          hsubBody _ _ _ _ _ _ _ _ _ 875 _ (by omega) (by omega), Term.subst, nfB 875 _ hk (by omega), nfB 875 _ hs (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 875 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 875 _))
      (freshInCtx_cons (nEx (nEx (not_mem_freeVars_ex_self 875 _)))
        (freshInCtx_cons (nEx (nEx (nEx (not_mem_freeVars_ex_self 875 _))))
          (freshInCtx_cons (nEx (nEx (nEx (nEx (not_mem_freeVars_ex_self 875 _))))) (hFr 875 (Or.inr ⟨by omega, by omega⟩)))))))
    (hG 875 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons (e5 65 (by omega) (by omega)) (freshInCtx_cons (e4 65 (by omega) (by omega))
      (freshInCtx_cons (e3 65 (by omega) (by omega)) (freshInCtx_cons (e2 65 (by omega) (by omega))
        (freshInCtx_cons (e1 65 (by omega) (by omega)) (hFr 65 (Or.inl ⟨by omega, by omega⟩)))))))
    (nEx (hBnf (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega))))
    (hG 65 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have e6 : 66 ∉ (Form.ex 876 (LiveCutBody k s (.var 60) (.var 61) (.var 62) (.var 63) (.var 64) (.var 65) (.var 876))).freeVars :=
    nEx (hBnf (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)))
  refine exE_below_eq 66 876 assumeHead
    (liveCutBody_safe _ _ _ _ _ _ _ _ _ 876 (.var 66) (by decide) (outV (by decide)))
    (by simp only [hsubBody _ _ _ _ _ _ _ _ _ 876 _ (by omega) (by omega), Term.subst,
          show (60:Nat)≠876 by decide, show (61:Nat)≠876 by decide, show (62:Nat)≠876 by decide,
          show (63:Nat)≠876 by decide, show (64:Nat)≠876 by decide, show (65:Nat)≠876 by decide, ↓reduceIte,
          nfB 876 _ hk (by omega), nfB 876 _ hs (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 876 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 876 _))
      (freshInCtx_cons (nEx (nEx (not_mem_freeVars_ex_self 876 _)))
        (freshInCtx_cons (nEx (nEx (nEx (not_mem_freeVars_ex_self 876 _))))
          (freshInCtx_cons (nEx (nEx (nEx (nEx (not_mem_freeVars_ex_self 876 _)))))
            (freshInCtx_cons (nEx (nEx (nEx (nEx (nEx (not_mem_freeVars_ex_self 876 _)))))) (hFr 876 (Or.inr ⟨by omega, by omega⟩))))))))
    (hG 876 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons e6 (freshInCtx_cons (e5 66 (by omega) (by omega)) (freshInCtx_cons (e4 66 (by omega) (by omega))
      (freshInCtx_cons (e3 66 (by omega) (by omega)) (freshInCtx_cons (e2 66 (by omega) (by omega))
        (freshInCtx_cons (e1 66 (by omega) (by omega)) (hFr 66 (Or.inl ⟨by omega, by omega⟩))))))))
    (hBnf (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)))
    (hG 66 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  exact weakSub (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))))))) hCont

/-! ## 3. Battle Prefix Builders (`battleSteps_one`, `battleSteps_extend`) -/

/-- Pack one transition step `(u, v)` into the inner existential of `BattleSteps`. -/
private theorem packStep {Γ : List Form} {b c i u v : Term}
    (hb : TermBelow 800 b) (hc : TermBelow 800 c) (hi : TermOutside 862 864 i)
    (hu : TermBelow 800 u) (hv : TermBelow 800 v)
    (h1 : Prov Γ (betaAt 860 b c i u)) (h2 : Prov Γ (betaAt 860 b c (.succ i) v))
    (h3 : Prov Γ (CandStepWorm u v)) :
    Prov Γ (.ex 862 (.ex 863
      (.and (betaAt 860 b c i (.var 862))
      (.and (betaAt 860 b c (.succ i) (.var 863))
            (CandStepWorm (.var 862) (.var 863)))))) := by
  have nfB : ∀ {a : Term} (x : Nat) (t : Term), TermBelow 800 a → 800 ≤ x → a.subst x t = a :=
    fun x t ha hx => term_subst_of_not_free _ x t (termBelow_not_mem ha hx)
  have nfi : ∀ x t, 862 ≤ x → x < 864 → i.subst x t = i := fun x t h1 h2 =>
    term_subst_of_not_free i x t (fun hm => by rcases hi x hm with h | h <;> omega)
  refine exI 862 u _ (Or.inr ⟨termBelow_not_mem hu (by omega),
    betaAt_safe (Or.inr (termBelow_not_mem hu (by omega))),
    betaAt_safe (Or.inr (termBelow_not_mem hu (by omega))),
    safe_of_boundIn_below (candStepWorm_boundIn _ _) hu⟩) ?_
  simp only [Form.ex, Form.and, Form.subst, show (863:Nat)≠862 by decide, ↓reduceIte,
    betaAt_subst (x := 862) (qVar := 860) (by decide),
    candStepWorm_subst _ _ 862 (Or.inl (by decide)), Term.subst,
    nfB 862 u hb (by omega), nfB 862 u hc (by omega), nfi 862 u (by omega) (by omega)]
  refine exI 863 v _ ⟨betaAt_safe (Or.inr (termBelow_not_mem hv (by omega))),
    betaAt_safe (Or.inr (termBelow_not_mem hv (by omega))),
    safe_of_boundIn_below (candStepWorm_boundIn _ _) hv⟩ ?_
  simpa only [Form.and, Form.subst, betaAt_subst (x := 863) (qVar := 860) (by decide),
    candStepWorm_subst _ _ 863 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    nfB 863 v hb (by omega), nfB 863 v hc (by omega), nfB 863 v hu (by omega),
    nfi 863 v (by omega) (by omega)] using andI h1 (andI h2 h3)

private theorem battleSteps_one {Γ : List Form} {b c s W1 : Term}
    (hb : TermBelow 800 b) (hc : TermBelow 800 c) (hs : TermBelow 800 s) (hW1 : TermBelow 800 W1)
    (hFr861 : FreshInCtx 861 Γ)
    (h0 : Prov Γ (betaAt 860 b c .zero (consT s .zero)))
    (h1 : Prov Γ (betaAt 860 b c (.succ .zero) W1))
    (hC : Prov Γ (CandStepWorm (consT s .zero) W1)) :
    Prov Γ (BattleSteps b c (.succ .zero) s) := by
  refine andI h0 (bAllI 861 (.succ .zero) hFr861 ?_)
  refine ltSuccE assumeHead (botE (negE (ltZeroCtx (.var 861)) assumeHead)) ?_
  let Δ1 := Form.eq (.var 861) .zero :: .lt (.var 861) (.succ .zero) :: Γ
  have heq : Prov Δ1 (.eq .zero (.var 861)) := eqSymm assumeHead
  have hb0 : Prov Δ1 (betaAt 860 b c (.var 861) (consT s .zero)) :=
    beta_congr 860 (termBelow_not_mem hb (by omega)) (termBelow_not_mem hc (by omega)) (by simp [Term.vars]) (termBelow_not_mem (termBelow_consT hs tb0) (by omega))
      (termBelow_not_mem hb (by omega)) (termBelow_not_mem hc (by omega)) (by simp [Term.vars]) (termBelow_not_mem (termBelow_consT hs tb0) (by omega))
      (eqRefl _) (eqRefl _) heq (eqRefl _) (weakHead (weakHead h0))
  have hb1 : Prov Δ1 (betaAt 860 b c (.succ (.var 861)) W1) :=
    beta_congr 860 (termBelow_not_mem hb (by omega)) (termBelow_not_mem hc (by omega)) (by simp [Term.vars]) (termBelow_not_mem hW1 (by omega))
      (termBelow_not_mem hb (by omega)) (termBelow_not_mem hc (by omega)) (by simp [Term.vars]) (termBelow_not_mem hW1 (by omega))
      (eqRefl _) (eqRefl _) (congrSucc heq) (eqRefl _) (weakHead (weakHead h1))
  exact packStep hb hc (fun z hz => by simp [Term.vars] at hz; exact Or.inl (by omega))
    (termBelow_consT hs tb0) hW1 hb0 hb1 (weakHead (weakHead hC))

private theorem battleSteps_extend {Γ : List Form} {b c b' c' k s W WN : Term}
    (hb : TermBelow 800 b) (hc : TermBelow 800 c) (hb' : TermBelow 800 b') (hc' : TermBelow 800 c')
    (hk : TermBelow 800 k) (hs : TermBelow 800 s) (hW : TermBelow 800 W) (hWN : TermBelow 800 WN)
    (hFr : ∀ u, u = 77 ∨ u = 78 ∨ (861 ≤ u ∧ u ≤ 863) → FreshInCtx u Γ)
    (hNotIn : ∀ u, u = 75 ∨ u = 76 ∨ u = 77 ∨ u = 78 →
      u ∉ b.vars ∧ u ∉ c.vars ∧ u ∉ b'.vars ∧ u ∉ c'.vars ∧ u ∉ k.vars ∧ u ∉ s.vars ∧ u ∉ W.vars ∧ u ∉ WN.vars)
    (hPre : Prov Γ (BattleSteps b c k s))
    (hWk : Prov Γ (betaAt 860 b c k W))
    (hCand : Prov Γ (CandStepWorm W WN))
    (hPres : Prov Γ (.bAll 75 (.succ k) (.all 76 (.imp (betaAt 860 b c (.var 75) (.var 76)) (betaAt 860 b' c' (.var 75) (.var 76))))))
    (hNew : Prov Γ (betaAt 860 b' c' (.succ k) WN)) :
    Prov Γ (BattleSteps b' c' (.succ k) s) := by
  have h75 := hNotIn 75 (Or.inl rfl)
  have h76 := hNotIn 76 (Or.inr (Or.inl rfl))
  have hInstPres : ∀ {Δ : List Form} {i v : Term},
      (75 ∉ i.vars ∧ 76 ∉ i.vars ∧ 860 ∉ i.vars) → (76 ∉ v.vars ∧ 860 ∉ v.vars) →
      Prov Δ (.bAll 75 (.succ k) (.all 76 (.imp (betaAt 860 b c (.var 75) (.var 76)) (betaAt 860 b' c' (.var 75) (.var 76))))) →
      Prov Δ (.lt i (.succ k)) → Prov Δ (betaAt 860 b c i v) → Prov Δ (betaAt 860 b' c' i v) := by
    intro Δ i v hi hv hP hLt hOld
    have h1 := bAllE 75 (.succ k) i (.all 76 (.imp (betaAt 860 b c (.var 75) (.var 76)) (betaAt 860 b' c' (.var 75) (.var 76))))
      (by simp [Term.vars, h75.2.2.2.2.1])
      (Or.inr ⟨hi.2.1, betaAt_safe (Or.inr hi.2.2), betaAt_safe (Or.inr hi.2.2)⟩) hP hLt
    simp only [Form.subst, show (76:Nat)≠75 by decide, ↓reduceIte, betaAt_subst (x := 75) (qVar := 860) (by decide), Term.subst,
      term_subst_of_not_free b 75 i h75.1, term_subst_of_not_free c 75 i h75.2.1,
      term_subst_of_not_free b' 75 i h75.2.2.1, term_subst_of_not_free c' 75 i h75.2.2.2.1] at h1
    have h2 := allE 76 v (.imp (betaAt 860 b c i (.var 76)) (betaAt 860 b' c' i (.var 76)))
      ⟨betaAt_safe (Or.inr hv.2), betaAt_safe (Or.inr hv.2)⟩ h1
    simp only [Form.subst, betaAt_subst (x := 76) (qVar := 860) (by decide), Term.subst, ↓reduceIte,
      term_subst_of_not_free b 76 v h76.1, term_subst_of_not_free c 76 v h76.2.1,
      term_subst_of_not_free b' 76 v h76.2.2.1, term_subst_of_not_free c' 76 v h76.2.2.2.1,
      term_subst_of_not_free i 76 v hi.2.1] at h2
    exact impE h2 hOld
  have hBase0 : Prov Γ (betaAt 860 b' c' .zero (consT s .zero)) :=
    hInstPres ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨not_mem_consT h76.2.2.2.2.2.1 (by simp [Term.vars]), termBelow_not_mem (termBelow_consT hs tb0) (by omega)⟩
      hPres (zeroLtSucc k) (andEL hPre)
  refine andI hBase0 (bAllI 861 (.succ k) (hFr 861 (Or.inr (Or.inr ⟨by omega, by omega⟩))) ?_)
  refine ltSuccE assumeHead ?_ ?_
  · -- Case `v861 < k`: unpack step from `hPre`, transport both `betaAt` entries via `hInstPres`
    let Δl := Form.lt (.var 861) k :: .lt (.var 861) (.succ k) :: Γ
    have hExOld : Prov Δl (.ex 862 (.ex 863
        (.and (betaAt 860 b c (.var 861) (.var 862))
        (.and (betaAt 860 b c (.succ (.var 861)) (.var 863))
              (CandStepWorm (.var 862) (.var 863)))))) :=
      bAllE_self 861 k _ (andER (weakHead (weakHead hPre))) assumeHead
    have hFrL : ∀ u, u = 77 ∨ u = 78 ∨ u = 862 ∨ u = 863 → FreshInCtx u Δl := fun u hu => by
      have hkU : u ∉ k.vars := by
        rcases hu with rfl | rfl | rfl | rfl
        · exact (hNotIn 77 (Or.inr (Or.inr (Or.inl rfl)))).2.2.2.2.1
        · exact (hNotIn 78 (Or.inr (Or.inr (Or.inr rfl)))).2.2.2.2.1
        · exact termBelow_not_mem hk (by omega)
        · exact termBelow_not_mem hk (by omega)
      exact freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]; rcases hu with rfl | rfl | rfl | rfl <;> decide) hkU)
        (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]; rcases hu with rfl | rfl | rfl | rfl <;> decide) hkU)
          (hFr u (by rcases hu with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr ⟨by omega, by omega⟩); exact Or.inr (Or.inr ⟨by omega, by omega⟩))))
    let tgt := Form.ex 862 (.ex 863
      (.and (betaAt 860 b' c' (.var 861) (.var 862))
      (.and (betaAt 860 b' c' (.succ (.var 861)) (.var 863))
            (CandStepWorm (.var 862) (.var 863)))))
    have hTgtNf : ∀ u, u = 77 ∨ u = 78 ∨ u = 862 ∨ u = 863 → u ∉ tgt.freeVars := fun u hu => by
      rcases hu with rfl | rfl | rfl | rfl
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
          (betaAt_not_free (hNotIn 77 (Or.inr (Or.inr (Or.inl rfl)))).2.2.1 (hNotIn 77 (Or.inr (Or.inr (Or.inl rfl)))).2.2.2.1 (by simp [Term.vars]) (by simp [Term.vars]))
          (not_mem_freeVars_and (betaAt_not_free (hNotIn 77 (Or.inr (Or.inr (Or.inl rfl)))).2.2.1 (hNotIn 77 (Or.inr (Or.inr (Or.inl rfl)))).2.2.2.1 (by simp [Term.vars]) (by simp [Term.vars]))
            (candStepWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])))))))
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
          (betaAt_not_free (hNotIn 78 (Or.inr (Or.inr (Or.inr rfl)))).2.2.1 (hNotIn 78 (Or.inr (Or.inr (Or.inr rfl)))).2.2.2.1 (by simp [Term.vars]) (by simp [Term.vars]))
          (not_mem_freeVars_and (betaAt_not_free (hNotIn 78 (Or.inr (Or.inr (Or.inr rfl)))).2.2.1 (hNotIn 78 (Or.inr (Or.inr (Or.inr rfl)))).2.2.2.1 (by simp [Term.vars]) (by simp [Term.vars]))
            (candStepWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])))))))
      · exact not_mem_freeVars_ex_self 862 _
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 863 _))
    have nfB : ∀ {a : Term} (x : Nat) (t : Term), TermBelow 800 a → 800 ≤ x → a.subst x t = a :=
      fun x t ha hx => term_subst_of_not_free _ x t (termBelow_not_mem ha hx)
    refine exE_below_eq 77 862 hExOld
      (Or.inr ⟨by simp [Term.vars], betaAt_safe (Or.inr (by decide)), betaAt_safe (Or.inr (by decide)),
        safe_of_boundIn_below (candStepWorm_boundIn _ _) (tbv 77)⟩)
      (by simp only [Form.ex, Form.and, Form.subst, show (863:Nat)≠862 by decide, show (861:Nat)≠862 by decide, ↓reduceIte,
            betaAt_subst (x := 862) (qVar := 860) (by decide), candStepWorm_subst _ _ 862 (Or.inl (by decide)),
            Term.subst, nfB 862 _ hb (by omega), nfB 862 _ hc (by omega)]; rfl)
      (hFrL 862 (Or.inr (Or.inr (Or.inl rfl)))) (hTgtNf 862 (Or.inr (Or.inr (Or.inl rfl))))
      (hFrL 77 (Or.inl rfl))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (betaAt_not_free (hNotIn 77 (Or.inr (Or.inr (Or.inl rfl)))).1 (hNotIn 77 (Or.inr (Or.inr (Or.inl rfl)))).2.1 (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_and (betaAt_not_free (hNotIn 77 (Or.inr (Or.inr (Or.inl rfl)))).1 (hNotIn 77 (Or.inr (Or.inr (Or.inl rfl)))).2.1 (by simp [Term.vars]) (by simp [Term.vars]))
          (candStepWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))
      (hTgtNf 77 (Or.inl rfl)) (by decide) ?_
    have h78Body : 78 ∉ (Form.and (betaAt 860 b c (.var 861) (.var 77))
        (.and (betaAt 860 b c (.succ (.var 861)) (.var 863)) (CandStepWorm (.var 77) (.var 863)))).freeVars :=
      not_mem_freeVars_and
        (betaAt_not_free (hNotIn 78 (Or.inr (Or.inr (Or.inr rfl)))).1 (hNotIn 78 (Or.inr (Or.inr (Or.inr rfl)))).2.1 (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_and (betaAt_not_free (hNotIn 78 (Or.inr (Or.inr (Or.inr rfl)))).1 (hNotIn 78 (Or.inr (Or.inr (Or.inr rfl)))).2.1 (by simp [Term.vars]) (by simp [Term.vars]))
          (candStepWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])))
    refine exE_below_eq 78 863 assumeHead
      ⟨betaAt_safe (Or.inr (by decide)), betaAt_safe (Or.inr (by decide)),
        safe_of_boundIn_below (candStepWorm_boundIn _ _) (tbv 78)⟩
      (by simp only [Form.subst, show (861:Nat)≠863 by decide, show (77:Nat)≠863 by decide, ↓reduceIte,
            betaAt_subst (x := 863) (qVar := 860) (by decide), candStepWorm_subst _ _ 863 (Or.inl (by decide)),
            Term.subst, nfB 863 _ hb (by omega), nfB 863 _ hc (by omega)]; rfl)
      (freshInCtx_cons (not_mem_freeVars_ex_self 863 _) (hFrL 863 (Or.inr (Or.inr (Or.inr rfl))))) (hTgtNf 863 (Or.inr (Or.inr (Or.inr rfl))))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr h78Body)) (hFrL 78 (Or.inr (Or.inl rfl)))) h78Body
      (hTgtNf 78 (Or.inr (Or.inl rfl))) (by decide) ?_
    let Δl2 := Form.and (betaAt 860 b c (.var 861) (.var 77)) (.and (betaAt 860 b c (.succ (.var 861)) (.var 78)) (CandStepWorm (.var 77) (.var 78))) ::
      .ex 863 (.and (betaAt 860 b c (.var 861) (.var 77)) (.and (betaAt 860 b c (.succ (.var 861)) (.var 863)) (CandStepWorm (.var 77) (.var 863)))) :: Δl
    have hNew1 : Prov Δl2 (betaAt 860 b' c' (.var 861) (.var 77)) :=
      hInstPres ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead (weakHead (weakHead (weakHead hPres))))
        (weakHead (weakHead (weakHead assumeHead))) (andEL assumeHead)
    have hNew2 : Prov Δl2 (betaAt 860 b' c' (.succ (.var 861)) (.var 78)) :=
      hInstPres ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead (weakHead (weakHead (weakHead hPres))))
        (succLtSucc (weakHead (weakHead assumeHead))) (andEL (andER assumeHead))
    exact packStep hb' hc' (fun z hz => by simp [Term.vars] at hz; exact Or.inl (by omega))
      (tbv 77) (tbv 78) hNew1 hNew2 (andER (andER assumeHead))
  · -- Case `v861 = k`: use preserved `W` at `k` and newly appended `WN` at `succ k`
    let Δr := Form.eq (.var 861) k :: .lt (.var 861) (.succ k) :: Γ
    have hWk' : Prov Δr (betaAt 860 b' c' k W) :=
      hInstPres ⟨h75.2.2.2.2.1, h76.2.2.2.2.1, termBelow_not_mem hk (by omega)⟩
        ⟨h76.2.2.2.2.2.2.1, termBelow_not_mem hW (by omega)⟩
        (weakHead (weakHead hPres)) (ltSuccSelf k) (weakHead (weakHead hWk))
    have hAt1 : Prov Δr (betaAt 860 b' c' (.var 861) W) :=
      beta_congr 860 (termBelow_not_mem hb' (by omega)) (termBelow_not_mem hc' (by omega)) (termBelow_not_mem hk (by omega)) (termBelow_not_mem hW (by omega))
        (termBelow_not_mem hb' (by omega)) (termBelow_not_mem hc' (by omega)) (by simp [Term.vars]) (termBelow_not_mem hW (by omega))
        (eqRefl _) (eqRefl _) (eqSymm assumeHead) (eqRefl _) hWk'
    have hAt2 : Prov Δr (betaAt 860 b' c' (.succ (.var 861)) WN) :=
      beta_congr 860 (termBelow_not_mem hb' (by omega)) (termBelow_not_mem hc' (by omega)) (termBelow_not_mem (termBelow_succ hk) (by omega)) (termBelow_not_mem hWN (by omega))
        (termBelow_not_mem hb' (by omega)) (termBelow_not_mem hc' (by omega)) (by simp [Term.vars]) (termBelow_not_mem hWN (by omega))
        (eqRefl _) (eqRefl _) (congrSucc (eqSymm assumeHead)) (eqRefl _) (weakHead (weakHead hNew))
    exact packStep hb' hc' (fun z hz => by simp [Term.vars] at hz; exact Or.inl (by omega))
      hW hWN hAt1 hAt2 (weakHead (weakHead hCand))

/-! ## 4. Main Bridge Theorems (`halt_to_battle_pos`, `total_implies_seeded_battle`) -/

private theorem cb_var0 : CleanBelow (.var 0) := ⟨clean_var_low (by decide), termBelow_var (by decide)⟩
private theorem cb_var1 : CleanBelow (.var 1) := ⟨clean_var_low (by decide), termBelow_var (by decide)⟩

/-- Any positive unary halting trace of `SeededUnaryEntry.guard` (with `0 < var 0`)
    yields a β-coded terminating `CandStepWorm` battle from `[var 0]`. -/
theorem halt_to_battle_pos :
    Derives (.all 0 (.imp (.lt .zero (.var 0))
      (.imp (.ex 1 Stair28.SeededUnaryPA.haltFormula) (ExBattleAt (.var 0))))) := by
  change Prov [] _
  refine allI 0 (freshInCtx_nil 0) (impI (impI ?_))
  have hExNf : ∀ u, 1 ≤ u → u ∉ (ExBattleAt (.var 0)).freeVars := fun u hu =>
    exBattleAt_not_free (by simp [Term.vars]; omega)
  -- Unpack `∃ 1` and `registers = ∃ 2..7` from `Stair28.SeededUnaryPA.haltFormula`
  refine exE 1 (freshInCtx_cons (not_mem_freeVars_ex_self 1 _)
    (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _)))
    (hExNf 1 (by omega)) assumeHead ?_
  have hHaltEq : Prov (Stair28.SeededUnaryPA.haltFormula :: .ex 1 Stair28.SeededUnaryPA.haltFormula :: [.lt .zero (.var 0)])
      (.ex 2 (.ex 3 (.ex 4 (.ex 5 (.ex 6 (.ex 7 (.and initAtZero guardTrace))))))) := by
    change Prov _ (TMLibPA.TraceWitness.registers (.and initAtZero guardTrace))
    rw [← haltFormula_eq]; exact assumeHead
  have hFrPre : ∀ u, 2 ≤ u → FreshInCtx u [Stair28.SeededUnaryPA.haltFormula, .ex 1 Stair28.SeededUnaryPA.haltFormula, .lt .zero (.var 0)] := fun u hu => by
    have hH : u ∉ Stair28.SeededUnaryPA.haltFormula.freeVars := fun hm => by
      rcases TMLibPA.UnaryTrace.halt_free Stair28.SeededUnaryEntry.guard 1 u hm with h | h <;> omega
    exact freshInCtx_cons hH (freshInCtx_cons (not_mem_freeVars_ex (Or.inr hH))
      (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega)) (freshInCtx_nil _)))
  have nEx : ∀ {x u : Nat} {f : Form}, u ∉ f.freeVars → u ∉ (Form.ex x f).freeVars := fun h => not_mem_freeVars_ex (Or.inr h)
  refine exE 2 (hFrPre 2 (by omega)) (hExNf 2 (by omega)) hHaltEq ?_
  refine exE 3 (freshInCtx_cons (not_mem_freeVars_ex_self 3 _) (hFrPre 3 (by omega))) (hExNf 3 (by omega)) assumeHead ?_
  refine exE 4 (freshInCtx_cons (not_mem_freeVars_ex_self 4 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 4 _)) (hFrPre 4 (by omega)))) (hExNf 4 (by omega)) assumeHead ?_
  refine exE 5 (freshInCtx_cons (not_mem_freeVars_ex_self 5 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 5 _)) (freshInCtx_cons (nEx (nEx (not_mem_freeVars_ex_self 5 _))) (hFrPre 5 (by omega))))) (hExNf 5 (by omega)) assumeHead ?_
  refine exE 6 (freshInCtx_cons (not_mem_freeVars_ex_self 6 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 6 _)) (freshInCtx_cons (nEx (nEx (not_mem_freeVars_ex_self 6 _))) (freshInCtx_cons (nEx (nEx (nEx (not_mem_freeVars_ex_self 6 _)))) (hFrPre 6 (by omega)))))) (hExNf 6 (by omega)) assumeHead ?_
  refine exE 7 (freshInCtx_cons (not_mem_freeVars_ex_self 7 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 7 _)) (freshInCtx_cons (nEx (nEx (not_mem_freeVars_ex_self 7 _))) (freshInCtx_cons (nEx (nEx (nEx (not_mem_freeVars_ex_self 7 _)))) (freshInCtx_cons (nEx (nEx (nEx (nEx (not_mem_freeVars_ex_self 7 _))))) (hFrPre 7 (by omega))))))) (hExNf 7 (by omega)) assumeHead ?_
  -- Drop existential shells via `ofDerives (impI ...)` into clean context `[guardTrace, initExtracted, .lt .zero (.var 0)]`!
  have hMain : Prov [guardTrace, initExtracted, .lt .zero (.var 0)] (ExBattleAt (.var 0)) := by
    let Δinit := [guardTrace, initExtracted, .lt .zero (.var 0)]
    have hFrInit : ∀ u, 40 ≤ u → FreshInCtx u Δinit := fun u hu =>
      freshInCtx_cons (guardTrace_not_free (by omega))
        (freshInCtx_cons (initExtracted_not_free (by omega))
          (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega)) (freshInCtx_nil _)))
    -- Step 1: extract `40 = xk1` (`PushRun dX (var 0) 0 v40 ∧ AtRow 0 qFETCH 0 (dG :: v40)`)
    have hEx40 : Prov Δinit (.ex 40 (.and (PushRun (.num dX) (.var 0) .zero (.var 40))
        (AtRow .zero (.num qFETCH) .zero (push7 dG (.var 40))))) :=
      impE (ofDerives initExtracted_to_atRow) (weakHead assumeHead)
    refine exE 40 (hFrInit 40 (by omega)) (hExNf 40 (by omega)) hEx40 ?_
    let Δ0 := [PushRun (.num dX) (.var 0) .zero (.var 40), AtRow .zero (.num qFETCH) .zero (push7 dG (.var 40)),
      guardTrace, .lt .zero (.var 0)]
    have hToΔ0 : Prov Δ0 (ExBattleAt (.var 0)) →
        Prov (Form.and (PushRun (.num dX) (.var 0) .zero (.var 40)) (AtRow .zero (.num qFETCH) .zero (push7 dG (.var 40))) :: Δinit)
          (ExBattleAt (.var 0)) := fun h =>
      impE (impE (impE (impE (ofDerives (impI (impI (impI (impI h)))))
        (weakHead (weakHead (weakHead assumeHead)))) (weakHead assumeHead)) (andER assumeHead)) (andEL assumeHead)
    refine hToΔ0 ?_
    have hFr0 : ∀ u, 41 ≤ u → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
      (freshInCtx_cons (not_mem_freeVars_atRow (by omega) (by simp [Term.vars]) (not_mem_vars_num u qFETCH) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars]; omega)))
      (freshInCtx_cons (guardTrace_not_free (by omega))
      (freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
    -- Step 2: `casesNat 41 (.var 0)` gives `v0 = succ v41` (zero branch contradicts `0 < v0`)
    refine casesNat 41 (.var 0) (by simp [Term.vars]) (hFr0 41 (by omega)) (hExNf 41 (by omega))
      (botE (negE (neZeroOfPos (weakHead (weakHead (weakHead (weakHead assumeHead))))) assumeHead)) ?_
    let Δ1 := Form.eq (.var 0) (.succ (.var 41)) :: Δ0
    have hFr1 : ∀ u, 42 ≤ u → FreshInCtx u Δ1 := fun u hu =>
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by omega))
    have hRunS : Prov Δ1 (PushRun (.num dX) (.succ (.var 41)) .zero (.var 40)) :=
      pushRun_congr (to900 (termBelow_num 800 dX)) (to900v 0) (to900 tb0) (to900v 40)
        (to900 (termBelow_num 800 dX)) (to900 (termBelow_succ (tbv 41))) (to900 tb0) (to900v 40)
        (eqRefl _) assumeHead (eqRefl _) (eqRefl _) (weakHead assumeHead)
    -- Step 3: `positive_guard_cut` → `CutStepResult 0 [succ v41]`, unpack into `42..46`
    have hCut1 : Prov Δ1 (CutStepResult .zero (consT (.succ (.var 41)) .zero)) :=
      positive_guard_cut cb_zero (cbv 41) (cbv 40)
        (weakHead (weakHead (weakHead assumeHead))) hRunS (weakHead (weakHead assumeHead))
    refine cutStepResult_elim 42 43 44 45 46
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      cb_zero (cb_consT (cb_succ (cbv 41)) cb_zero)
      (fun u hu => ⟨by simp [Term.vars], not_mem_consT (by simp [Term.vars]; rcases hu with rfl | rfl | rfl | rfl | rfl <;> decide) (by simp [Term.vars])⟩)
      (hFr1 42 (by omega)) (hFr1 43 (by omega)) (hFr1 44 (by omega)) (hFr1 45 (by omega)) (hFr1 46 (by omega))
      (hExNf 42 (by omega)) (hExNf 43 (by omega)) (hExNf 44 (by omega)) (hExNf 45 (by omega)) (hExNf 46 (by omega)) hCut1 ?_
    let Δ2 := cutStepBody .zero (consT (.succ (.var 41)) .zero) (.var 42) (.var 43) (.var 44) (.var 45) (.var 46) :: Δ1
    have hFr2 : ∀ u, 50 ≤ u → FreshInCtx u Δ2 := fun u hu =>
      freshInCtx_cons (cutStepBody_not_free (by omega) (by simp [Term.vars])
        (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]))
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr1 u (by omega))
    -- Step 4: build step-1 β-sequence `(50=b1, 51=c1)` coding `[consT v0 0, v44]`
    let s0 := consT (.var 0) .zero
    have hInit0 : Prov Δ2 (betaAt 860 s0 (.succ s0) .zero s0) :=
      beta_init 860 s0 (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))
    have hApp50 : Prov Δ2 (.ex 50 (.ex 51
        (.and (.bAll 52 (.succ .zero) (.all 53 (.imp (betaAt 860 s0 (.succ s0) (.var 52) (.var 53))
                                                     (betaAt 860 (.var 50) (.var 51) (.var 52) (.var 53)))))
              (betaAt 860 (.var 50) (.var 51) (.succ .zero) (.var 44))))) :=
      beta_append_any 50 51 52 53 860 s0 (.succ s0) (.succ .zero) (.var 44) (by decide)
        (fun u hu => by
          have hne : u ≠ 0 ∧ u ≠ 44 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl | rfl | rfl <;> decide
          exact ⟨not_mem_consT (by simp [Term.vars, hne.1]) (by simp [Term.vars]),
            not_mem_consT (by simp [Term.vars, hne.1]) (by simp [Term.vars]),
            by simp [Term.vars], by simp [Term.vars, hne.2]⟩)
    refine exE2 50 51 (hFr2 50 (by omega)) (hFr2 51 (by omega)) (hExNf 50 (by omega)) (hExNf 51 (by omega)) hApp50 ?_
    let Δ3 := Form.and (.bAll 52 (.succ .zero) (.all 53 (.imp (betaAt 860 s0 (.succ s0) (.var 52) (.var 53))
        (betaAt 860 (.var 50) (.var 51) (.var 52) (.var 53)))))
      (betaAt 860 (.var 50) (.var 51) (.succ .zero) (.var 44)) :: Δ2
    have hBeta0_3 : Prov Δ3 (betaAt 860 (.var 50) (.var 51) .zero s0) := by
      have h52 := bAllE (Γ := Δ3) 52 (.succ .zero) .zero (.all 53 (.imp (betaAt 860 s0 (.succ s0) (.var 52) (.var 53))
          (betaAt 860 (.var 50) (.var 51) (.var 52) (.var 53))))
        (by simp [Term.vars]) (Or.inr ⟨by simp [Term.vars], betaAt_safe (Or.inr (by simp [Term.vars])), betaAt_safe (Or.inr (by simp [Term.vars]))⟩)
        (andEL assumeHead) (zeroLtSucc .zero)
      simp only [Form.subst, show (53:Nat)≠52 by decide, ↓reduceIte, betaAt_subst (x := 52) (qVar := 860) (by decide),
        Term.subst, s0, consT_subst, show (0:Nat)≠52 by decide, show (50:Nat)≠52 by decide, show (51:Nat)≠52 by decide] at h52
      have h53 := allE 53 s0 (.imp (betaAt 860 s0 (.succ s0) .zero (.var 53)) (betaAt 860 (.var 50) (.var 51) .zero (.var 53)))
        ⟨betaAt_safe (Or.inr (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))),
         betaAt_safe (Or.inr (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))⟩ h52
      simp only [Form.subst, betaAt_subst (x := 53) (qVar := 860) (by decide), Term.subst, ↓reduceIte, s0, consT_subst,
        show (0:Nat)≠53 by decide, show (50:Nat)≠53 by decide, show (51:Nat)≠53 by decide] at h53
      exact impE h53 (weakHead hInit0)
    have hFr861_3 : FreshInCtx 861 Δ3 :=
      freshInCtx_cons (not_mem_freeVars_and
        (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars], not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
          (betaAt_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars]))
          (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))⟩))
        (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr2 861 (by omega))
    have hCand1 : Prov Δ3 (CandStepWorm s0 (.var 44)) :=
      candStepWorm_congr (termBelow_consT (termBelow_succ (tbv 41)) tb0) (tbv 44)
        (termBelow_consT (tbv 0) tb0) (tbv 44)
        (cons_congr (eqSymm (weakHead (weakHead assumeHead))) (eqRefl _)) (eqRefl _)
        (andER (andER (andER (andER (andER (andEL (weakHead assumeHead)))))))
    have hSteps1 : Prov Δ3 (BattleSteps (.var 50) (.var 51) (.succ .zero) (.var 0)) :=
      battleSteps_one (tbv 50) (tbv 51) (tbv 0) (tbv 44) hFr861_3 hBeta0_3 (andER assumeHead) hCand1
    have hLive1 : Prov Δ3 (LiveCutAt (.succ .zero) (.var 0)) :=
      liveCutAt_intro (cb_succ cb_zero) cb_var0 (cbv 50) (cbv 51) (cbv 42) (cbv 43) (cbv 44) (cbv 45) (cbv 46)
        (andI hSteps1 (andI (andER assumeHead)
          (andI (andEL (andEL (weakHead assumeHead)))
          (andI (andEL (andER (andER (andEL (weakHead assumeHead)))))
          (andI (andEL (andER (andER (andER (andEL (weakHead assumeHead))))))
          (andI (andEL (andER (andER (andER (andER (andEL (weakHead assumeHead)))))))
          (andI (succLeOfLt (andEL (andER (weakHead assumeHead))))
                (andER (andER (weakHead assumeHead))))))))))
    -- Step 5: drop into ultra-clean `[LiveCutAt 1 (var 0), guardTrace]` and run `indOn 70`!
    have hIndMain : Prov [LiveCutAt (.succ .zero) (.var 0), guardTrace] (ExBattleAt (.var 0)) := by
      let Δb := [LiveCutAt (.succ .zero) (.var 0), guardTrace]
      have hFrB : ∀ u, 40 ≤ u → FreshInCtx u Δb := fun u hu =>
        freshInCtx_cons (liveCutAt_not_free (by omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
          (freshInCtx_cons (guardTrace_not_free (by omega)) (freshInCtx_nil _))
      let P (k : Term) : Form := .or (ExBattleAt (.var 0)) (LiveCutAt (.succ k) (.var 0))
      have hPSub : ∀ k u, (P k).subst 70 u = P (k.subst 70 u) := fun k u => by
        simp only [P, Form.or, Form.subst, exBattleAt_subst (.var 0) 70 (Or.inl (by decide)),
          liveCutAt_subst _ _ 70 (Or.inl (by decide)), Term.subst, show (0:Nat)≠70 by decide, ↓reduceIte]
      have hAll70 : Prov Δb (.all 70 (P (.var 70))) := by
        refine indOn 70 (P (.var 70)) (hFrB 70 (by omega)) ?_ ?_
        · rw [hPSub]; simp only [Term.subst, ↓reduceIte]; exact orIR assumeHead
        · rw [hPSub]; simp only [Term.subst, ↓reduceIte]
          refine orE assumeHead (orIL assumeHead) ?_
          let Δs0 := LiveCutAt (.succ (.var 70)) (.var 0) :: P (.var 70) :: Δb
          have hFrS0 : ∀ u, (60 ≤ u ∧ u ≤ 69) ∨ (71 ≤ u ∧ u ≤ 78) ∨ (861 ≤ u ∧ u ≤ 876) → FreshInCtx u Δs0 := fun u hu => by
            have hne0 : u ≠ 0 := by omega
            have hne70 : u ≠ 70 := by omega
            exact freshInCtx_cons (liveCutAt_not_free (by omega) (by simp [Term.vars, hne70]) (by simp [Term.vars, hne0]))
              (freshInCtx_cons (not_mem_freeVars_or (exBattleAt_not_free (by simp [Term.vars, hne0]))
                (liveCutAt_not_free (by omega) (by simp [Term.vars, hne70]) (by simp [Term.vars, hne0]))) (hFrB u (by omega)))
          have hGoalNf : ∀ u, (60 ≤ u ∧ u ≤ 69) ∨ (71 ≤ u ∧ u ≤ 78) ∨ (861 ≤ u ∧ u ≤ 876) → u ∉ (P (.succ (.var 70))).freeVars := fun u hu =>
            not_mem_freeVars_or (exBattleAt_not_free (by simp [Term.vars]; omega))
              (liveCutAt_not_free (by omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          refine liveCutAt_elim (cb_succ (cbv 70)) cb_var0
            (fun u h1 h2 => ⟨by simp [Term.vars]; omega, by simp [Term.vars]; omega⟩)
            (fun u hu => hFrS0 u (by rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨h1, by omega⟩; exact Or.inr (Or.inr ⟨by omega, h2⟩)))
            (fun u hu => hGoalNf u (by rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨h1, by omega⟩; exact Or.inr (Or.inr ⟨by omega, h2⟩)))
            assumeHead ?_
          -- `60=b, 61=c, 62=w, 63=w0, 64=W, 65=pos, 66=t`
          let Δs1 := LiveCutBody (.succ (.var 70)) (.var 0) (.var 60) (.var 61) (.var 62) (.var 63) (.var 64) (.var 65) (.var 66) :: Δs0
          refine orE (em (AllZero (.var 64))) ?_ ?_
          · -- `AllZero W`: terminate immediately into `ExBattleAt (.var 0)`!
            have fBody : Prov (AllZero (.var 64) :: Δs1) (LiveCutBody (.succ (.var 70)) (.var 0) (.var 60) (.var 61) (.var 62) (.var 63) (.var 64) (.var 65) (.var 66)) := weakHead assumeHead
            have hEnd864 : Prov (AllZero (.var 64) :: Δs1) (.ex 864 (.and (betaAt 860 (.var 60) (.var 61) (.succ (.var 70)) (.var 864)) (AllZero (.var 864)))) := by
              refine exI 864 (.var 64) _ ⟨betaAt_safe (Or.inr (by decide)), safe_of_boundIn_below (allZero_boundIn _) (tbv 64)⟩ ?_
              simp only [Form.and, Form.subst, betaAt_subst (x := 864) (qVar := 860) (by decide),
                allZero_subst _ 864 (Or.inl (by decide)), Term.subst, show (60:Nat)≠864 by decide,
                show (61:Nat)≠864 by decide, show (70:Nat)≠864 by decide, ↓reduceIte]
              exact andI (andEL (andER fBody)) assumeHead
            have hRun : Prov (AllZero (.var 64) :: Δs1) (WormBattleRunAt (.var 60) (.var 61) (.succ (.var 70)) (.var 0)) :=
              andI (andEL (andEL fBody)) (andI (andER (andEL fBody)) hEnd864)
            exact orIL (exBattleAt_intro (tbv 60) (tbv 61) (termBelow_succ (tbv 70)) (tbv 0)
              ⟨by simp [Term.vars], by simp [Term.vars]⟩ (by simp [Term.vars])
              ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ hRun)
          · -- `¬ AllZero W`: advance one full positive cut via `positive_cut_step` + `beta_append_any`!
            let Δs2 := Form.neg (AllZero (.var 64)) :: Δs1
            have hFrS2 : ∀ u, (67 ≤ u ∧ u ≤ 69) ∨ (71 ≤ u ∧ u ≤ 78) ∨ (861 ≤ u ∧ u ≤ 863) → FreshInCtx u Δs2 := fun u hu =>
              freshInCtx_cons (not_mem_freeVars_neg (allZero_not_free (by simp [Term.vars]; omega)))
                (freshInCtx_cons (liveCutBody_not_free (by omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                  (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                  (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                  (hFrS0 u (by omega)))
            have fB2 : Prov Δs2 (LiveCutBody (.succ (.var 70)) (.var 0) (.var 60) (.var 61) (.var 62) (.var 63) (.var 64) (.var 65) (.var 66)) := weakHead assumeHead
            have fTr2 : Prov Δs2 guardTrace := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
            have hCut : Prov Δs2 (CutStepResult (.var 66) (.var 64)) :=
              positive_cut_step (cbv 66) (cbv 62) (cbv 64) (cbv 63) (cbv 65) fTr2
                (andEL (andER (andER fB2))) (andEL (andER (andER (andER fB2)))) assumeHead
                (andEL (andER (andER (andER (andER fB2))))) (andEL (andER (andER (andER (andER (andER fB2))))))
                (andER (andER (andER (andER (andER (andER (andER fB2)))))))
            refine cutStepResult_elim 67 68 69 71 72
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (cbv 66) (cbv 64)
              (fun u hu => ⟨by simp [Term.vars]; rcases hu with rfl | rfl | rfl | rfl | rfl <;> decide,
                            by simp [Term.vars]; rcases hu with rfl | rfl | rfl | rfl | rfl <;> decide⟩)
              (hFrS2 67 (Or.inl ⟨by omega, by omega⟩)) (hFrS2 68 (Or.inl ⟨by omega, by omega⟩))
              (hFrS2 69 (Or.inl ⟨by omega, by omega⟩)) (hFrS2 71 (Or.inr (Or.inl ⟨by omega, by omega⟩)))
              (hFrS2 72 (Or.inr (Or.inl ⟨by omega, by omega⟩)))
              (hGoalNf 67 (Or.inl ⟨by omega, by omega⟩)) (hGoalNf 68 (Or.inl ⟨by omega, by omega⟩))
              (hGoalNf 69 (Or.inl ⟨by omega, by omega⟩)) (hGoalNf 71 (Or.inr (Or.inl ⟨by omega, by omega⟩)))
              (hGoalNf 72 (Or.inr (Or.inl ⟨by omega, by omega⟩))) hCut ?_
            -- `67=wN, 68=w0N, 69=WN, 71=posN, 72=tN`
            let Δs3 := cutStepBody (.var 66) (.var 64) (.var 67) (.var 68) (.var 69) (.var 71) (.var 72) :: Δs2
            have hFrS3 : ∀ u, (73 ≤ u ∧ u ≤ 78) ∨ (861 ≤ u ∧ u ≤ 863) → FreshInCtx u Δs3 := fun u hu =>
              freshInCtx_cons (cutStepBody_not_free (by omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
                (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                (hFrS2 u (by rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr (Or.inl ⟨by omega, h2⟩); exact Or.inr (Or.inr ⟨h1, h2⟩)))
            have hApp73 : Prov Δs3 (.ex 73 (.ex 74
                (.and (.bAll 75 (.succ (.succ (.var 70))) (.all 76
                        (.imp (betaAt 860 (.var 60) (.var 61) (.var 75) (.var 76))
                              (betaAt 860 (.var 73) (.var 74) (.var 75) (.var 76)))))
                      (betaAt 860 (.var 73) (.var 74) (.succ (.succ (.var 70))) (.var 69))))) :=
              beta_append_any 73 74 75 76 860 (.var 60) (.var 61) (.succ (.succ (.var 70))) (.var 69) (by decide)
                (fun u hu => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                  rcases hu with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩)
            refine exE2 73 74 (hFrS3 73 (Or.inl ⟨by omega, by omega⟩)) (hFrS3 74 (Or.inl ⟨by omega, by omega⟩))
              (hGoalNf 73 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hGoalNf 74 (Or.inr (Or.inl ⟨by omega, by omega⟩))) hApp73 ?_
            let Δs4 := Form.and (.bAll 75 (.succ (.succ (.var 70))) (.all 76
                (.imp (betaAt 860 (.var 60) (.var 61) (.var 75) (.var 76))
                      (betaAt 860 (.var 73) (.var 74) (.var 75) (.var 76)))))
              (betaAt 860 (.var 73) (.var 74) (.succ (.succ (.var 70))) (.var 69)) :: Δs3
            have hFrS4 : ∀ u, u = 77 ∨ u = 78 ∨ (861 ≤ u ∧ u ≤ 863) → FreshInCtx u Δs4 := fun u hu =>
              freshInCtx_cons (not_mem_freeVars_and
                (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega,
                  not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
                    (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                    (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))⟩))
                (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
                (hFrS3 u (by rcases hu with rfl | rfl | h; exact Or.inl ⟨by omega, by omega⟩; exact Or.inl ⟨by omega, by omega⟩; exact Or.inr h))
            have fCut4 : Prov Δs4 (cutStepBody (.var 66) (.var 64) (.var 67) (.var 68) (.var 69) (.var 71) (.var 72)) := weakHead assumeHead
            have fBody4 : Prov Δs4 (LiveCutBody (.succ (.var 70)) (.var 0) (.var 60) (.var 61) (.var 62) (.var 63) (.var 64) (.var 65) (.var 66)) := weakHead (weakHead fB2)
            have hStepsN : Prov Δs4 (BattleSteps (.var 73) (.var 74) (.succ (.succ (.var 70))) (.var 0)) :=
              battleSteps_extend (tbv 60) (tbv 61) (tbv 73) (tbv 74) (termBelow_succ (tbv 70)) (tbv 0) (tbv 64) (tbv 69)
                hFrS4
                (fun u hu => by rcases hu with rfl | rfl | rfl | rfl <;> exact ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩)
                (andEL fBody4) (andEL (andER fBody4)) (andER (andER (andER (andER (andER (andEL fCut4))))))
                (andEL assumeHead) (andER assumeHead)
            have hLeN : Prov Δs4 (.le (.succ (.succ (.var 70))) (.var 72)) :=
              leTransCtx (succLtSucc (andEL (andER (andER (andER (andER (andER (andER fBody4))))))))
                (succLeOfLt (andEL (andER fCut4)))
            exact orIR (liveCutAt_intro (cb_succ (cb_succ (cbv 70))) cb_var0 (cbv 73) (cbv 74) (cbv 67) (cbv 68) (cbv 69) (cbv 71) (cbv 72)
              (andI hStepsN (andI (andER assumeHead)
                (andI (andEL (andEL fCut4))
                (andI (andEL (andER (andER (andEL fCut4))))
                (andI (andEL (andER (andER (andER (andEL fCut4)))))
                (andI (andEL (andER (andER (andER (andER (andEL fCut4))))))
                (andI hLeN (andER (andER fCut4))))))))))
      -- Instantiate `indOn 70` at `k = .var 1` (`T`): right disjunct gives `T + 1 ≤ t ≤ T`, contradiction!
      have hAtT : Prov Δb (P (.var 1)) := by
        have h := allE 70 (.var 1) (P (.var 70))
          ⟨safe_of_not_bound (fun y hy hm => by
              simp only [Term.vars, List.mem_singleton] at hm; cases hm
              have hne : 1 ∉ boundVars (ExBattleAt (.var 0)) := by decide
              exact hne hy),
           liveCutAt_safe _ _ 70 (.var 1) (by decide) (fun u hu => Or.inl (termBelow_var (by decide) u hu))⟩ hAll70
        rwa [hPSub, show (Term.var 70).subst 70 (.var 1) = .var 1 from by simp [Term.subst]] at h
      refine orE hAtT assumeHead ?_
      refine liveCutAt_elim (cb_succ cb_var1) cb_var0
        (fun u h1 h2 => ⟨by simp [Term.vars]; omega, by simp [Term.vars]; omega⟩)
        (fun u hu => freshInCtx_cons (liveCutAt_not_free (by omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFrB u (by omega)))
        (fun u hu => hExNf u (by omega)) assumeHead ?_
      let Δend := LiveCutBody (.succ (.var 1)) (.var 0) (.var 60) (.var 61) (.var 62) (.var 63) (.var 64) (.var 65) (.var 66) :: LiveCutAt (.succ (.var 1)) (.var 0) :: Δb
      have hT1LeT : Prov Δend (.le (.succ (.var 1)) (.var 1)) :=
        leTransCtx (andEL (andER (andER (andER (andER (andER (andER assumeHead)))))))
          (andEL (andER (andER (andER (andER (andER (andER (andER assumeHead))))))))
      exact botE (negE (ltIrrefl (.var 1)) (ltOfSuccLe hT1LeT))
    exact impE (impE (ofDerives (impI (impI hIndMain))) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) hLive1
  exact impE (impE (impE (ofDerives (impI (impI (impI hMain))))
    (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
    (impE (ofDerives initAtZero_extract) (andEL assumeHead))) (andER assumeHead)

/-- Main simulation bridge: inside `BeeperPA.Spec.PA`, totality of the original 6-state, 6-symbol,
    30-arm guarded unary machine `Stair28.SeededUnaryEntry.guard` implies that every seeded input
    `[seedTerm n]` terminates in a β-coded `CandStepWorm` battle. -/
theorem total_implies_seeded_battle :
    Derives (.imp Stair28.SeededUnaryPA.total (.all 0 (ExBattleAt (seedTerm (.var 0))))) := by
  change Prov [] _
  refine impI (allI 0 (freshInCtx_cons (by simp [Stair28.SeededUnaryPA.total, TMLibPA.UnaryTrace.total_closed]) (freshInCtx_nil _)) ?_)
  let H := Form.ex 1 Stair28.SeededUnaryPA.haltFormula
  let s := seedTerm (.var 0)
  have hsVars : ∀ v ∈ s.vars, v = 0 := fun v hv => by
    simp only [s, seedTerm, Term.vars, term_vars_num, List.mem_append, List.not_mem_nil, List.mem_singleton, false_or, or_false] at hv
    exact hv
  have hHaltS : Prov [Stair28.SeededUnaryPA.total] (H.subst 0 s) :=
    allE 0 s H (safeSubst_of_vars_subset_self hsVars H) assumeHead
  have hBridgeS := allE 0 s (.imp (.lt .zero (.var 0)) (.imp H (ExBattleAt (.var 0))))
    (safeSubst_of_vars_subset_self hsVars _) (ofDerives (Γ := [Stair28.SeededUnaryPA.total]) halt_to_battle_pos)
  simp only [Form.subst, Term.subst, ↓reduceIte, exBattleAt_subst (.var 0) 0 (Or.inl (by decide))] at hBridgeS
  exact impE (impE hBridgeS (seedTerm_pos (.var 0))) hHaltS

#print axioms halt_to_battle_pos
#print axioms total_implies_seeded_battle

end Stair28ToHardy.GuardToBattlePA

