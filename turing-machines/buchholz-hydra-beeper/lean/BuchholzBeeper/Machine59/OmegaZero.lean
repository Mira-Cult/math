import BuchholzBeeper.Machine59.Tape

/-!
# Machine59 Phases: `Omega` (`omega_phase`) and `Zero` (`zero_from_fused_phase`, `zero_from_normal_phase`)

Proves the role-level phase contracts for:
1. `omega_phase`: from `NormalCheckpoint rc a p o` with `p % 2 = 0`, `InT0 a`, and
   `rightmostLeafOT a = some .omega`, runs `> 0` mark-free custody-safe steps to
   `AtCheckpoint rc' (stepOmegaOT (p / 2) a) (p + 2)`.
2. `zero_from_fused_phase`: from `FusedZeroCheckpoint rc a p o` with `p % 2 = 0`,
   runs `> 0` mark-free custody-safe steps to `AtCheckpoint rc' (stepConstOT a) p`.
3. `zero_from_normal_phase`: from `NormalCheckpoint rc a p o` with `p % 2 = 0` and
   `rightmostLeafOT a = some (.fin 0)`, runs `> 0` mark-free custody-safe steps to
   `AtCheckpoint rc' (stepConstOT a) p`.
-/

set_option autoImplicit false

namespace BuchholzBeeper.Machine59

open PALogic.Spec
open BuchholzOrdinals
open scoped BuchholzOrdinals.StrictCondBare

/-! ## 1. Helper Lemmas -/

private theorem RKL_padL_rep (role : Role) (b : Int) (lr r : List Bool) (n : Nat) :
    RKL role b (lr ++ List.replicate n false) r = RKL role b lr r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [replicate_snoc, ← List.append_assoc, RKL_padL, ih]

/-- `BankWestV` walks left across `k` stocked `.pN` pairs (`false :: true :: ...`). -/
private theorem bankWestWalk {P : RConfig → Prop} :
    (k : Nat) → (b : Int) → (lr r : List Bool) →
    REv (RKL .BankWestV (b - 2 * ↑k) lr (cells (List.replicate k .pN) ++ r)) P →
    REv (RKL .BankWestV b (rc (List.replicate k .pN) ++ lr) r) P
  | 0, b, lr, r, hk => by simpa using hk
  | k + 1, b, lr, r, hk => by
    rw [rc_replicate_snoc, List.cons_append, List.cons_append]
    change REv (RKL .BankWestV b (false :: true :: (rc (List.replicate k .pN) ++ lr)) r) P
    refine evLL rfl <| evLL rfl ?_
    have hb : b - 1 - 1 = b - 2 := by omega
    rw [hb]
    refine bankWestWalk k (b - 2) lr (true :: false :: r) ?_
    have hb2 : b - 2 - 2 * ↑k = b - 2 * ↑(k + 1) := by omega
    have hcells : cells (List.replicate k .pN) ++ (true :: false :: r) =
        cells (List.replicate (k + 1) .pN) ++ r := by
      rw [replicate_snoc, cells_append, List.append_assoc]; rfl
    rwa [hb2, hcells]

private theorem revPos_normal_to_atCheckpoint {cfg : RConfig} {a' : OT} {p : Nat} (o : Int)
    (hp : p % 2 = 0)
    (h : REvPos cfg (fun rc' => NormalCheckpoint rc' a' p o)) :
    ∃ (n : Nat) (rc' : RConfig),
      0 < n ∧ RStepsNoMark n cfg rc' ∧ AtCheckpoint rc' a' p := by
  rcases h with ⟨n, rc', hn, hsteps, hnorm⟩
  exact ⟨n, rc', hn, hsteps, hp, o, .inl hnorm⟩

private theorem normal_fin0_to_scopeV {cfg : RConfig} {a : OT} {pref : List Pr} {p : Nat} {o : Int}
    (hnorm : NormalCheckpoint cfg a p o)
    (h0 : rightmostLeafOT a = some (.fin 0))
    (hcp : contourPairs a = pref ++ [.pU, .pN, .pN]) :
    REvPos cfg (fun rcMid =>
      rcMid = RKL .ScopeV (o + 2 * ↑pref.length)
        (rc pref ++ ([false, false] ++ rc (List.replicate p .pN))) []) := by
  have hrcEq : cfg = RKL .TailFirstTag (o + 2 * ↑pref.length + 5)
      (true :: false :: true :: true :: true :: (rc pref ++ ([false, false] ++ rc (List.replicate p .pN)))) [false] := by
    rcases cfg with ⟨role, head, tape⟩
    rcases hnorm with ⟨hrole, hhead, htape⟩
    dsimp only at hrole hhead htape
    have hcr : role = .TailFirstTag := by
      rw [hrole]
      unfold checkpointRole
      rw [h0]
    have hlen : (contour a).length = 2 * pref.length + 6 := by
      rw [contour_eq_cells, cells_length, hcp, List.length_append]
      rfl
    have hhd : head = (o + 2 * ↑pref.length + 5) - 1 := by
      rw [hhead, hlen]
      omega
    have htp : tape = zipperTape (o + 2 * ↑pref.length + 5)
        (true :: false :: true :: true :: true :: (rc pref ++ ([false, false] ++ rc (List.replicate p .pN)))) [false] := by
      rw [htape, tapeOf_eq_zipperTape, contour_eq_cells]
      have hsh := zipperTape_shift_cells (contourPairs a) o
        ([false, false] ++ rc (List.replicate p .pN)) []
      rw [List.append_nil] at hsh
      rw [← hsh, hcp, rc_append]
      have hlen2 : o + 2 * ↑(pref ++ ([.pU, .pN, .pN] : List Pr)).length = (o + 2 * ↑pref.length + 5) + 1 := by
        simp [List.length_append]; omega
      have hrcTail : rc [.pU, .pN, .pN] = [false, true, false, true, true, true] := rfl
      rw [hlen2, hrcTail]
      exact zipperTape_shift (o + 2 * ↑pref.length + 5) false _ []
    subst hcr hhd htp
    rfl
  rw [hrcEq]
  refine posLL rfl <| evLL rfl <| evLL rfl <| evLL rfl <| evLL rfl ?_
  have hb : o + 2 * ↑pref.length + 5 - 1 - 1 - 1 - 1 - 1 = o + 2 * ↑pref.length := by omega
  rw [hb]
  have hpad : RKL .ScopeV (o + 2 * ↑pref.length)
      (rc pref ++ ([false, false] ++ rc (List.replicate p .pN)))
      [false, false, false, false, false, false] =
    RKL .ScopeV (o + 2 * ↑pref.length)
      (rc pref ++ ([false, false] ++ rc (List.replicate p .pN))) [] :=
    RKL_padR_rep _ _ _ [] 6
  rw [hpad]
  exact rev_done rfl

/-! ## 2. `omega_phase` -/

theorem omega_phase {cfg : RConfig} {a : OT} {p : Nat} {o : Int}
    (hp : p % 2 = 0)
    (hnorm : NormalCheckpoint cfg a p o)
    (hin : InT0 a)
    (hom : rightmostLeafOT a = some .omega) :
    ∃ (n : Nat) (rc' : RConfig),
      0 < n ∧ RStepsNoMark n cfg rc' ∧ AtCheckpoint rc' (stepOmegaOT (p / 2) a) (p + 2) := by
  obtain ⟨_, mid, hmid, hcp, hstep⟩ := hydra_omega_decomp hin hom
  obtain ⟨hne', hcp'⟩ := hstep (p / 2)
  have hnumEq : numPairs (.fin (p / 2)) = List.replicate (p + 2) .pN := by
    have h2 : 2 * (p / 2 + 1) = p + 2 := by omega
    rw [numPairs, h2]
  have hp2 : (p + 2) % 2 = 0 := by omega
  refine revPos_normal_to_atCheckpoint o hp2 ?_
  have hrcEq : cfg = RKL .Omega0 (o + 2 * ↑(contourPairs a).length - 1)
      (true :: (rc (.pU :: mid) ++ ([false, false] ++ rc (List.replicate p .pN)))) [true] := by
    rcases cfg with ⟨role, head, tape⟩
    rcases hnorm with ⟨hrole, hhead, htape⟩
    dsimp only at hrole hhead htape
    have hcr : role = .Omega0 := by
      rw [hrole]
      unfold checkpointRole
      rw [hom]
    have hhd : head = (o + 2 * ↑(contourPairs a).length - 1) - 1 := by
      rw [hhead, contour_eq_cells, cells_length]
      omega
    have htp : tape = zipperTape (o + 2 * ↑(contourPairs a).length - 1)
        (true :: (rc (.pU :: mid) ++ ([false, false] ++ rc (List.replicate p .pN)))) [true] := by
      rw [htape, tapeOf_eq_zipperTape, contour_eq_cells]
      have hsh := zipperTape_shift_cells (contourPairs a) o
        ([false, false] ++ rc (List.replicate p .pN)) []
      rw [List.append_nil] at hsh
      rw [← hsh, hcp, rc_append]
      have hrcU : rc ([Pr.pU] : List Pr) = [true, true] := rfl
      rw [hrcU]
      simp only [List.cons_append, List.nil_append]
      have hlen_cp : (contourPairs a).length = (Pr.pU :: (mid ++ [Pr.pU])).length := by
        rw [hcp]; simp
      rw [← hlen_cp]
      have hb : o + 2 * ↑(contourPairs a).length = (o + 2 * ↑(contourPairs a).length - 1) + 1 := by omega
      conv => lhs; rw [hb]
      exact zipperTape_shift (o + 2 * ↑(contourPairs a).length - 1) true _ []
    subst hcr hhd htp
    rfl
  rw [hrcEq]
  -- Step 1: Omega0(1) -> LeaseLeftstep0
  refine posLL rfl ?_
  have hb1 : o + 2 * ↑(contourPairs a).length - 1 - 1 = o + 2 * ↑(.pU :: mid).length := by
    rw [hcp, List.length_append, List.length_singleton]
    omega
  rw [hb1]
  have hUmid : AllNU (.pU :: mid) := ⟨.inr rfl, hmid⟩
  -- Step 2: scan left over `.pU :: mid`
  refine scanPairsL .LeaseLeftstep0 .LeaseLeft hUmid (o + 2 * ↑(.pU :: mid).length)
    ([false, false] ++ rc (List.replicate p .pN)) [true, true] ?_
  have hb2 : o + 2 * ↑(.pU :: mid).length - 2 * ↑(.pU :: mid).length = o := by omega
  rw [hb2]
  dsimp only [List.cons_append, List.nil_append]
  -- Step 3: LeaseLeftstep0(0) -> LeaseLeft(0) -> OmegaWallV(0) -> OmegaWallT(1) -> BankWestV
  refine evLL rfl <| evLR rfl <| evRL rfl <| evLL rfl ?_
  have hb3 : o - 1 - 1 = o - 2 := by omega
  rw [hb3]
  -- Step 4: walk west across `p` stock `.pN` tags
  have hbw := bankWestWalk p (o - 2) []
    (false :: true :: (cells (.pU :: mid) ++ [true, true]))
    (P := fun rc' => NormalCheckpoint rc' (stepOmegaOT (p / 2) a) (p + 2) o)
  rw [List.append_nil] at hbw
  apply hbw
  -- Pad left with 6 `false`s
  rw [← RKL_padL_rep .BankWestV (o - 2 - 2 * ↑p) [] _ 6]
  change REv (RKL .BankWestV (o - 2 - 2 * ↑p) [false, false, false, false, false, false]
      (cells (List.replicate p .pN) ++ (false :: true :: (cells (.pU :: mid) ++ [true, true])))) _
  -- Step 5: BankWestV(0) -> BankWestT(0) -> SrcV(0) -> Out0
  refine evLL rfl <| evLL rfl <| evLR rfl ?_
  have hb5 : o - 2 - 2 * ↑p - 1 - 1 = o - 4 - 2 * ↑p := by omega
  rw [hb5]
  -- First Out0 trip manually over `(p + 1)` `.pN`s and `(.pU :: mid) ++ [.pU]`
  rw [← RKR_padR_rep _ _ _ _ 3]
  have hp1_cells : true :: false :: (cells (List.replicate p .pN) ++ (false :: true :: (cells (.pU :: mid) ++ [true, true]))) ++
      List.replicate 3 false =
      cells (List.replicate (p + 1) .pN) ++ ([false, true] ++ true :: (true :: (cells (mid ++ [.pU]) ++ [false, false, false]))) := by
    rw [List.replicate_succ, cells_cons, fb, sb, cells_append]
    simp [cells_cons, fb, sb, List.replicate, List.append_assoc]
  rw [hp1_cells]
  have hp1NU : AllNU (List.replicate (p + 1) .pN) := AllNU_replicate_pN (p + 1)
  refine scanPairsR .Out0 .Out0step0 hp1NU (o - 4 - 2 * ↑p) [false, false, false, false]
    ([false, true] ++ true :: (true :: (cells (mid ++ [.pU]) ++ [false, false, false]))) ?_
  have hbE : o - 4 - 2 * ↑p + 2 * ↑(List.replicate (p + 1) Pr.pN).length = o - 2 := by
    simp; omega
  rw [hbE]
  -- Cross `[false, true]` and opening `.pU` = `[true, true]`
  refine evRR rfl <| evRR rfl <| evRR rfl <| evRR rfl ?_
  have hbAfterU : o - 2 + 1 + 1 + 1 + 1 = o + 2 := by omega
  rw [hbAfterU]
  have hmidUNU : AllNU (mid ++ [.pU]) := AllNU_append hmid AllNU_singleton_pU
  refine scanPairsR .Out0 .Out0step0 hmidUNU (o + 2)
    (true :: true :: true :: false :: (rc (List.replicate (p + 1) .pN) ++ [false, false, false, false]))
    [false, false, false] ?_
  -- At blank exterior: Out0(0) -> OutGate0(0) -> ProbeH0(0) -> CommitZeroV(0) -> FillOutputT(0) -> ReturnFromNewTile0
  refine evRR rfl <| evRR rfl <| evRL rfl <| evLL rfl <| evLL rfl ?_
  have hbRet : o + 2 + 2 * ↑(mid ++ [Pr.pU]).length + 1 + 1 - 1 - 1 =
      o + 2 * ↑((Pr.pU :: mid) ++ [Pr.pU]).length := by
    simp; omega
  have hrcRet : rc (mid ++ [.pU]) ++ (true :: true :: true :: false :: (rc (List.replicate (p + 1) .pN) ++ [false, false, false, false])) =
      rc ((.pU :: mid) ++ [.pU]) ++ (true :: false :: (rc (List.replicate (p + 1) .pN) ++ [false, false, false, false])) := by
    rw [List.cons_append, rc_cons, List.append_assoc]; rfl
  rw [hbRet, hrcRet]
  have hUmUNU : AllNU ((.pU :: mid) ++ [.pU]) := AllNU_append hUmid AllNU_singleton_pU
  refine scanPairsL .ReturnFromNewTile0 .BackToEnd hUmUNU (o + 2 * ↑((Pr.pU :: mid) ++ [Pr.pU]).length)
    (true :: false :: (rc (List.replicate (p + 1) .pN) ++ [false, false, false, false]))
    [true, false, false] ?_
  have hbBackE : o + 2 * ↑((Pr.pU :: mid) ++ [Pr.pU]).length - 2 * ↑((Pr.pU :: mid) ++ [Pr.pU]).length = o := by omega
  rw [hbBackE]
  -- ReturnFromNewTile0(1) -> BackToEnd(0) -> BackModeV(1) -> WalkPastFixedE(1) -> BeforeEOwner0
  refine evLL rfl <| evLR rfl <| evRL rfl <| evLL rfl ?_
  have hbBef : o - 1 - 1 = o - 2 := by omega
  rw [hbBef]
  refine scanPairsL .BeforeEOwner0 .BackToLoan hp1NU (o - 2) [false, false, false, false]
    (false :: true :: (cells ((.pU :: mid) ++ [.pU]) ++ [true, false, false])) ?_
  have hbBef2 : o - 2 - 2 * ↑(List.replicate (p + 1) Pr.pN).length = o - 4 - 2 * ↑p := by
    simp; omega
  rw [hbBef2]
  -- BeforeEOwner0(0) -> BackToLoan(0) -> FollowingRepaid0(0) -> Src
  refine evLL rfl <| evLR rfl <| evRR rfl ?_
  have hbSrc : o - 4 - 2 * ↑p - 1 + 1 = (o - 2) - 2 * ↑(List.replicate (p + 1) Pr.pN).length := by
    simp; omega
  rw [hbSrc]
  have hrcDone1 : false :: true :: [false, false] = rc [.pN] ++ [false, false] := rfl
  have hcellsOut1 : cells (List.replicate (p + 1) .pN) ++
      (false :: true :: (cells ((.pU :: mid) ++ [.pU]) ++ [true, false, false])) =
      (cells (List.replicate (p + 1) .pN) ++ [false, true] ++ cells (.pU :: (mid ++ [.pU])) ++ cells [.pN]) ++ [false] := by
    simp [cells_append, cells_cons, fb, sb, List.append_assoc]
  rw [hrcDone1, hcellsOut1, RKR_padR]
  -- Step 6: `srcCopyLoop` over `List.replicate (p + 1) .pN`
  refine srcCopyLoop hp1NU AllNU_singleton_pN (.inr rfl) hmidUNU AllNU_singleton_pN ?_
  have hdoneTot : [Pr.pN] ++ List.replicate (p + 1) Pr.pN = List.replicate (p + 2) Pr.pN := by
    rw [List.replicate_succ]; rfl
  rw [hdoneTot]
  -- Step 7: Src(0) -> SrcEndV(1) -> EndCaseT(1) -> EndCaseV(1) -> FindDone
  simp only [cells_cons, fb, sb, List.cons_append, List.append_assoc]
  refine evRR rfl <| evRR rfl <| evRR rfl ?_
  refine rev_of_pos (posRR_EndCaseV_1 ?_)
  have hbFD : o - 2 + 1 + 1 + 1 + 1 = o + 2 * ↑([.pU] : List Pr).length := by simp; omega
  rw [hbFD]
  have hrcFD : true :: true :: (false :: false :: (rc (List.replicate (p + 2) .pN) ++ [false, false])) =
      ((rc [.pU] ++ ([false, false] ++ rc (List.replicate (p + 2) .pN))) ++ [false]) ++ [false] := by
    have hrcU : rc [.pU] = [true, true] := rfl
    rw [hrcU]
    simp [List.append_assoc]
  rw [hrcFD, ← cells_append, List.append_assoc, ← List.append_assoc _ [false] [false], RKR_padL, RKR_padL]
  have hsplit : [.pU] ++ (mid ++ [.pU] ++ List.replicate (p + 2) .pN) =
      contourPairs (stepOmegaOT (p / 2) a) ++ jTags 0 := by
    rw [hcp', hnumEq]
    simp [jTags, List.append_assoc]
  exact rev_of_pos (tailNormalize hne' 0 (p + 2) o [.pU] (mid ++ [.pU] ++ List.replicate (p + 2) .pN) hsplit)

/-! ## 3. `zero_from_fused_phase` -/

theorem zero_from_fused_phase {cfg : RConfig} {a : OT} {p : Nat} {o : Int}
    (hp : p % 2 = 0)
    (hfused : FusedZeroCheckpoint cfg a p o) :
    ∃ (n : Nat) (rc' : RConfig),
      0 < n ∧ RStepsNoMark n cfg rc' ∧ AtCheckpoint rc' (stepConstOT a) p := by
  rcases hfused with ⟨outerPref, v, b0, ⟨_, _, hscNe, houterNU, _, hstep⟩, hrole, hhead, htape⟩
  refine revPos_normal_to_atCheckpoint o hp ?_
  let mid : List Pr := numPairs v ++ fullPairsOT b0
  have hmidNU : AllNU mid := AllNU_append (AllNU_numPairs v) (AllNU_fullPairsOT b0)
  let bankLR : List Bool := [false, false] ++ rc (List.replicate p .pN)
  have hrcEq : cfg = RKL .ScopeV (o + 2 * ↑(outerPref ++ [Pr.pU] ++ numPairs v ++ fullPairsOT b0).length)
      (rc (fullPairsOT b0) ++ (rc (numPairs v) ++ ([true, true] ++ (rc outerPref ++ bankLR)))) [] := by
    rcases cfg with ⟨role, head, tape⟩
    dsimp only at hrole hhead htape
    have hhd : head = o + 2 * ↑(outerPref ++ [Pr.pU] ++ numPairs v ++ fullPairsOT b0).length - 1 := by
      rw [hhead, cells_length]
      simp [List.length_append]
    have htp : tape = zipperTape (o + 2 * ↑(outerPref ++ [Pr.pU] ++ numPairs v ++ fullPairsOT b0).length)
        (rc (fullPairsOT b0) ++ (rc (numPairs v) ++ ([true, true] ++ (rc outerPref ++ bankLR)))) [] := by
      rw [htape, tapeOf_eq_zipperTape]
      have hsh := zipperTape_shift_cells (outerPref ++ [Pr.pU] ++ numPairs v ++ fullPairsOT b0) o bankLR []
      rw [List.append_nil] at hsh
      have hcellsEq : cells (outerPref ++ ([.pU] ++ numPairs v ++ fullPairsOT b0)) =
          cells (outerPref ++ [Pr.pU] ++ numPairs v ++ fullPairsOT b0) := by
        simp [List.append_assoc]
      rw [hcellsEq, ← hsh]
      have hrcU : rc ([Pr.pU] : List Pr) = [true, true] := rfl
      have hrcSplit : rc (outerPref ++ [Pr.pU] ++ numPairs v ++ fullPairsOT b0) ++ bankLR =
          rc (fullPairsOT b0) ++ (rc (numPairs v) ++ ([true, true] ++ (rc outerPref ++ bankLR))) := by
        rw [rc_append, rc_append, rc_append, hrcU]
        simp [List.append_assoc]
      rw [hrcSplit]
    subst hrole hhd htp
    rfl
  rw [hrcEq]
  -- Step 1: skip `fullPairsOT b0`
  have hb1 : o + 2 * ↑(outerPref ++ [Pr.pU] ++ numPairs v ++ fullPairsOT b0).length =
      (o + 2 * ↑outerPref.length + 2 + 2 * ↑(numPairs v).length) + 2 * ↑(fullPairsOT b0).length := by
    simp [List.length_append]; omega
  rw [hb1]
  refine revPos_bind_right
    (scopeSkipFullOT b0 (o + 2 * ↑outerPref.length + 2 + 2 * ↑(numPairs v).length)
      (rc (numPairs v) ++ ([true, true] ++ (rc outerPref ++ bankLR))) [] (rev_done rfl)) ?_
  intro _ rfl
  rw [List.append_nil]
  -- Step 2: skip `numPairs v`
  have hb2 : o + 2 * ↑outerPref.length + 2 + 2 * ↑(numPairs v).length =
      (o + 2 * ↑outerPref.length + 2) + 2 * ↑(numPairs v).length := by omega
  rw [hb2]
  refine revPos_bind_right
    (scopeSkipNum v (o + 2 * ↑outerPref.length + 2) ([true, true] ++ (rc outerPref ++ bankLR))
      (cells (fullPairsOT b0)) (rev_done rfl)) ?_
  intro _ rfl
  -- Step 3: lease opening `.pU` of `D v` (`ScopeV(1) -> ScopeHoldU(1) -> EastFromRealOpen0(1) -> SeekScopeDebt`)
  dsimp only [List.cons_append, List.nil_append]
  refine posLL rfl <| evLR rfl ?_
  have hb3 : o + 2 * ↑outerPref.length + 2 - 1 = o + 2 * ↑outerPref.length + 1 := by omega
  rw [hb3]
  refine evRR rfl ?_
  have hb4 : o + 2 * ↑outerPref.length + 1 + 1 = o + 2 * ↑outerPref.length + 2 := by omega
  have hmidCells : cells (numPairs v) ++ cells (fullPairsOT b0) = cells mid := by
    simp [mid, cells_append]
  rw [hb4, hmidCells]
  -- Step 4: pad 7 `false`s and scan right with `SeekScopeDebt` over `mid`
  rw [← RKR_padR_rep _ _ _ _ 7]
  refine scanPairsR .SeekScopeDebt .SeekScopeDebtstep0 hmidNU (o + 2 * ↑outerPref.length + 2)
    (true :: false :: (rc outerPref ++ bankLR)) [false, false, false, false, false, false, false] ?_
  -- Step 5: author `E` + `[.pN, .pU]` and return to `Src`
  refine evRR rfl <| evRR rfl <| evRR rfl <| evRR rfl ?_
  refine rev_of_pos (posRR_ZeroTail2_0 ?_)
  refine evRL rfl <| evLL rfl ?_
  let e : Int := o + 2 * ↑outerPref.length + 2 + 2 * ↑mid.length
  have hbRet : o + 2 * ↑outerPref.length + 2 + 2 * ↑mid.length + 1 + 1 + 1 + 1 + 1 - 1 =
      (e + 2) + 2 * ↑([.pN] : List Pr).length := by
    simp [e]; omega
  rw [hbRet]
  have hrcRet : false :: true :: true :: false :: (rc mid ++ (true :: false :: (rc outerPref ++ bankLR))) =
      rc [.pN] ++ (true :: false :: (rc mid ++ (true :: false :: (rc outerPref ++ bankLR)))) := by
    rfl
  rw [hrcRet]
  refine scanPairsL .ReturnFromNewTile0 .BackToEnd AllNU_singleton_pN (e + 2 + 2 * ↑([.pN] : List Pr).length)
    (true :: false :: (rc mid ++ (true :: false :: (rc outerPref ++ bankLR))))
    [true, true, false] ?_
  have hbBackE : (e + 2 + 2 * ↑([.pN] : List Pr).length) - 2 * ↑([.pN] : List Pr).length = e + 2 := by
    omega
  rw [hbBackE]
  refine evLL rfl <| evLR rfl <| evRL rfl <| evLL rfl ?_
  have hbBef : e + 2 - 1 - 1 = e := by omega
  rw [hbBef]
  refine scanPairsL .BeforeEOwner0 .BackToLoan hmidNU e (true :: false :: (rc outerPref ++ bankLR))
    (false :: true :: (cells [.pN] ++ [true, true, false])) ?_
  have hbBef2 : e - 2 * ↑mid.length = o + 2 * ↑outerPref.length + 2 := by
    simp [e]
  rw [hbBef2]
  refine evLL rfl <| evLR rfl <| evRR rfl ?_
  have hbSrc : o + 2 * ↑outerPref.length + 2 - 1 + 1 = e - 2 * ↑mid.length := by
    simp [e]
  rw [hbSrc]
  have hrcDone0 : true :: true :: (rc outerPref ++ bankLR) = rc (outerPref ++ [.pU]) ++ bankLR := by
    rw [rc_snoc]; rfl
  rw [hrcDone0]
  have hcellsFix : cells mid ++ (false :: true :: (cells [.pN] ++ [true, true, false])) =
      (cells mid ++ [false, true] ++ cells (.pN :: [.pU]) ++ cells ([] : List Pr)) ++ [false] := by
    simp [cells_cons, fb, sb, List.append_assoc]
  rw [hcellsFix, RKR_padR]
  -- Step 6: `srcCopyLoop` over `mid`
  refine srcCopyLoop hmidNU (AllNU_append houterNU AllNU_singleton_pU) (.inl rfl) AllNU_singleton_pU trivial ?_
  -- Step 7: Src(0) -> SrcEndV(1) -> EndCaseT(1) -> EndCaseV(0) -> EndPos0(1) -> Root4(0) -> Root5(0) -> FindDonestep0(1) -> FindDone
  simp only [cells_cons, fb, sb, List.cons_append]
  refine evRR rfl <| evRR rfl <| evRR rfl ?_
  have hrcMid : rc ((outerPref ++ [.pU]) ++ mid) ++ bankLR =
      rc (outerPref ++ [.pU] ++ mid) ++ bankLR := by
    rw [List.append_assoc]
  rw [hrcMid]
  refine rev_of_pos (posRL_EndCaseV_0 ?_)
  refine evLL rfl <| evLL rfl <| evLR rfl <| evRR rfl ?_
  have hbFD : e + 1 + 1 + 1 - 1 - 1 + 1 = o + 2 * ↑(outerPref ++ [Pr.pU] ++ mid ++ [Pr.pU]).length := by
    simp [e, List.length_append]; omega
  rw [hbFD]
  have hrcFD : true :: true :: (rc (outerPref ++ [.pU] ++ mid) ++ bankLR) =
      rc (outerPref ++ [.pU] ++ mid ++ [.pU]) ++ bankLR := by
    rw [rc_snoc]; rfl
  have hcellsFD : true :: false :: true :: true :: cells mid =
      cells ([.pN] ++ [.pU] ++ mid) := by
    simp [cells_cons, fb, sb]
  change REv (RKR .FindDone _ _ (true :: false :: true :: true :: cells mid)) _
  rw [hrcFD, hcellsFD]
  have hsplit : (outerPref ++ [.pU] ++ mid ++ [.pU]) ++ ([.pN] ++ [.pU] ++ mid) =
      contourPairs (stepConstOT a) ++ jTags (rightSpineDepthOT b0) := by
    have heq : (outerPref ++ [.pU] ++ mid ++ [.pU]) ++ ([.pN] ++ [.pU] ++ mid) =
        outerPref ++ fullPairsP (.D v b0) ++ ([.pU] ++ numPairs v ++ fullPairsOT b0) := by
      simp [mid, fullPairsP, List.append_assoc]
    rw [heq]
    exact hstep
  exact rev_of_pos (tailNormalize hscNe (rightSpineDepthOT b0) p o
    (outerPref ++ [.pU] ++ mid ++ [.pU]) ([.pN] ++ [.pU] ++ mid) hsplit)

/-! ## 4. `zero_from_normal_phase` -/

theorem zero_from_normal_phase {cfg : RConfig} {a : OT} {p : Nat} {o : Int}
    (hp : p % 2 = 0)
    (hnorm : NormalCheckpoint cfg a p o)
    (h0 : rightmostLeafOT a = some (.fin 0)) :
    ∃ (n : Nat) (rc' : RConfig),
      0 < n ∧ RStepsNoMark n cfg rc' ∧ AtCheckpoint rc' (stepConstOT a) p := by
  rcases hydra_zero_decomp h0 with ⟨xs, _, hsc, hcp, hfull⟩ | ⟨outerPref, v, b0, hspec⟩
  · -- Left branch: `a = xs ++ [.D (.fin 0) []]`, `stepConstOT a = xs`
    rw [hsc]
    refine revPos_normal_to_atCheckpoint o hp ?_
    refine revPos_bind_left (normal_fin0_to_scopeV hnorm h0 hcp) ?_
    intro rcMid hrcMid
    rw [hrcMid]
    cases xs with
    | nil =>
      have hnil : RKL .ScopeV (o + 2 * ↑(fullPairsOT []).length)
          (rc (fullPairsOT []) ++ ([false, false] ++ rc (List.replicate p .pN))) [] =
          RKL .ScopeV o (false :: false :: rc (List.replicate p .pN)) [] := by
        simp [fullPairsOT]
      rw [hnil]
      refine evLL rfl <| evLR rfl <| evRR rfl ?_
      rw [← RKR_padR_rep _ _ _ [] 2]
      refine evRR rfl <| evRL rfl <| evLL rfl <| evLL rfl ?_
      refine rev_done ?_
      dsimp only [NormalCheckpoint, checkpointRole, rightmostLeafOT, contour, RKL]
      refine ⟨rfl, by simp; omega, ?_⟩
      rw [tapeOf_eq_zipperTape]
      have hb : o - 1 + 1 + 1 - 1 - 1 = o - 1 := by omega
      rw [hb]
      have hpad : zipperTape (o - 1) (false :: rc (List.replicate p .pN)) (false :: false :: false :: List.replicate 0 false) =
          zipperTape (o - 1) (false :: rc (List.replicate p .pN)) [false] := by
        simpa using zipperTape_padR_rep (o - 1) (false :: rc (List.replicate p .pN)) [false] 2
      rw [hpad]
      have ho : o = (o - 1) + 1 := by omega
      conv => rhs; rw [ho]
      exact (zipperTape_shift (o - 1) false (false :: rc (List.replicate p .pN)) []).symm
    | cons x xs' =>
      have hneXs : x :: xs' ≠ [] := List.cons_ne_nil _ _
      have hskip := scopeSkipFullOT (x :: xs') o ([false, false] ++ rc (List.replicate p .pN)) []
        (P := fun rc' => NormalCheckpoint rc' (x :: xs') p o)
      refine rev_bind (hskip ?_) ?_
      · rw [List.append_nil]
        refine evLL rfl <| evLR rfl <| evRR rfl ?_
        have hb : o - 1 + 1 = o + 2 * ↑([] : List Pr).length := by simp
        rw [hb]
        have hrc0 : RKR .FindDone (o + 2 * ↑([] : List Pr).length)
            (false :: false :: rc (List.replicate p .pN)) (cells (fullPairsOT (x :: xs'))) =
            RKR .FindDone (o + 2 * ↑([] : List Pr).length)
              (rc ([] : List Pr) ++ ([false, false] ++ rc (List.replicate p .pN)))
              (cells (fullPairsOT (x :: xs'))) := by
          simp
        change REv (RKR .FindDone (o + 2 * ↑([] : List Pr).length)
            (false :: false :: rc (List.replicate p .pN)) (cells (fullPairsOT (x :: xs')))) _
        rw [hrc0]
        have hsplit : [] ++ fullPairsOT (x :: xs') =
            contourPairs (x :: xs') ++ jTags (rightSpineDepthOT (x :: xs')) :=
          hfull hneXs
        exact rev_of_pos (tailNormalize hneXs (rightSpineDepthOT (x :: xs')) p o [] (fullPairsOT (x :: xs')) hsplit)
      · exact fun _ h => rev_done h
  · -- Right branch: `InternalZeroSpec a outerPref v b0` -> `FusedZeroCheckpoint`
    have hcp := hspec.2.2.2.2.1
    have hstep1 : REvPos cfg (fun rcMid => FusedZeroCheckpoint rcMid a p o) := by
      refine revPos_bind_left (normal_fin0_to_scopeV hnorm h0 hcp) ?_
      intro rcMid hrcMid
      refine rev_done ⟨outerPref, v, b0, hspec, ?_⟩
      rw [hrcMid]
      dsimp only [RKL]
      refine ⟨rfl, ?_, ?_⟩
      · rw [cells_length, List.length_append]; omega
      · rw [tapeOf_eq_zipperTape]
        have hsh := zipperTape_shift_cells (outerPref ++ ([.pU] ++ numPairs v ++ fullPairsOT b0))
          o ([false, false] ++ rc (List.replicate p .pN)) []
        rw [List.append_nil] at hsh
        rw [← hsh]
    rcases hstep1 with ⟨n1, rcMid, hn1, hs1, hfused⟩
    obtain ⟨n2, rc', hn2, hs2, hat⟩ := zero_from_fused_phase hp hfused
    exact ⟨n1 + n2, rc', by omega, hs1.trans hs2, hat⟩

end BuchholzBeeper.Machine59