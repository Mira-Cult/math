import BuchholzBeeper.Machine59.Tape

/-!
# Positive Copy Phase (`PositiveCopy.lean`)

Completes the positive-leaf (`rightmostLeafOT a = some (.fin (u + 1))`) Hydra step
from `PosCompareHandoff` (at `RKL .RecoverHFinalV`) to `AtCheckpoint`:

1. `positive_copy_bare_phase`: `dp = []` (no rejected scope items between the accepted
   donor `.D (.fin v)` and `.D (.fin (u + 1)) []`). Recovers the open `H` pair, scans
   right across `numPairs (.fin u)` to the parked `O = [false, true]`, erases it, and
   settles at `FusedZeroCheckpoint` (`RKL .ScopeV`).
2. `positive_copy_nonbare_phase`: `dp = .pU :: dpRest`. Recovers `E = [false, true]`,
   copies `.pU` using the pre-issued `O` and repays its loan, runs `srcCopyLoop` over
   `dpRest`, restores `H.U` from `E`, and runs `tailNormalize` to settle at
   `NormalCheckpoint`.
-/

set_option autoImplicit false

namespace BuchholzBeeper.Machine59

open PALogic.Spec
open BuchholzOrdinals
open scoped BuchholzOrdinals.StrictCondBare

private theorem numPairs_fin_cons (u : Nat) :
    numPairs (.fin u) = .pN :: List.replicate (2 * u + 1) .pN := by
  have h : 2 * (u + 1) = (2 * u + 1) + 1 := by omega
  simp only [numPairs, h, List.replicate_succ]

/-- Bare positive copy (`dp = []`): transitions from `PosCompareHandoff` to `FusedZeroCheckpoint`. -/
theorem positive_copy_bare_phase {cfg : RConfig} {a' : OT}
    {u v p : Nat} {o : Int} {outerPref : List Pr}
    (hp : p % 2 = 0)
    (hhandoff : PosCompareHandoff u v outerPref [] p o cfg)
    (hiz : InternalZeroSpec a' (outerPref ++ ([.pU] ++ numPairs (.fin v))) (.fin u) []) :
    ∃ (n : Nat) (rc' : RConfig),
      0 < n ∧ RStepsNoMark n cfg rc' ∧ AtCheckpoint rc' a' p := by
  dsimp only [PosCompareHandoff] at hhandoff
  subst hhandoff
  let donorHdr := outerPref ++ ([.pU] ++ numPairs (.fin v))
  let bankLR := [false, false] ++ rc (List.replicate p .pN)
  let numRest := List.replicate (2 * u + 1) Pr.pN
  have hnum : numPairs (.fin u) = .pN :: numRest := numPairs_fin_cons u
  have hcells_num : cells (numPairs (.fin u)) ++ [false, true] =
      true :: false :: (cells numRest ++ [false, true]) := by
    rw [hnum]
    rfl
  change REvPos
    (RKL .RecoverHFinalV (o + 2 * ↑donorHdr.length + 2)
      (true :: false :: (rc donorHdr ++ bankLR))
      (cells (numPairs (.fin u)) ++ [false, true]))
    (fun rc' => AtCheckpoint rc' a' p)
  rw [hcells_num]
  refine posLL_RecoverHFinalV_1_bare ?_
  -- HoldOpenT(0) -> (1, R, FindDonestep0), FindDonestep0(1) -> (1, R, FindDone)
  refine evLR rfl <| evRR rfl ?_
  have hb0 : o + 2 * ↑donorHdr.length + 2 - 1 + 1 = o + 2 * ↑donorHdr.length + 2 := by omega
  have hrc0 : true :: true :: (rc donorHdr ++ bankLR) = rc (donorHdr ++ [.pU]) ++ bankLR := by
    rw [rc_snoc]; rfl
  have hr0 : true :: false :: (cells numRest ++ [false, true]) =
      cells (numPairs (.fin u)) ++ [false, true] := hcells_num.symm
  rw [hb0, hrc0, hr0, ← RKR_padR]
  have hpad : (cells (numPairs (.fin u)) ++ [false, true]) ++ [false] =
      cells (numPairs (.fin u)) ++ [false, true, false] := by
    simp [List.append_assoc]
  rw [hpad]
  refine scanPairsR .FindDone .FindDonestep0 (AllNU_numPairs (.fin u))
    (o + 2 * ↑donorHdr.length + 2) (rc (donorHdr ++ [.pU]) ++ bankLR) [false, true, false] ?_
  -- FindDone(0) -> TailBeforeV(1) -> TailEraseJFirst(0) -> ScopeV
  refine evRR rfl <| evRL rfl <| evLL rfl ?_
  let wPairs := donorHdr ++ ([.pU] ++ numPairs (.fin u) ++ fullPairsOT [])
  have hpos_w : o + 2 * ↑donorHdr.length + 2 + 2 * ↑(numPairs (.fin u)).length + 1 - 1 =
      o + 2 * ↑wPairs.length := by
    simp [wPairs, fullPairsOT, List.length_append]
    omega
  have hw : (donorHdr ++ [.pU]) ++ numPairs (.fin u) = wPairs := by
    simp [wPairs, fullPairsOT, List.append_assoc]
  have hrc_w : rc (numPairs (.fin u)) ++ (rc (donorHdr ++ [.pU]) ++ bankLR) =
      rc wPairs ++ bankLR := by
    rw [← List.append_assoc, ← rc_append, hw]
  rw [hpos_w, hrc_w]
  have hstrip : RKL .ScopeV (o + 2 * ↑wPairs.length) (rc wPairs ++ bankLR) [false, false, false] =
      RKL .ScopeV (o + 2 * ↑wPairs.length) (rc wPairs ++ bankLR) [] :=
    RKL_padR_rep .ScopeV (o + 2 * ↑wPairs.length) (rc wPairs ++ bankLR) [] 3
  rw [hstrip]
  refine rev_done ⟨hp, o, .inr ⟨donorHdr, .fin u, [], hiz, rfl, ?_, ?_⟩⟩
  · dsimp only [RKL]
    rw [cells_length]
    change o + 2 * ↑wPairs.length - 1 = o + 2 * ↑wPairs.length - 1
    rfl
  · dsimp only [RKL]
    rw [tapeOf_eq_zipperTape]
    have hsh := zipperTape_shift_cells wPairs o bankLR []
    rw [List.append_nil] at hsh
    exact hsh

/-- Non-bare positive copy (`dp = .pU :: dpRest`): transitions from `PosCompareHandoff` to
    `NormalCheckpoint`. -/
theorem positive_copy_nonbare_phase {cfg : RConfig} {a' : OT}
    {u v p k : Nat} {o : Int} {outerPref dpRest : List Pr}
    (hp : p % 2 = 0)
    (hne : a' ≠ [])
    (houter : AllNU outerPref)
    (hdp : AllNU dpRest)
    (hhandoff : PosCompareHandoff u v outerPref (.pU :: dpRest) p o cfg)
    (hout :
      outerPref ++ ([.pU] ++ numPairs (.fin v)) ++ (.pU :: dpRest) ++
        ([.pU] ++ numPairs (.fin u)) ++ (.pU :: dpRest) =
      contourPairs a' ++ jTags k) :
    ∃ (n : Nat) (rc' : RConfig),
      0 < n ∧ RStepsNoMark n cfg rc' ∧ AtCheckpoint rc' a' p := by
  dsimp only [PosCompareHandoff] at hhandoff
  subst hhandoff
  let donorHdr := outerPref ++ ([.pU] ++ numPairs (.fin v))
  let bankLR := [false, false] ++ rc (List.replicate p .pN)
  let b : Int := o + 2 * ↑(donorHdr.length + (.pU :: dpRest).length) + 2
  let ePos : Int := b - 2
  let lr0 := rc dpRest ++ (true :: false :: (rc donorHdr ++ bankLR))
  have hdonorNU : AllNU donorHdr :=
    AllNU_append houter (AllNU_append AllNU_singleton_pU (AllNU_numPairs (.fin v)))
  change REvPos
    (RKL .RecoverHFinalV b (true :: true :: lr0) (cells (numPairs (.fin u)) ++ [false, true]))
    (fun rc' => AtCheckpoint rc' a' p)
  -- Step 1-2: RecoverHFinalV(1) -> HoldOpenT(1) -> SrcV(1) -> Out1
  refine posLL_RecoverHFinalV_1_nonbare ?_
  refine evLR rfl <| evRR rfl ?_
  have hb_eq : b - 1 + 1 = b := by omega
  rw [hb_eq, ← RKR_padR]
  have hpad : (cells (numPairs (.fin u)) ++ [false, true]) ++ [false] =
      cells (numPairs (.fin u)) ++ [false, true, false] := by
    simp [List.append_assoc]
  rw [hpad]
  -- Step 3: Copy initial `.pU` using pre-issued `O` and repay its leased `.pO`
  refine scanPairsR .Out1 .Out1step0 (AllNU_numPairs (.fin u)) b
    (true :: false :: lr0) [false, true, false] ?_
  -- Out1(0) -> PeekOneV(1) -> OutOneNextT(0) -> PayPreissuedV(1) -> FillOutputT(0) -> ReturnFromNewTile0
  refine evRR rfl <| evRR rfl <| evRL rfl <| evLL rfl <| evLL rfl ?_
  have hret_pos : b + 2 * ↑(numPairs (.fin u)).length + 1 + 1 - 1 - 1 =
      b + 2 * ↑(numPairs (.fin u)).length := by omega
  rw [hret_pos]
  refine scanPairsL .ReturnFromNewTile0 .BackToEnd (AllNU_numPairs (.fin u))
    (b + 2 * ↑(numPairs (.fin u)).length) (true :: false :: lr0) [true, true, false] ?_
  have hback_pos : b + 2 * ↑(numPairs (.fin u)).length - 2 * ↑(numPairs (.fin u)).length = b := by
    omega
  rw [hback_pos]
  -- Cross `E`: ReturnFromNewTile0(1) -> BackToEnd(0) -> BackModeV(1) -> WalkPastFixedE(1) -> BeforeEOwner0
  refine evLL rfl <| evLR rfl <| evRL rfl <| evLL rfl ?_
  have hepos_eq : b - 1 - 1 = ePos := by omega
  rw [hepos_eq]
  dsimp only [lr0]
  refine scanPairsL .BeforeEOwner0 .BackToLoan hdp ePos
    (true :: false :: (rc donorHdr ++ bankLR))
    (false :: true :: (cells (numPairs (.fin u)) ++ [true, true, false])) ?_
  -- Repay `.pU` loan: BeforeEOwner0(1) -> BackToLoan(0) -> FollowingRepaid0(1) -> Src
  refine evLL rfl <| evLR rfl <| evRR rfl ?_
  have hsrc_pos : ePos - 2 * ↑dpRest.length - 1 + 1 = ePos - 2 * ↑dpRest.length := by omega
  have hsrc_rc : true :: true :: (rc donorHdr ++ bankLR) = rc (donorHdr ++ [.pU]) ++ bankLR := by
    rw [rc_snoc]; rfl
  have hsrc_r : cells dpRest ++ (false :: true :: (cells (numPairs (.fin u)) ++ [true, true, false])) =
      (cells dpRest ++ [false, true] ++ cells (numPairs (.fin u)) ++ cells [.pU]) ++ [false] := by
    simp [cells_cons, fb, sb, List.append_assoc]
  rw [hsrc_pos, hsrc_rc, hsrc_r, RKR_padR]
  -- Step 4: Copy all of `dpRest` via `srcCopyLoop`
  let numRest := List.replicate (2 * u + 1) Pr.pN
  have hnum : numPairs (.fin u) = .pN :: numRest := numPairs_fin_cons u
  rw [hnum]
  refine srcCopyLoop hdp (AllNU_append hdonorNU AllNU_singleton_pU)
    (.inl rfl) (AllNU_replicate_pN (2 * u + 1)) AllNU_singleton_pU ?_
  have hdone_eq : donorHdr ++ [.pU] ++ dpRest = donorHdr ++ (.pU :: dpRest) := by
    simp [List.append_assoc]
  have hout_eq : [.pU] ++ dpRest = .pU :: dpRest := rfl
  rw [hdone_eq, hout_eq, ← hnum]
  -- Step 5: Restore `H.U` from `E = [false, true]` to `.pU = [true, true]`
  have hcells_num : [false, true] ++ cells (numPairs (.fin u)) ++ cells (.pU :: dpRest) =
      false :: true :: true :: false :: (cells numRest ++ cells (.pU :: dpRest)) := by
    rw [hnum]
    simp [cells_cons, fb, sb]
  rw [hcells_num]
  refine evRR rfl <| evRR rfl <| evRR rfl ?_
  refine rev_of_pos (posRL_EndCaseV_0 ?_)
  refine evLL rfl <| evLL rfl <| evLR rfl <| evRR rfl ?_
  let wLeft := donorHdr ++ (.pU :: dpRest) ++ [.pU]
  let wRight := numPairs (.fin u) ++ (.pU :: dpRest)
  have hfd_pos : ePos + 1 + 1 + 1 - 1 - 1 + 1 = o + 2 * ↑wLeft.length := by
    simp [ePos, b, wLeft, List.length_append]
    omega
  have hfd_rc : true :: true :: (rc (donorHdr ++ (.pU :: dpRest)) ++ bankLR) =
      rc wLeft ++ bankLR := by
    rw [rc_snoc]; rfl
  have hfd_r : true :: false :: (cells numRest ++ cells (.pU :: dpRest)) =
      cells wRight := by
    simp [wRight, hnum, cells_cons, fb, sb, cells_append]
  rw [hfd_pos, hfd_rc, hfd_r]
  have hsplit : wLeft ++ wRight = contourPairs a' ++ jTags k := by
    simpa [wLeft, wRight, donorHdr, List.append_assoc] using hout
  refine rev_of_pos ?_
  have htail := tailNormalize hne k p o wLeft wRight hsplit
  rcases htail with ⟨n, rc', hn, hsteps, hnorm⟩
  exact ⟨n, rc', hn, hsteps, hp, o, .inl hnorm⟩

end BuchholzBeeper.Machine59
