import BuchholzBeeper.Machine59.Tape

/-!
# Positive Comparison Phase (`PositiveCompare.lean`)

Implements `positive_compare_phase`: from `NormalCheckpoint cfg a p o` (`p % 2 = 0`)
when `otDom a = .fan2` and `rightmostLeafOT a = some (.fin (u + 1))`:
1. Tail reduction (`posTailReduce`): shrinks `numPairs (.fin (u + 1))` to `numPairs (.fin u)`
   followed by parked `O = [false, true]`, and walks left to `RKL .ScopeV` at the right
   boundary of `donorHdr ++ dp`.
2. Scope rejection loop (`rejectItems`): rejects every `RejItem u` (`closedSib`, `openOmega`,
   `openGe w0 hw0` with `u + 1 ≤ w0`), accumulating `dp = rejItemsPairs items` to the
   left of `H = [.pU] ++ numPairs (.fin u)`.
3. Donor acceptance (`acceptDonor`): on `donorHdr = outerPref ++ [.pU] ++ numPairs (.fin v)`
   (`v ≤ u`), emits `v + 1` paired echoes, confirms strict `v ≤ u`, emits `.pU` via `Out1`,
   repays all comparison marks, and settles at `PosCompareHandoff u v outerPref dp p o cfg'`.
-/

set_option autoImplicit false

namespace BuchholzBeeper.Machine59

open PALogic.Spec
open BuchholzOrdinals
open scoped BuchholzOrdinals.StrictCondBare

/-! ## 1. Arithmetic & Pair-List Helpers -/

private theorem numPairs_fin_succ_snoc (h : Nat) :
    numPairs (.fin (h + 1)) = numPairs (.fin h) ++ [.pN, .pN] := by
  have h2 : 2 * (h + 1 + 1) = 2 * (h + 1) + 2 := by omega
  rw [numPairs, numPairs, h2, ← replicate_add_eq]
  rfl

private theorem numPairs_fin_split (u j : Nat) (hju : j ≤ u) :
    numPairs (.fin u) =
      List.replicate (2 * (u - j)) .pN ++ [.pN] ++ List.replicate (2 * j + 1) .pN := by
  have hlen : 2 * (u + 1) = 2 * (u - j) + 1 + (2 * j + 1) := by omega
  rw [numPairs, hlen, ← replicate_add_eq, ← replicate_add_eq]
  rfl

private theorem numPairs_fin_ge_split (w0 u : Nat) (hw : u + 1 ≤ w0) :
    numPairs (.fin w0) =
      List.replicate (2 * (u + 1)) .pN ++ [.pN, .pN] ++ List.replicate (2 * (w0 - (u + 1))) .pN := by
  have hlen : 2 * (w0 + 1) = 2 * (u + 1) + 2 + 2 * (w0 - (u + 1)) := by omega
  rw [numPairs, hlen, ← replicate_add_eq, ← replicate_add_eq]
  rfl

/-! ## 2. Specialized Linear Scanners (`skipFailedPN`, `recoverHBackLoop`, `scopeOpenAndReturn`) -/

private theorem skipFailedPN {P : RConfig → Prop} :
    (k : Nat) → (b : Int) → (lr r : List Bool) →
    REv (RKL .SkipFailedNumericV (b - 2 * ↑k) lr (cells (List.replicate k .pN) ++ r)) P →
    REv (RKL .SkipFailedNumericV b (rc (List.replicate k .pN) ++ lr) r) P
  | 0, _, _, _, hk => by simpa using hk
  | k + 1, b, lr, r, hk => by
    rw [rc_replicate_snoc]
    change REv (RKL .SkipFailedNumericV b (false :: true :: (rc (List.replicate k .pN) ++ lr)) r) P
    refine evLL rfl <| evLL rfl ?_
    have hb : b - 1 - 1 = b - 2 := by omega
    rw [hb]
    refine skipFailedPN k (b - 2) lr (true :: false :: r) ?_
    have hb2 : b - 2 - 2 * ↑k = b - 2 * ↑(k + 1) := by omega
    have hcells : cells (List.replicate k .pN) ++ (true :: false :: r) =
        cells (List.replicate (k + 1) .pN) ++ r := by
      rw [replicate_snoc, cells_append, List.append_assoc]; rfl
    rwa [hb2, hcells]

private theorem recoverHBackLoop {P : RConfig → Prop} :
    (k : Nat) → (b : Int) → (lr r : List Bool) →
    REv (RKL .RecoverHFinalV (b - 2 * ↑k) lr (cells (List.replicate k .pN) ++ r)) P →
    REv (RKL .RecoverHFinalV b (rc (List.replicate k .pN) ++ lr) r) P
  | 0, _, _, _, hk => by simpa using hk
  | k + 1, b, lr, r, hk => by
    rw [rc_replicate_snoc]
    change REv (RKL .RecoverHFinalV b (false :: true :: (rc (List.replicate k .pN) ++ lr)) r) P
    refine rev_of_pos (posLL_RecoverHFinalV_0 (evLL rfl ?_))
    have hb : b - 1 - 1 = b - 2 := by omega
    rw [hb]
    refine recoverHBackLoop k (b - 2) lr (true :: false :: r) ?_
    have hb2 : b - 2 - 2 * ↑k = b - 2 * ↑(k + 1) := by omega
    have hcells : cells (List.replicate k .pN) ++ (true :: false :: r) =
        cells (List.replicate (k + 1) .pN) ++ r := by
      rw [replicate_snoc, cells_append, List.append_assoc]; rfl
    rwa [hb2, hcells]

/-- Lease opening `.pU` at `ScopeV` to `E = [false, true]`, scan right over `W` (`AllNU W`),
    bounce off parked `O = [false, true]`, scan left via `BackToScopeE` back to `E`, restore
    `E` to `[true, true]`, and enter `EnterE` at `b + 2`. -/
private theorem scopeOpenAndReturn {W : List Pr} (hW : AllNU W) (b : Int) (lrRest : List Bool)
    {P : RConfig → Prop}
    (hk : REv (RKR .EnterE (b + 2) (true :: true :: lrRest) (cells W ++ [false, true, false])) P) :
    REv (RKL .ScopeV (b + 2) (true :: true :: lrRest) (cells W ++ [false, true])) P := by
  refine evLL rfl <| evLR rfl ?_
  have hb1 : b + 2 - 1 = b + 1 := by omega
  rw [hb1]
  refine evRR rfl ?_
  have hb2 : b + 1 + 1 = b + 2 := by omega
  rw [hb2, ← RKR_padR]
  have hpad : (cells W ++ [false, true]) ++ [false] = cells W ++ [false, true, false] := by
    simp [List.append_assoc]
  rw [hpad]
  refine scanPairsR .SeekScopeDebt .SeekScopeDebtstep0 hW (b + 2) (true :: false :: lrRest)
    [false, true, false] ?_
  -- Bounce off `O = [false, true, false]`
  refine evRR rfl <| evRR rfl <| evRL rfl <| evLL rfl <| evLL rfl ?_
  have hb3 : b + 2 + 2 * ↑W.length + 1 + 1 - 1 - 1 = b + 2 + 2 * ↑W.length := by omega
  rw [hb3]
  refine scanPairsL .BackToScopeEstep0 .BackToScopeE hW (b + 2 + 2 * ↑W.length)
    (true :: false :: lrRest) [false, true, false] ?_
  have hb4 : b + 2 + 2 * ↑W.length - 2 * ↑W.length = b + 2 := by omega
  rw [hb4]
  -- BackToScopeEstep0(1) -> BackToScopeE(0) -> EnterSingleCandidateV(1) -> EnterE
  refine evLL rfl <| evLR rfl <| evRR rfl ?_
  have hb5 : b + 2 - 1 + 1 = b + 2 := by omega
  rw [hb5]
  exact hk

/-! ## 3. Stage 1: Tail Reduction of Head `h = u + 1` -/

private theorem posTailReduce {cfg : RConfig} {a : OT} {u p : Nat} {o : Int} {L : List Pr}
    (hnorm : NormalCheckpoint cfg a p o)
    (hlbl : rightmostLeafOT a = some (.fin (u + 1)))
    (hcp : contourPairs a = L ++ [.pU] ++ numPairs (.fin (u + 1))) :
    REvPos cfg (fun rcMid =>
      rcMid = RKL .ScopeV (o + 2 * ↑L.length) (rc L ++ ([false, false] ++ rc (List.replicate p .pN)))
        (cells ([.pU] ++ numPairs (.fin u)) ++ [false, true])) := by
  let bankLR := [false, false] ++ rc (List.replicate p .pN)
  have hrcEq : cfg = RKL .TailFirstTag (o + 2 * ↑L.length + 2 + 2 * ↑(numPairs (.fin u)).length + 3)
      (true :: false :: true :: (rc (numPairs (.fin u)) ++ ([true, true] ++ (rc L ++ bankLR)))) [false] := by
    rcases cfg with ⟨role, head, tape⟩
    rcases hnorm with ⟨hrole, hhead, htape⟩
    dsimp only at hrole hhead htape
    have hcr : role = .TailFirstTag := by
      rw [hrole]
      unfold checkpointRole
      rw [hlbl]
    have hcp' : contourPairs a = L ++ [.pU] ++ (numPairs (.fin u) ++ [.pN, .pN]) := by
      rw [hcp, numPairs_fin_succ_snoc]
    have hlen : (contour a).length = 2 * L.length + 2 + 2 * (numPairs (.fin u)).length + 4 := by
      rw [contour_eq_cells, cells_length, hcp']
      simp [List.length_append]
      omega
    have hhd : head = (o + 2 * ↑L.length + 2 + 2 * ↑(numPairs (.fin u)).length + 3) - 1 := by
      rw [hhead, hlen]
      omega
    have htp : tape = zipperTape (o + 2 * ↑L.length + 2 + 2 * ↑(numPairs (.fin u)).length + 3)
        (true :: false :: true :: (rc (numPairs (.fin u)) ++ ([true, true] ++ (rc L ++ bankLR)))) [false] := by
      rw [htape, tapeOf_eq_zipperTape, contour_eq_cells]
      have hsh := zipperTape_shift_cells (contourPairs a) o bankLR []
      rw [List.append_nil] at hsh
      rw [← hsh, hcp', rc_append, rc_append, rc_append]
      have hlen2 : o + 2 * ↑(L ++ [Pr.pU] ++ (numPairs (.fin u) ++ [Pr.pN, Pr.pN])).length =
          (o + 2 * ↑L.length + 2 + 2 * ↑(numPairs (.fin u)).length + 3) + 1 := by
        simp [List.length_append]
        omega
      have hrcEnd : rc ([Pr.pN, Pr.pN] : List Pr) = [false, true, false, true] := rfl
      have hrcU : rc ([Pr.pU] : List Pr) = [true, true] := rfl
      rw [hlen2, hrcEnd, hrcU]
      have hzip := zipperTape_shift
        (o + 2 * ↑L.length + 2 + 2 * ↑(numPairs (.fin u)).length + 3)
        false
        (true :: false :: true :: (rc (numPairs (.fin u)) ++ ([true, true] ++ (rc L ++ bankLR))))
        []
      simpa [List.append_assoc] using hzip
    subst hcr hhd htp
    rfl
  rw [hrcEq]
  -- TailFirstTag(1) -> TailBeforeV(0) -> TailEraseX(1) -> LastUnitV(0) -> PosSentinelT(0) -> PosSentinelV(0) -> LeaveInitialHT(0) -> SkipFailedNumericV
  refine posLL rfl <| evLL rfl <| evLL rfl ?_
  have hrcNumCons : rc (numPairs (.fin u)) = false :: true :: rc (List.replicate (2 * u + 1) .pN) := by
    have h2 : 2 * (u + 1) = (2 * u + 1) + 1 := by omega
    rw [numPairs, h2, rc_replicate_snoc]; rfl
  rw [hrcNumCons]
  refine evLR rfl <| evRR rfl <| evRL rfl <| evLL rfl ?_
  have hb1 : o + 2 * ↑L.length + 2 + 2 * ↑(numPairs (.fin u)).length + 3 - 1 - 1 - 1 + 1 - 1 =
      (o + 2 * ↑L.length + 2) + 2 * ↑(2 * (u + 1)) := by
    simp [numPairs]; omega
  have hrcNum : false :: (true :: rc (List.replicate (2 * u + 1) Pr.pN)).append ([true, true] ++ (rc L ++ bankLR)) =
      rc (List.replicate (2 * (u + 1)) .pN) ++ ([true, true] ++ (rc L ++ bankLR)) := by
    have h2 : 2 * (u + 1) = (2 * u + 1) + 1 := by omega
    have hr : rc (List.replicate (2 * (u + 1)) Pr.pN) =
        false :: true :: rc (List.replicate (2 * u + 1) Pr.pN) := by
      rw [h2, rc_replicate_snoc]; rfl
    rw [hr]; rfl
  rw [hb1, hrcNum]
  have hpadR : RKL .SkipFailedNumericV ((o + 2 * ↑L.length + 2) + 2 * ↑(2 * (u + 1)))
      (rc (List.replicate (2 * (u + 1)) .pN) ++ ([true, true] ++ (rc L ++ bankLR)))
      [false, true, false, false] =
    RKL .SkipFailedNumericV ((o + 2 * ↑L.length + 2) + 2 * ↑(2 * (u + 1)))
      (rc (List.replicate (2 * (u + 1)) .pN) ++ ([true, true] ++ (rc L ++ bankLR)))
      [false, true] := by
    change RKL _ _ _ ([false, true] ++ List.replicate 2 false) = _
    exact RKL_padR_rep _ _ _ _ 2
  rw [hpadR]
  refine skipFailedPN (2 * (u + 1)) (o + 2 * ↑L.length + 2 + 2 * ↑(2 * (u + 1)))
    ([true, true] ++ (rc L ++ bankLR)) [false, true] ?_
  have hb2 : o + 2 * ↑L.length + 2 + 2 * ↑(2 * (u + 1)) - 2 * ↑(2 * (u + 1)) = o + 2 * ↑L.length + 2 := by
    omega
  rw [hb2]
  -- SkipFailedNumericV(1) -> ScopeXFirstT(1) -> ScopeV
  refine evLL rfl <| evLL rfl ?_
  have hb3 : o + 2 * ↑L.length + 2 - 1 - 1 = o + 2 * ↑L.length := by omega
  rw [hb3]
  exact rev_done rfl

/-! ## 4. Shared Paired-Echo Machinery (`echoZero`, `echoStep`, `echoLoop`, `echoPrefix`) -/

/-- Echo `0` from `EnterE` at the first double-pair `[.pN, .pN]`: marks pair `2 * u` of
    `numPairs (.fin u)` to `.pG = [false, false]` and returns to `RKR .EnterE (b + 4)` after
    restoring the double-pair to `rc [.pN, .pN]`. -/
private theorem echoZero {u : Nat} {remRight midLeft : List Pr}
    (hrem : AllNU remRight) (hmid : AllNU midLeft)
    (b : Int) (lrBase : List Bool) {P : RConfig → Prop}
    (hk : REv (RKR .EnterE (b + 4) (rc [.pN, .pN] ++ lrBase)
      (cells remRight ++ cells midLeft ++ [true, true] ++
        cells (List.replicate (2 * u) .pN) ++ [false, false] ++ cells (List.replicate 1 .pN) ++
        [false, true, false])) P) :
    REv (RKR .EnterE b lrBase
      (cells ([.pN, .pN] ++ remRight) ++ cells midLeft ++ [true, true] ++
        cells (numPairs (.fin u)) ++ [false, true, false])) P := by
  let W := remRight ++ midLeft ++ [.pU] ++ numPairs (.fin u)
  have hWNU : AllNU W :=
    AllNU_append (AllNU_append (AllNU_append hrem hmid) AllNU_singleton_pU) (AllNU_numPairs (.fin u))
  have hstart : cells ([.pN, .pN] ++ remRight) ++ cells midLeft ++ [true, true] ++
      cells (numPairs (.fin u)) ++ [false, true, false] =
      true :: false :: true :: false :: (cells W ++ [false, true, false]) := by
    simp [W, cells_append, cells_cons, fb, sb, List.append_assoc]
  rw [hstart]
  -- EnterE(1) -> ENumericV(0) -> Src(1) -> SrcV(0) -> Out0
  refine evRR rfl <| evRR rfl <| evRR rfl <| evRR rfl ?_
  have hbOut : b + 1 + 1 + 1 + 1 = b + 4 := by omega
  rw [hbOut]
  refine scanPairsR .Out0 .Out0step0 hWNU (b + 4) (false :: false :: false :: true :: lrBase)
    [false, true, false] ?_
  -- At `O = [false, true, false]`: Out0(0) -> OutGate0(1) -> ProbeH1(0) -> FirstGrantSentinelV(1) -> FirstGrantSentinelT(0) -> PairSkipV
  refine evRR rfl <| evRR rfl <| evRL rfl <| evLL rfl <| evLL rfl ?_
  let wBase := remRight ++ midLeft ++ [.pU] ++ List.replicate (2 * u) .pN
  have hWNU2 : AllNU wBase :=
    AllNU_append (AllNU_append (AllNU_append hrem hmid) AllNU_singleton_pU) (AllNU_replicate_pN (2 * u))
  have hsplitU : numPairs (.fin u) = List.replicate (2 * u) .pN ++ [.pN, .pN] := by
    have h2 : 2 * (u + 1) = 2 * u + 2 := by omega
    rw [numPairs, h2, ← replicate_add_eq]; rfl
  have hrcSplit : rc W ++ (false :: false :: false :: true :: lrBase) =
      false :: true :: false :: true :: (rc wBase ++ (false :: false :: false :: true :: lrBase)) := by
    have hW2 : W = wBase ++ [.pN, .pN] := by simp [W, wBase, hsplitU, List.append_assoc]
    rw [hW2, rc_append]
    rfl
  have hbSkip : b + 4 + 2 * ↑W.length + 1 + 1 - 1 - 1 = b + 4 + 2 * ↑wBase.length + 4 := by
    have hlenW : W.length = wBase.length + 2 := by
      simp [W, wBase, numPairs, List.length_append]; omega
    omega
  rw [hrcSplit, hbSkip]
  -- PairSkipV(0) -> PairSkipT(1) -> GrantPreviousV(0) -> MarkNewHT(1 -> 0L) -> ReturnFromNewTile0
  refine evLL rfl <| evLL rfl <| evLL rfl <| evLL rfl ?_
  have hbRet : b + 4 + 2 * ↑wBase.length + 4 - 1 - 1 - 1 - 1 =
      (b + 4) + 2 * ↑wBase.length := by omega
  rw [hbRet]
  refine scanPairsL .ReturnFromNewTile0 .BackToEnd hWNU2 (b + 4 + 2 * ↑wBase.length)
    (false :: false :: false :: true :: lrBase) (false :: false :: true :: false :: [false, true, false]) ?_
  have hbFin : (b + 4) + 2 * ↑wBase.length - 2 * ↑wBase.length = b + 4 := by omega
  rw [hbFin]
  -- ReturnFromNewTile0(0) -> BackToEnd(0) -> BackModeV(0) -> EnterE
  refine evLL rfl <| evLR rfl <| evRR rfl ?_
  have hbExit : b + 4 - 1 + 1 = b + 4 := by omega
  rw [hbExit]
  have hrcFin : false :: true :: false :: true :: lrBase = rc [.pN, .pN] ++ lrBase := rfl
  have hrFin : cells wBase ++ (false :: false :: true :: false :: [false, true, false]) =
      cells remRight ++ cells midLeft ++ [true, true] ++
        cells (List.replicate (2 * u) .pN) ++ [false, false] ++ cells (List.replicate 1 .pN) ++
        [false, true, false] := by
    simp [wBase, cells_append, cells_cons, fb, sb, List.append_assoc]
  rw [hrcFin, hrFin]
  exact hk

/-- One inductive echo step (`0 ≤ j < u`, `u - j = k' + 1`): from `RKR .EnterE`, consumes
    one double-pair `[.pN, .pN]`, shifts `.pG` one pair left in `numPairs (.fin u)` (from `2 * (k' + 1)`
    to `2 * k'`), and returns to `RKR .EnterE (b + 4)`. -/
private theorem echoStep {k' j : Nat} {remRight midLeft : List Pr}
    (hrem : AllNU remRight) (hmid : AllNU midLeft)
    (b : Int) (lrBase : List Bool) {P : RConfig → Prop}
    (hk : REv (RKR .EnterE (b + 4) (rc [.pN, .pN] ++ lrBase)
      (cells remRight ++ cells midLeft ++ [true, true] ++
        cells (List.replicate (2 * k') .pN) ++ [false, false] ++ cells (List.replicate (2 * (j + 1) + 1) .pN) ++
        [false, true, false])) P) :
    REv (RKR .EnterE b lrBase
      (cells ([.pN, .pN] ++ remRight) ++ cells midLeft ++ [true, true] ++
        cells (List.replicate (2 * (k' + 1)) .pN) ++ [false, false] ++ cells (List.replicate (2 * j + 1) .pN) ++
        [false, true, false])) P := by
  let wBase := remRight ++ midLeft ++ [.pU] ++ List.replicate (2 * k') .pN
  let W := wBase ++ [.pN, .pN]
  have hwBaseNU : AllNU wBase :=
    AllNU_append (AllNU_append (AllNU_append hrem hmid) AllNU_singleton_pU) (AllNU_replicate_pN (2 * k'))
  have hWNU : AllNU W := AllNU_append hwBaseNU ⟨.inl rfl, ⟨.inl rfl, trivial⟩⟩
  have hrep_k : List.replicate (2 * (k' + 1)) Pr.pN = List.replicate (2 * k') .pN ++ [.pN, .pN] := by
    have h2 : 2 * (k' + 1) = 2 * k' + 2 := by omega
    rw [h2, ← replicate_add_eq]; rfl
  have hrep_j : List.replicate (2 * j + 1) Pr.pN = .pN :: List.replicate (2 * j) .pN := by
    rw [List.replicate_succ]
  have hstart : cells ([.pN, .pN] ++ remRight) ++ cells midLeft ++ [true, true] ++
      cells (List.replicate (2 * (k' + 1)) .pN) ++ [false, false] ++ cells (List.replicate (2 * j + 1) .pN) ++
      [false, true, false] =
      true :: false :: true :: false ::
        (cells W ++ (false :: false :: true :: false :: (cells (List.replicate (2 * j) .pN) ++ [false, true, false]))) := by
    simp [W, wBase, hrep_k, hrep_j, cells_append, cells_cons, fb, sb, List.append_assoc]
  rw [hstart]
  -- EnterE(1) -> ENumericV(0) -> Src(1) -> SrcV(0) -> Out0
  refine evRR rfl <| evRR rfl <| evRR rfl <| evRR rfl ?_
  have hbOut : b + 1 + 1 + 1 + 1 = b + 4 := by omega
  rw [hbOut]
  refine scanPairsR .Out0 .Out0step0 hWNU (b + 4) (false :: false :: false :: true :: lrBase)
    (false :: false :: true :: false :: (cells (List.replicate (2 * j) .pN) ++ [false, true, false])) ?_
  -- Hit `.pG = [false, false]` followed by `true`: Out0(0) -> OutGate0(0) -> ProbeH0(1) -> PayOldNumberV(0) -> PayOldNumberT(0 -> 1L) -> PairSkipV
  refine evRR rfl <| evRR rfl <| evRL rfl <| evLL rfl <| evLL rfl ?_
  have hbSkip : b + 4 + 2 * ↑W.length + 1 + 1 - 1 - 1 = b + 4 + 2 * ↑wBase.length + 4 := by
    have hlenW : W.length = wBase.length + 2 := by simp [W]
    omega
  have hrcSplit : rc W ++ (false :: false :: false :: true :: lrBase) =
      false :: true :: false :: true :: (rc wBase ++ (false :: false :: false :: true :: lrBase)) := by
    rw [show W = wBase ++ [.pN, .pN] from rfl, rc_append]; rfl
  rw [hbSkip, hrcSplit]
  -- PairSkipV(0) -> PairSkipT(1) -> GrantPreviousV(0) -> MarkNewHT(1 -> 0L) -> ReturnFromNewTile0
  refine evLL rfl <| evLL rfl <| evLL rfl <| evLL rfl ?_
  have hbRet : b + 4 + 2 * ↑wBase.length + 4 - 1 - 1 - 1 - 1 = (b + 4) + 2 * ↑wBase.length := by omega
  rw [hbRet]
  refine scanPairsL .ReturnFromNewTile0 .BackToEnd hwBaseNU (b + 4 + 2 * ↑wBase.length)
    (false :: false :: false :: true :: lrBase)
    (false :: false :: true :: false :: true :: false :: (true :: false :: (cells (List.replicate (2 * j) .pN) ++ [false, true, false]))) ?_
  have hbFin : (b + 4) + 2 * ↑wBase.length - 2 * ↑wBase.length = b + 4 := by omega
  rw [hbFin]
  -- ReturnFromNewTile0(0) -> BackToEnd(0) -> BackModeV(0) -> EnterE
  refine evLL rfl <| evLR rfl <| evRR rfl ?_
  have hbExit : b + 4 - 1 + 1 = b + 4 := by omega
  rw [hbExit]
  have hrcFin : false :: true :: false :: true :: lrBase = rc [.pN, .pN] ++ lrBase := rfl
  have hrep_j1 : List.replicate (2 * (j + 1) + 1) Pr.pN =
      [.pN, .pN] ++ List.replicate (2 * j + 1) .pN := by
    have h2 : 2 * (j + 1) + 1 = 2 + (2 * j + 1) := by omega
    rw [h2, ← replicate_add_eq]; rfl
  have hrFin : cells wBase ++ (false :: false :: true :: false :: true :: false :: (true :: false :: (cells (List.replicate (2 * j) .pN) ++ [false, true, false]))) =
      cells remRight ++ cells midLeft ++ [true, true] ++
        cells (List.replicate (2 * k') .pN) ++ [false, false] ++ cells (List.replicate (2 * (j + 1) + 1) .pN) ++
        [false, true, false] := by
    simp [wBase, hrep_j, hrep_j1, cells_append, cells_cons, fb, sb, List.append_assoc]
  rw [hrcFin, hrFin]
  exact hk

/-- Execute `d` inductive echo steps (`j₀` → `j₀ + d`, shifting `.pG` left by `d` pairs). -/
private theorem echoLoop {u : Nat} :
    (d j0 : Nat) → d + j0 ≤ u →
    {remRight midLeft : List Pr} →
    AllNU remRight → AllNU midLeft →
    (b : Int) → (lrBase : List Bool) → {P : RConfig → Prop} →
    REv (RKR .EnterE (b + 4 * ↑d) (rc (List.replicate (2 * d) .pN) ++ lrBase)
      (cells remRight ++ cells midLeft ++ [true, true] ++
        cells (List.replicate (2 * (u - (j0 + d))) .pN) ++ [false, false] ++
        cells (List.replicate (2 * (j0 + d) + 1) .pN) ++ [false, true, false])) P →
    REv (RKR .EnterE b lrBase
      (cells (List.replicate (2 * d) .pN ++ remRight) ++ cells midLeft ++ [true, true] ++
        cells (List.replicate (2 * (u - j0)) .pN) ++ [false, false] ++
        cells (List.replicate (2 * j0 + 1) .pN) ++ [false, true, false])) P
  | 0, j0, _, remRight, midLeft, _, _, b, lrBase, P, hk => by
    simpa using hk
  | d + 1, j0, hle, remRight, midLeft, hrem, hmid, b, lrBase, P, hk => by
    have hsplit : List.replicate (2 * (d + 1)) Pr.pN ++ remRight =
        [.pN, .pN] ++ (List.replicate (2 * d) .pN ++ remRight) := by
      have h2 : 2 * (d + 1) = 2 + 2 * d := by omega
      rw [h2, ← replicate_add_eq, List.append_assoc]; rfl
    have hk' : u - j0 = (u - (j0 + 1)) + 1 := by omega
    rw [hsplit, hk']
    have hrem' : AllNU (List.replicate (2 * d) .pN ++ remRight) :=
      AllNU_append (AllNU_replicate_pN (2 * d)) hrem
    refine echoStep hrem' hmid b lrBase ?_
    refine echoLoop d (j0 + 1) (by omega) hrem hmid (b + 4) (rc [.pN, .pN] ++ lrBase) ?_
    have hb : b + 4 + 4 * ↑d = b + 4 * ↑(d + 1) := by omega
    have hrc : rc (List.replicate (2 * d) .pN) ++ (rc [.pN, .pN] ++ lrBase) =
        rc (List.replicate (2 * (d + 1)) .pN) ++ lrBase := by
      have h2 : 2 * (d + 1) = 2 + 2 * d := by omega
      rw [← List.append_assoc, ← rc_append, h2, ← replicate_add_eq]; rfl
    have hj : j0 + 1 + d = j0 + (d + 1) := by omega
    rw [← hb, ← hrc, ← hj] at hk
    exact hk

/-- Combined `v + 1` echoes (`echoZero` followed by `echoLoop v 0`) from `RKR .EnterE` at
    the start of `List.replicate (2 * (v + 1)) .pN ++ remTail`. -/
private theorem echoPrefix {u v : Nat} (hvu : v ≤ u) {remTail midLeft : List Pr}
    (hrem : AllNU remTail) (hmid : AllNU midLeft)
    (b : Int) (lrBase : List Bool) {P : RConfig → Prop}
    (hk : REv (RKR .EnterE (b + 4 * ↑(v + 1))
      (rc (List.replicate (2 * (v + 1)) .pN) ++ lrBase)
      (cells remTail ++ cells midLeft ++ [true, true] ++
        cells (List.replicate (2 * (u - v)) .pN) ++ [false, false] ++
        cells (List.replicate (2 * v + 1) .pN) ++ [false, true, false])) P) :
    REv (RKR .EnterE b lrBase
      (cells (List.replicate (2 * (v + 1)) .pN ++ remTail) ++ cells midLeft ++ [true, true] ++
        cells (numPairs (.fin u)) ++ [false, true, false])) P := by
  have hsplit : List.replicate (2 * (v + 1)) Pr.pN ++ remTail =
      [.pN, .pN] ++ (List.replicate (2 * v) .pN ++ remTail) := by
    have h2 : 2 * (v + 1) = 2 + 2 * v := by omega
    rw [h2, ← replicate_add_eq, List.append_assoc]; rfl
  rw [hsplit]
  have hrem' : AllNU (List.replicate (2 * v) .pN ++ remTail) :=
    AllNU_append (AllNU_replicate_pN (2 * v)) hrem
  refine echoZero hrem' hmid b lrBase ?_
  have h2u : List.replicate (2 * u) Pr.pN = List.replicate (2 * (u - 0)) .pN := by simp
  have h1 : List.replicate 1 Pr.pN = List.replicate (2 * 0 + 1) .pN := rfl
  rw [h2u, h1]
  refine echoLoop v 0 (by omega) hrem hmid (b + 4) (rc [.pN, .pN] ++ lrBase) ?_
  have hb : b + 4 + 4 * ↑v = b + 4 * ↑(v + 1) := by omega
  have hrc : rc (List.replicate (2 * v) .pN) ++ (rc [.pN, .pN] ++ lrBase) =
      rc (List.replicate (2 * (v + 1)) .pN) ++ lrBase := by
    have h2 : 2 * (v + 1) = 2 + 2 * v := by omega
    rw [← List.append_assoc, ← rc_append, h2, ← replicate_add_eq]; rfl
  have hz : 0 + v = v := Nat.zero_add v
  rw [hz, hb, hrc]
  exact hk

/-! ## 5. Stage 2: Scope Rejection Loop (`rejectOneItem`, `rejectItems`) -/

private theorem rejectOpenOmega {u : Nat} (skippedItems : List (RejItem u))
    (b : Int) (lrRest : List Bool) {P : RConfig → Prop}
    (hk : REv (RKL .ScopeV b lrRest
      (cells ([.pU] ++ rejItemsPairs skippedItems ++ [.pU] ++ numPairs (.fin u)) ++ [false, true])) P) :
    REv (RKL .ScopeV (b + 2) (true :: true :: lrRest)
      (cells (rejItemsPairs skippedItems ++ [.pU] ++ numPairs (.fin u)) ++ [false, true])) P := by
  let skipped := rejItemsPairs skippedItems
  have hskDef : rejItemsPairs skippedItems = skipped := rfl
  rw [hskDef] at hk ⊢
  have hsk : AllNU skipped := AllNU_rejItemsPairs skippedItems
  let W := skipped ++ [.pU] ++ numPairs (.fin u)
  have hWNU : AllNU W := AllNU_append (AllNU_append hsk AllNU_singleton_pU) (AllNU_numPairs (.fin u))
  refine scopeOpenAndReturn hWNU b lrRest ?_
  obtain ⟨wTail, hwTail⟩ : ∃ wTail, W = .pU :: wTail := by
    cases skippedItems with
    | nil => exact ⟨numPairs (.fin u), rfl⟩
    | cons it rest =>
      obtain ⟨dpRest, hdp, _⟩ := rejItemsPairs_cons_pU it rest
      exact ⟨dpRest ++ [.pU] ++ numPairs (.fin u), by simp [W, skipped, hdp, List.append_assoc]⟩
  rw [hwTail, cells_cons]
  dsimp only [fb, sb, List.cons_append, List.nil_append]
  -- EnterE(1) -> ENumericV(1) -> SkipBareT(1) -> BeforeU2V(1) -> ScopeXFirstT(1) -> ScopeV
  refine evRR rfl <| evRL rfl <| evLL rfl <| evLL rfl <| evLL rfl ?_
  have hbExit : b + 2 + 1 - 1 - 1 - 1 = b := by omega
  have hrExit : true :: true :: true :: true :: (cells wTail ++ [false, true, false]) =
      (cells ([.pU] ++ skipped ++ [.pU] ++ numPairs (.fin u)) ++ [false, true]) ++ [false] := by
    have hW_pU : [Pr.pU] ++ skipped ++ [Pr.pU] ++ numPairs (.fin u) = [Pr.pU] ++ (Pr.pU :: wTail) := by
      simp [← hwTail, W, List.append_assoc]
    rw [hW_pU]
    simp [cells_cons, fb, sb, List.append_assoc]
  rw [hbExit, hrExit, RKL_padR]
  exact hk

private theorem rejectOpenGe {u w0 : Nat} (hw0 : u + 1 ≤ w0) (skippedItems : List (RejItem u))
    (b : Int) (lrRest : List Bool) {P : RConfig → Prop}
    (hk : REv (RKL .ScopeV b lrRest
      (cells (([.pU] ++ numPairs (.fin w0)) ++ rejItemsPairs skippedItems ++ [.pU] ++ numPairs (.fin u)) ++ [false, true])) P) :
    REv (RKL .ScopeV (b + 2 * ↑([Pr.pU] ++ numPairs (.fin w0)).length)
      (rc ([Pr.pU] ++ numPairs (.fin w0)) ++ lrRest)
      (cells (rejItemsPairs skippedItems ++ [.pU] ++ numPairs (.fin u)) ++ [false, true])) P := by
  let skipped := rejItemsPairs skippedItems
  have hskDef : rejItemsPairs skippedItems = skipped := rfl
  rw [hskDef] at hk ⊢
  have hsk : AllNU skipped := AllNU_rejItemsPairs skippedItems
  have hk' : REv (RKL .ScopeV b lrRest
      (cells ([.pU] ++ numPairs (.fin w0)) ++ (cells (skipped ++ [.pU] ++ numPairs (.fin u)) ++ [false, true]))) P := by
    simpa only [cells_append, List.append_assoc] using hk
  have hrcU : rc ([Pr.pU] : List Pr) = [true, true] := rfl
  have hbLen : b + 2 * ↑([Pr.pU] ++ numPairs (.fin w0)).length =
      (b + 2) + 2 * ↑(numPairs (.fin w0)).length := by
    simp; omega
  rw [rc_append, List.append_assoc, hrcU, hbLen]
  refine scopeSkipNum (.fin w0) (b + 2) ([true, true] ++ lrRest)
    (cells (skipped ++ [.pU] ++ numPairs (.fin u)) ++ [false, true]) ?_
  rw [← List.append_assoc, ← cells_append]
  let numW0 := numPairs (.fin w0)
  let W := numW0 ++ skipped ++ [.pU] ++ numPairs (.fin u)
  have hWNU : AllNU W :=
    AllNU_append (AllNU_append (AllNU_append (AllNU_numPairs (.fin w0)) hsk) AllNU_singleton_pU)
      (AllNU_numPairs (.fin u))
  have hW_eq : cells (numPairs (.fin w0) ++ (skipped ++ [.pU] ++ numPairs (.fin u))) = cells W := by
    simp [W, numW0, List.append_assoc]
  rw [hW_eq]
  refine scopeOpenAndReturn hWNU b lrRest ?_
  -- Split `numW0 = List.replicate (2 * (u + 1)) .pN ++ ([.pN, .pN] ++ remGe)`
  let remGe := List.replicate (2 * (w0 - (u + 1))) Pr.pN
  let remTail := [.pN, .pN] ++ remGe
  have hremGeNU : AllNU remGe := AllNU_replicate_pN (2 * (w0 - (u + 1)))
  have hremTailNU : AllNU remTail := ⟨.inl rfl, ⟨.inl rfl, hremGeNU⟩⟩
  have hWsplit : cells W ++ [false, true, false] =
      cells (List.replicate (2 * (u + 1)) .pN ++ remTail) ++ cells skipped ++ [true, true] ++
        cells (numPairs (.fin u)) ++ [false, true, false] := by
    have hnumSplit : numW0 = List.replicate (2 * (u + 1)) .pN ++ remTail := by
      simpa [numW0, remTail, remGe, List.append_assoc] using numPairs_fin_ge_split w0 u hw0
    simp [W, hnumSplit, cells_append, cells_cons, fb, sb, List.append_assoc]
  rw [hWsplit]
  -- Run `u + 1` echoes (`echoPrefix (Nat.le_refl u)`)
  refine echoPrefix (Nat.le_refl u) hremTailNU hsk (b + 2) (true :: true :: lrRest) ?_
  simp only [Nat.sub_self, Nat.mul_zero, List.replicate_zero, cells_nil, List.append_nil]
  -- Now at `EnterE` on `remTail = [.pN, .pN] ++ remGe`, with `.pG` at index 0 of `numPairs (.fin u)`
  have hstartRej : cells remTail ++ cells skipped ++ [true, true] ++
      [false, false] ++ cells (List.replicate (2 * u + 1) .pN) ++ [false, true, false] =
      true :: false :: true :: false ::
        (cells (remGe ++ skipped ++ [.pU]) ++
          (false :: false :: true :: false :: (cells (List.replicate (2 * u) .pN) ++ [false, true, false]))) := by
    have hrep2u : List.replicate (2 * u + 1) Pr.pN = .pN :: List.replicate (2 * u) .pN := by
      rw [List.replicate_succ]
    simp [remTail, hrep2u, cells_append, cells_cons, fb, sb, List.append_assoc]
  rw [hstartRej]
  -- Echo `u + 1`: EnterE(1) -> ENumericV(0) -> Src(1) -> SrcV(0) -> Out0
  refine evRR rfl <| evRR rfl <| evRR rfl <| evRR rfl ?_
  let bAfter : Int := b + 2 + 4 * ↑(u + 1) + 4
  have hbAfter : b + 2 + 4 * ↑(u + 1) + 1 + 1 + 1 + 1 = bAfter := by
    dsimp [bAfter]; omega
  rw [hbAfter]
  let wHit := remGe ++ skipped ++ [.pU]
  have hwHitNU : AllNU wHit := AllNU_append (AllNU_append hremGeNU hsk) AllNU_singleton_pU
  refine scanPairsR .Out0 .Out0step0 hwHitNU bAfter
    (false :: false :: false :: true :: (rc (List.replicate (2 * (u + 1)) .pN) ++ (true :: true :: lrRest)))
    (false :: false :: true :: false :: (cells (List.replicate (2 * u) .pN) ++ [false, true, false])) ?_
  -- Hit `.pG` at index 0 of `numPairs (.fin u)`:
  -- Out0(0) -> OutGate0(0) -> ProbeH0(1) -> PayOldNumberV(0) -> PayOldNumberT(0 -> 1L) -> PairSkipV
  refine evRR rfl <| evRR rfl <| evRL rfl <| evLL rfl <| evLL rfl ?_
  let wWalk := remGe ++ skipped
  have hwWalkNU : AllNU wWalk := AllNU_append hremGeNU hsk
  have hrcHit : rc wHit ++ (false :: false :: false :: true :: (rc (List.replicate (2 * (u + 1)) .pN) ++ (true :: true :: lrRest))) =
      true :: true :: (rc wWalk ++ (false :: false :: false :: true :: (rc (List.replicate (2 * (u + 1)) .pN) ++ (true :: true :: lrRest)))) := by
    have hw : wHit = wWalk ++ [.pU] := rfl
    rw [hw, rc_snoc]; rfl
  have hbHit : bAfter + 2 * ↑wHit.length + 1 + 1 - 1 - 1 = bAfter + 2 * ↑wWalk.length + 2 := by
    have hlen : wHit.length = wWalk.length + 1 := by
      rw [show wHit = wWalk ++ [.pU] from rfl, List.length_append]; rfl
    omega
  rw [hrcHit, hbHit]
  -- Exhausted at `H.U`: PairSkipV(1) -> LeaveHScopeT(1) -> BackToScopeEstep0
  refine evLL rfl <| evLL rfl ?_
  have hbWalk : bAfter + 2 * ↑wWalk.length + 2 - 1 - 1 = bAfter + 2 * ↑wWalk.length := by omega
  rw [hbWalk]
  refine scanPairsL .BackToScopeEstep0 .BackToScopeE hwWalkNU (bAfter + 2 * ↑wWalk.length)
    (false :: false :: false :: true :: (rc (List.replicate (2 * (u + 1)) .pN) ++ (true :: true :: lrRest)))
    (true :: true :: true :: false :: true :: false :: (cells (List.replicate (2 * u) .pN) ++ [false, true, false])) ?_
  have hbRetE : bAfter + 2 * ↑wWalk.length - 2 * ↑wWalk.length = bAfter := by omega
  rw [hbRetE]
  -- BackToScopeEstep0(0) -> BackToScopeE(0 -> 1R) -> EnterSingleCandidateV(0 -> 0L) -> BeforeFailedLoanT(1 -> 1L) -> SkipFailedNumericV
  refine evLL rfl <| evLR rfl <| evRL rfl <| evLL rfl ?_
  have hrc23 : false :: true :: (rc (List.replicate (2 * (u + 1)) .pN) ++ (true :: true :: lrRest)) =
      rc (List.replicate (2 * u + 3) .pN) ++ (true :: true :: lrRest) := by
    have h2 : 2 * u + 3 = 2 * (u + 1) + 1 := by omega
    rw [h2, rc_replicate_snoc]; rfl
  have hbSkipPN : bAfter - 1 - 1 = (b + 2) + 2 * ↑(2 * u + 3) := by
    dsimp [bAfter]; omega
  rw [hrc23, hbSkipPN]
  refine skipFailedPN (2 * u + 3) ((b + 2) + 2 * ↑(2 * u + 3)) (true :: true :: lrRest)
    (true :: false :: (cells wWalk ++ (true :: true :: true :: false :: true :: false :: (cells (List.replicate (2 * u) .pN) ++ [false, true, false])))) ?_
  have hbDonePN : (b + 2) + 2 * ↑(2 * u + 3) - 2 * ↑(2 * u + 3) = b + 2 := by omega
  rw [hbDonePN]
  -- SkipFailedNumericV(1) -> ScopeXFirstT(1) -> ScopeV
  refine evLL rfl <| evLL rfl ?_
  have hbFinal : b + 2 - 1 - 1 = b := by omega
  have hrFinal : true :: true :: (cells (List.replicate (2 * u + 3) .pN) ++
      (true :: false :: (cells wWalk ++ (true :: true :: true :: false :: true :: false :: (cells (List.replicate (2 * u) .pN) ++ [false, true, false]))))) =
      (cells ([.pU] ++ numPairs (.fin w0)) ++ (cells (skipped ++ [.pU] ++ numPairs (.fin u)) ++ [false, true])) ++ [false] := by
    have hnumSplit : numW0 = List.replicate (2 * u + 3) .pN ++ [.pN] ++ remGe := by
      have hlen : 2 * (w0 + 1) = (2 * u + 3) + 1 + 2 * (w0 - (u + 1)) := by omega
      rw [show numW0 = numPairs (.fin w0) from rfl, numPairs, hlen, ← replicate_add_eq, ← replicate_add_eq]
      rfl
    have hnumU : numPairs (.fin u) = List.replicate (2 * (u + 1)) .pN := rfl
    have h22 : 2 * (u + 1) = 2 + 2 * u := by omega
    simp [wWalk, ← show numW0 = numPairs (.fin w0) from rfl, hnumSplit, hnumU, h22, ← replicate_add_eq,
      cells_append, cells_cons, fb, sb, List.append_assoc]
  rw [hbFinal, hrFinal, RKL_padR]
  exact hk'

private theorem rejectOneItem {u : Nat} (item : RejItem u) (skippedItems : List (RejItem u))
    {b : Int} {lrRest : List Bool} {P : RConfig → Prop}
    (hk : REv (RKL .ScopeV b lrRest
      (cells (item.pairs ++ rejItemsPairs skippedItems ++ [.pU] ++ numPairs (.fin u)) ++ [false, true])) P) :
    REv (RKL .ScopeV (b + 2 * ↑item.pairs.length) (rc item.pairs ++ lrRest)
      (cells (rejItemsPairs skippedItems ++ [.pU] ++ numPairs (.fin u)) ++ [false, true])) P := by
  cases item with
  | closedSib t =>
    have hpairs : (RejItem.closedSib t : RejItem u).pairs = fullPairsP t := rfl
    rw [hpairs] at hk ⊢
    have hk' : REv (RKL .ScopeV b lrRest
        (cells (fullPairsP t) ++ (cells (rejItemsPairs skippedItems ++ [.pU] ++ numPairs (.fin u)) ++ [false, true]))) P := by
      simpa only [cells_append, List.append_assoc] using hk
    exact rev_of_pos (scopeSkipFullP t b lrRest
      (cells (rejItemsPairs skippedItems ++ [.pU] ++ numPairs (.fin u)) ++ [false, true]) hk')
  | openOmega =>
    have hpairs : (RejItem.openOmega : RejItem u).pairs = [.pU] := rfl
    have hlen : b + 2 * ↑([Pr.pU] : List Pr).length = b + 2 := by simp
    have hrc : rc ([Pr.pU] : List Pr) = [true, true] := rfl
    rw [hpairs] at hk ⊢
    rw [hlen, hrc]
    exact rejectOpenOmega skippedItems b lrRest hk
  | openGe w0 hw0 =>
    have hpairs : (RejItem.openGe w0 hw0).pairs = [.pU] ++ numPairs (.fin w0) := rfl
    rw [hpairs] at hk ⊢
    exact rejectOpenGe hw0 skippedItems b lrRest hk

private theorem list_snoc_ind {α : Type _} {motive : List α → Prop}
    (nil : motive [])
    (snoc : ∀ l x, motive l → motive (l ++ [x])) :
    ∀ l, motive l := by
  intro l
  have h : ∀ n (l : List α), l.length = n → motive l := by
    intro n
    induction n with
    | zero =>
      intro l hl
      cases l with
      | nil => exact nil
      | cons => simp at hl
    | succ k ih =>
      intro l hl
      cases hrev : l.reverse with
      | nil => simp_all
      | cons x xs =>
        have hl_eq : l = xs.reverse ++ [x] := by
          have := congrArg List.reverse hrev
          simpa [List.reverse_reverse, List.reverse_cons] using this
        rw [hl_eq]
        exact snoc xs.reverse x (ih xs.reverse (by
          have hlen := congrArg List.length hl_eq
          simp only [List.length_append, List.length_singleton, hl] at hlen
          omega))
  exact h l.length l rfl

/-- Reject an entire `remItems : List (RejItem u)` from right to left,
    accumulating them in front of `skippedItems` on `r`. -/
private theorem rejectItems {u : Nat}
    (remItems : List (RejItem u)) :
    (skippedItems : List (RejItem u)) →
    (b : Int) → (lrRest : List Bool) → {P : RConfig → Prop} →
    REv (RKL .ScopeV b lrRest
      (cells (rejItemsPairs (remItems ++ skippedItems) ++ [.pU] ++ numPairs (.fin u)) ++ [false, true])) P →
    REv (RKL .ScopeV (b + 2 * ↑(rejItemsPairs remItems).length)
      (rc (rejItemsPairs remItems) ++ lrRest)
      (cells (rejItemsPairs skippedItems ++ [.pU] ++ numPairs (.fin u)) ++ [false, true])) P := by
  refine list_snoc_ind (motive := fun remItems =>
    ∀ (skippedItems : List (RejItem u)) (b : Int) (lrRest : List Bool) {P : RConfig → Prop},
      REv (RKL .ScopeV b lrRest
        (cells (rejItemsPairs (remItems ++ skippedItems) ++ [.pU] ++ numPairs (.fin u)) ++ [false, true])) P →
      REv (RKL .ScopeV (b + 2 * ↑(rejItemsPairs remItems).length)
        (rc (rejItemsPairs remItems) ++ lrRest)
        (cells (rejItemsPairs skippedItems ++ [.pU] ++ numPairs (.fin u)) ++ [false, true])) P)
    ?_ ?_ remItems
  · intro skippedItems b lrRest P hk
    simpa [rejItemsPairs] using hk
  · intro init item ih skippedItems b lrRest P hk
    rw [rejItemsPairs_append, rc_append, List.append_assoc]
    have hitem : rejItemsPairs [item] = item.pairs := by simp [rejItemsPairs]
    rw [hitem]
    have hb : b + 2 * ↑(rejItemsPairs init ++ item.pairs).length =
        (b + 2 * ↑(rejItemsPairs init).length) + 2 * ↑item.pairs.length := by
      rw [List.length_append]; omega
    rw [hb]
    refine rejectOneItem item skippedItems ?_
    have hk' : REv (RKL .ScopeV b lrRest
        (cells (rejItemsPairs (init ++ (item :: skippedItems)) ++ [.pU] ++ numPairs (.fin u)) ++ [false, true])) P := by
      simpa [List.append_assoc] using hk
    have hih := ih (item :: skippedItems) b lrRest hk'
    simpa [rejItemsPairs, List.append_assoc] using hih

/-! ## 6. Stage 3: Donor Acceptance (`acceptDonor`) -/

/-- Final `.pU` emission via `Out1` after `v + 1` echoes succeed, followed by `PeekOneV` /
    `OneZeroNextT` / `PastHFrontier0` / `RepayAcceptedHT` / `RecoverHFinalV` and `recoverHBackLoop`
    across `2 * (u - v)` `.pN`s, settling at `RKL .RecoverHFinalV` (both `bare` and `nonbare`!). -/
private theorem acceptFinalEmit {u v : Nat} (hvu : v ≤ u) {midTail : List Pr}
    (hmid : AllNU midTail) (b : Int) (lrTail : List Bool) {P : RConfig → Prop}
    (hk : REv (RKL .RecoverHFinalV (b + 2 + 2 * ↑midTail.length)
      (rc midTail ++ (true :: false :: false :: lrTail))
      (cells (numPairs (.fin u)) ++ [false, true])) P) :
    REv (RKR .EnterE b (false :: lrTail)
      (true :: true :: (cells midTail ++ cells (List.replicate (2 * (u - v)) .pN) ++
        [false, false] ++ cells (List.replicate (2 * v + 1) .pN) ++ [false, true, false]))) P := by
  -- EnterE(1) -> ENumericV(1) -> SkipBareT(1) -> BeforeU2V(0) -> Src(1) -> SrcV(1) -> Out1
  refine evRR rfl <| evRL rfl <| evLL rfl <| evLR rfl <| evRR rfl <| evRR rfl ?_
  have hbOut1 : b + 1 - 1 + 1 + 1 = b + 2 := by omega
  rw [hbOut1]
  let W := midTail ++ List.replicate (2 * (u - v)) .pN
  have hWNU : AllNU W := AllNU_append hmid (AllNU_replicate_pN (2 * (u - v)))
  have hcellsW : cells midTail ++ cells (List.replicate (2 * (u - v)) .pN) ++ [false, false] ++
      cells (List.replicate (2 * v + 1) .pN) ++ [false, true, false] =
      cells W ++ (false :: false :: true :: false :: (cells (List.replicate (2 * v) .pN) ++ [false, true, false])) := by
    have hrep : List.replicate (2 * v + 1) Pr.pN = .pN :: List.replicate (2 * v) .pN := by
      rw [List.replicate_succ]
    simp [W, hrep, cells_append, cells_cons, fb, sb, List.append_assoc]
  rw [hcellsW]
  refine scanPairsR .Out1 .Out1step0 hWNU (b + 2) (true :: false :: false :: lrTail)
    (false :: false :: true :: false :: (cells (List.replicate (2 * v) .pN) ++ [false, true, false])) ?_
  -- Out1(0) -> PeekOneV(0) -> OneZeroNextT(1) -> PastHFrontier0(1) -> RepayAcceptedHT(0) -> RecoverHFinalV
  refine evRR rfl <| evRR rfl <| evRL rfl <| evLL rfl <| evLL rfl ?_
  have hbRec : b + 2 + 2 * ↑W.length + 1 + 1 - 1 - 1 =
      (b + 2 + 2 * ↑midTail.length) + 2 * ↑(2 * (u - v)) := by
    have hlen : W.length = midTail.length + 2 * (u - v) := by simp [W, List.length_append]
    omega
  have hrcW : rc W ++ (true :: false :: false :: lrTail) =
      rc (List.replicate (2 * (u - v)) .pN) ++ (rc midTail ++ (true :: false :: false :: lrTail)) := by
    simp [W, rc_append, List.append_assoc]
  rw [hbRec, hrcW]
  refine recoverHBackLoop (2 * (u - v)) ((b + 2 + 2 * ↑midTail.length) + 2 * ↑(2 * (u - v)))
    (rc midTail ++ (true :: false :: false :: lrTail))
    (true :: false :: (true :: false :: (cells (List.replicate (2 * v) .pN) ++ [false, true, false]))) ?_
  have hbDone : (b + 2 + 2 * ↑midTail.length) + 2 * ↑(2 * (u - v)) - 2 * ↑(2 * (u - v)) =
      b + 2 + 2 * ↑midTail.length := by omega
  have hrDone : cells (List.replicate (2 * (u - v)) .pN) ++
      (true :: false :: (true :: false :: (cells (List.replicate (2 * v) .pN) ++ [false, true, false]))) =
      (cells (numPairs (.fin u)) ++ [false, true]) ++ [false] := by
    have hsplit : numPairs (.fin u) =
        List.replicate (2 * (u - v)) .pN ++ [.pN, .pN] ++ List.replicate (2 * v) .pN := by
      have hlen : 2 * (u + 1) = 2 * (u - v) + 2 + 2 * v := by omega
      rw [numPairs, hlen, ← replicate_add_eq, ← replicate_add_eq]; rfl
    simp [hsplit, cells_append, cells_cons, fb, sb, List.append_assoc]
  rw [hbDone, hrDone, RKL_padR]
  exact hk

private theorem acceptDonor {u v p : Nat} (hvu : v ≤ u) {o : Int}
    {outerPref : List Pr} (items : List (RejItem u)) :
    let donorHdr := outerPref ++ ([.pU] ++ numPairs (.fin v))
    let dp := rejItemsPairs items
    let bankLR := [false, false] ++ rc (List.replicate p .pN)
    REv
      (RKL .ScopeV (o + 2 * ↑donorHdr.length) (rc donorHdr ++ bankLR)
        (cells (dp ++ [.pU] ++ numPairs (.fin u)) ++ [false, true]))
      (PosCompareHandoff u v outerPref dp p o) := by
  intro donorHdr dp bankLR
  have hlenHdr : o + 2 * ↑donorHdr.length = (o + 2 * ↑outerPref.length + 2) + 2 * ↑(numPairs (.fin v)).length := by
    simp [donorHdr, List.length_append]; omega
  have hrcHdr : rc donorHdr ++ bankLR =
      rc (numPairs (.fin v)) ++ ([true, true] ++ (rc outerPref ++ bankLR)) := by
    have hrcU : rc ([Pr.pU] : List Pr) = [true, true] := rfl
    rw [show donorHdr = outerPref ++ ([Pr.pU] ++ numPairs (.fin v)) from rfl, rc_append, rc_append, hrcU]
    simp [List.append_assoc]
  rw [hlenHdr, hrcHdr]
  refine scopeSkipNum (.fin v) (o + 2 * ↑outerPref.length + 2) ([true, true] ++ (rc outerPref ++ bankLR))
    (cells (dp ++ [.pU] ++ numPairs (.fin u)) ++ [false, true]) ?_
  dsimp only [List.cons_append, List.nil_append]
  let W := numPairs (.fin v) ++ dp ++ [.pU] ++ numPairs (.fin u)
  have hdpNU : AllNU dp := AllNU_rejItemsPairs items
  have hWNU : AllNU W :=
    AllNU_append (AllNU_append (AllNU_append (AllNU_numPairs (.fin v)) hdpNU) AllNU_singleton_pU)
      (AllNU_numPairs (.fin u))
  have hW_eq : cells (numPairs (.fin v)) ++ (cells (dp ++ [.pU] ++ numPairs (.fin u)) ++ [false, true]) =
      cells W ++ [false, true] := by
    simp [W, cells_append, List.append_assoc]
  rw [hW_eq]
  refine scopeOpenAndReturn hWNU (o + 2 * ↑outerPref.length) (rc outerPref ++ bankLR) ?_
  have hWsplit : cells W ++ [false, true, false] =
      cells (List.replicate (2 * (v + 1)) .pN ++ []) ++ cells dp ++ [true, true] ++
        cells (numPairs (.fin u)) ++ [false, true, false] := by
    have hnv : numPairs (.fin v) = List.replicate (2 * (v + 1)) .pN := rfl
    simp [W, hnv, cells_append, cells_cons, fb, sb, List.append_assoc]
  rw [hWsplit]
  refine echoPrefix hvu (remTail := []) trivial hdpNU (o + 2 * ↑outerPref.length + 2)
    (true :: true :: (rc outerPref ++ bankLR)) ?_
  have hbDonor : o + 2 * ↑outerPref.length + 2 + 4 * ↑(v + 1) = o + 2 * ↑donorHdr.length := by
    simp [donorHdr, numPairs, List.length_append]; omega
  have hrcDonor : rc (List.replicate (2 * (v + 1)) .pN) ++ (true :: true :: (rc outerPref ++ bankLR)) =
      rc donorHdr ++ bankLR := by
    have hnv : List.replicate (2 * (v + 1)) Pr.pN = numPairs (.fin v) := rfl
    rw [hnv]
    exact hrcHdr.symm
  rw [hbDonor, hrcDonor]
  dsimp only [cells_nil, List.nil_append]
  let lrTail := true :: rc (List.replicate (2 * v + 1) Pr.pN) ++ ([true, true] ++ (rc outerPref ++ bankLR))
  have hrcDonorTail : false :: lrTail = rc donorHdr ++ bankLR := by
    have h2 : 2 * (v + 1) = (2 * v + 1) + 1 := by omega
    rw [hrcHdr, numPairs, h2, rc_replicate_snoc]; rfl
  rw [← hrcDonorTail]
  cases items with
  | nil =>
    have hdpNil : dp = [] := rfl
    rw [hdpNil]
    dsimp only [cells_nil, List.nil_append]
    refine acceptFinalEmit hvu (midTail := []) trivial (o + 2 * ↑donorHdr.length) lrTail ?_
    rw [hrcDonorTail]
    have hbNil : o + 2 * ↑donorHdr.length + 2 + 2 * ↑([] : List Pr).length =
        o + 2 * ↑donorHdr.length + 2 := by simp
    have hrcNil : rc ([] : List Pr) ++ (true :: false :: (rc donorHdr ++ bankLR)) =
        true :: false :: (rc donorHdr ++ bankLR) := rfl
    rw [hbNil, hrcNil]
    refine rev_done ?_
    unfold PosCompareHandoff
    rfl
  | cons item rest =>
    obtain ⟨dpRest, hdpCons, hdpRestNU⟩ := rejItemsPairs_cons_pU item rest
    have hdpEq : dp = .pU :: dpRest := hdpCons
    rw [hdpEq]
    have hmidCells : cells (.pU :: dpRest) ++ [true, true] ++
        cells (List.replicate (2 * (u - v)) .pN) ++ [false, false] ++
        cells (List.replicate (2 * v + 1) .pN) ++ [false, true, false] =
        true :: true :: (cells (dpRest ++ [.pU]) ++ cells (List.replicate (2 * (u - v)) .pN) ++
          [false, false] ++ cells (List.replicate (2 * v + 1) .pN) ++ [false, true, false]) := by
      simp [cells_append, cells_cons, fb, sb, List.append_assoc]
    rw [hmidCells]
    refine acceptFinalEmit hvu (AllNU_append hdpRestNU AllNU_singleton_pU)
      (o + 2 * ↑donorHdr.length) lrTail ?_
    rw [hrcDonorTail]
    have hbHandoff : o + 2 * ↑donorHdr.length + 2 + 2 * ↑(dpRest ++ [Pr.pU]).length =
        o + 2 * ↑(donorHdr.length + (Pr.pU :: dpRest).length) + 2 := by
      simp [List.length_append]; omega
    have hrcHandoff : rc (dpRest ++ [.pU]) ++ (true :: false :: (rc donorHdr ++ bankLR)) =
        true :: true :: (rc dpRest ++ (true :: false :: (rc donorHdr ++ bankLR))) := by
      rw [rc_snoc]; rfl
    rw [hbHandoff, hrcHandoff]
    refine rev_done ?_
    unfold PosCompareHandoff
    rfl

/-! ## 7. Main Phase Theorem (`positive_compare_phase`) -/

theorem positive_compare_phase {cfg : RConfig} {a : OT} {u p : Nat} {o : Int}
    (_hp : p % 2 = 0)
    (hnorm : NormalCheckpoint cfg a p o)
    (hdom : otDom a = .fan2)
    (hlbl : rightmostLeafOT a = some (.fin (u + 1))) :
    ∃ (n : Nat) (rc' : RConfig) (v : Nat) (outerPref : List Pr) (items : List (RejItem u)),
      0 < n ∧
      RStepsNoMark n cfg rc' ∧
      v ≤ u ∧
      AllNU outerPref ∧
      PosCompareHandoff u v outerPref (rejItemsPairs items) p o rc' ∧
      ((items = [] ∧ InternalZeroSpec (stepConstOT a) (outerPref ++ ([.pU] ++ numPairs (.fin v))) (.fin u) []) ∨
       (items ≠ [] ∧ ∃ k : Nat,
        outerPref ++ ([.pU] ++ numPairs (.fin v)) ++ rejItemsPairs items ++
          ([.pU] ++ numPairs (.fin u)) ++ rejItemsPairs items =
        contourPairs (stepConstOT a) ++ jTags k)) := by
  obtain ⟨_, outerPref, v, items, hvu, houterNU, hcp, hbranch⟩ := hydra_pos_decomp hdom hlbl
  let donorHdr := outerPref ++ ([.pU] ++ numPairs (.fin v))
  let dp := rejItemsPairs items
  let L := donorHdr ++ dp
  have hcpL : contourPairs a = L ++ [.pU] ++ numPairs (.fin (u + 1)) := by
    simpa [L, donorHdr, dp, List.append_assoc] using hcp
  have htail : REvPos cfg (fun rcMid =>
      rcMid = RKL .ScopeV (o + 2 * ↑L.length) (rc L ++ ([false, false] ++ rc (List.replicate p .pN)))
        (cells ([.pU] ++ numPairs (.fin u)) ++ [false, true])) :=
    posTailReduce hnorm hlbl hcpL
  have hfull : REvPos cfg (PosCompareHandoff u v outerPref dp p o) := by
    refine revPos_bind_left htail ?_
    intro rcMid hrcMid
    rw [hrcMid]
    have hLlen : o + 2 * ↑L.length = o + 2 * ↑donorHdr.length + 2 * ↑dp.length := by
      simp [L, List.length_append]; omega
    have hLrc : rc L ++ ([false, false] ++ rc (List.replicate p .pN)) =
        rc dp ++ (rc donorHdr ++ ([false, false] ++ rc (List.replicate p .pN))) := by
      simp [L, rc_append, List.append_assoc]
    rw [hLlen, hLrc]
    have hrej := rejectItems items [] (o + 2 * ↑donorHdr.length)
      (rc donorHdr ++ ([false, false] ++ rc (List.replicate p .pN)))
      (P := PosCompareHandoff u v outerPref dp p o)
    simp only [List.append_nil, rejItemsPairs] at hrej
    apply hrej
    exact acceptDonor hvu items
  rcases hfull with ⟨n, rc', hn, hsteps, hhandoff⟩
  exact ⟨n, rc', v, outerPref, items, hn, hsteps, hvu, houterNU, hhandoff, hbranch⟩

end BuchholzBeeper.Machine59
