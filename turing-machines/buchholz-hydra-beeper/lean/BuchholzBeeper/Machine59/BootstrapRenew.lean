import BuchholzBeeper.Machine59.Tape

/-!
# Bootstrap & Renewal Phase Proofs (`BootstrapRenew.lean`)

1. `renewPaintLoop`: `RenewPaintV` paints `k` stock `.pN` pairs to `.pU` pairs.
2. `renew_from_empty`: Full pre-mark paint (`nPre = 2 + 2 * p`), single mark step at
   `RenewTestT(0)`, and post-mark `Root0..Root5` + `tailNormalize` onto `seed (p + 1)`.
3. `boot_phase`: `initRConfig` satisfies `NormalCheckpoint initRConfig [] 0 2`, giving
   `AtCheckpoint rcMount (seed 1) 0`.
4. `renew_phase`: `AtCheckpoint rc [] p` yields `AtCheckpoint rcNext (seed (p + 1)) 0`.
-/

set_option autoImplicit false

namespace BuchholzBeeper.Machine59

open PALogic.Spec
open BuchholzOrdinals
open scoped BuchholzOrdinals.StrictCondBare

private theorem RKL_padL_rep (role : Role) (b : Int) (lr r : List Bool) (n : Nat) :
    RKL role b (lr ++ List.replicate n false) r = RKL role b lr r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [replicate_snoc, ← List.append_assoc, RKL_padL, ih]

private theorem renewPaintLoop {P : RConfig → Prop} :
    (k : Nat) → (b : Int) → (lr r : List Bool) →
    REv (RKL .RenewPaintV (b - 2 * ↑k) lr (cells (List.replicate k .pU) ++ r)) P →
    REv (RKL .RenewPaintV b (rc (List.replicate k .pN) ++ lr) r) P
  | 0, _, _, _, hk => by simpa using hk
  | k + 1, b, lr, r, hk => by
    rw [rc_replicate_snoc]
    change REv (RKL .RenewPaintV b (false :: true :: (rc (List.replicate k .pN) ++ lr)) r) P
    refine evLL rfl <| evLL rfl ?_
    have hb : b - 1 - 1 = b - 2 := by omega
    rw [hb]
    refine renewPaintLoop k (b - 2) lr (true :: true :: r) ?_
    have hb2 : b - 2 - 2 * ↑k = b - 2 * ↑(k + 1) := by omega
    have hcells : cells (List.replicate k .pU) ++ (true :: true :: r) =
        cells (List.replicate (k + 1) .pU) ++ r := by
      rw [replicate_snoc, cells_append, List.append_assoc]
      rfl
    rwa [hb2, hcells]

private theorem renew_from_empty_aux (p : Nat) (o : Int) {cfg : RConfig}
    (h : NormalCheckpoint cfg [] p o) :
    ∃ (nPre nPost : Nat) (rcMark rcNext : RConfig),
      0 < nPost ∧
      RStepsNoMark nPre cfg rcMark ∧
      rcMark.role = .RenewTestT ∧
      rcMark.tape rcMark.head = false ∧
      RStepsNoMark nPost
        { role := .Root0, head := rcMark.head - 1, tape := setTape rcMark.tape rcMark.head true }
        rcNext ∧
      NormalCheckpoint rcNext (seed (p + 1)) 0 (o - (2 * ↑p + 10)) := by
  rcases h with ⟨hrole, hhead, htape⟩
  have hcfg : cfg = RKL .TailFirstTag (o - 1) (false :: rc (List.replicate p .pN)) [false] := by
    cases cfg with
    | mk role head tape =>
      dsimp only at hrole hhead htape
      have hr : role = .TailFirstTag := hrole
      subst hr
      unfold RKL
      congr 1
      · rw [hhead]; dsimp only [contour, List.length_nil]; omega
      · rw [htape]; dsimp only [contour]
        rw [tapeOf_eq_zipperTape]
        have ho : o = (o - 1) + 1 := by omega
        conv => lhs; rw [ho]
        exact zipperTape_shift (o - 1) false (false :: rc (List.replicate p .pN)) []
  have hPreEv : REv cfg (fun rcMark =>
      rcMark = RKL .RenewTestT (o - 3 - 2 * ↑p) [false]
        (true :: (cells (List.replicate p .pU) ++ [false, false]))) := by
    rw [hcfg]
    refine evLL rfl ?_
    have hb1 : o - 1 - 1 = o - 2 := by omega
    rw [hb1]
    have hrc : rc (List.replicate p .pN) = rc (List.replicate p .pN) ++ [] := (List.append_nil _).symm
    rw [hrc]
    refine renewPaintLoop p (o - 2) [] [false, false] ?_
    have hpad : RKL .RenewPaintV (o - 2 - 2 * ↑p) [] (cells (List.replicate p .pU) ++ [false, false]) =
        RKL .RenewPaintV (o - 2 - 2 * ↑p) [false, false] (cells (List.replicate p .pU) ++ [false, false]) :=
      (RKL_padL_rep .RenewPaintV (o - 2 - 2 * ↑p) [] (cells (List.replicate p .pU) ++ [false, false]) 2).symm
    rw [hpad]
    refine evLL rfl ?_
    have hb2 : o - 2 - 2 * ↑p - 1 = o - 3 - 2 * ↑p := by omega
    rw [hb2]
    exact rev_done rfl
  obtain ⟨nPre, rcMark, hsPre, hMarkEq⟩ := hPreEv
  have hMarkRKR : rcMark =
      RKR .RenewTestT (o - 4 - 2 * ↑p) []
        (false :: true :: (cells (List.replicate p .pU) ++ [false, false])) := by
    rw [hMarkEq, RKL_cons]
    have hb : o - 3 - 2 * ↑p - 1 = o - 4 - 2 * ↑p := by omega
    rw [hb]
  have hMarkRole : rcMark.role = .RenewTestT := by rw [hMarkRKR]; rfl
  have hMarkBit : rcMark.tape rcMark.head = false := by
    rw [hMarkRKR]
    dsimp only [RKR]
    exact zipperTape_at_head _ _ _ _
  have hRootEq :
      ({ role := .Root0, head := rcMark.head - 1, tape := setTape rcMark.tape rcMark.head true } : RConfig) =
      RKL .Root0 (o - 4 - 2 * ↑p) [] (cells (List.replicate (p + 1) .pU)) := by
    rw [hMarkRKR]
    dsimp only [RKR]
    rw [zipperTape_write_head]
    have hcells : (true :: true :: (cells (List.replicate p .pU) ++ [false, false])) =
        cells (List.replicate (p + 1) .pU) ++ List.replicate 2 false := rfl
    change RKL .Root0 (o - 4 - 2 * ↑p) []
        (true :: true :: (cells (List.replicate p .pU) ++ [false, false])) =
      RKL .Root0 (o - 4 - 2 * ↑p) [] (cells (List.replicate (p + 1) .pU))
    rw [hcells, RKL_padR_rep]
  have hPostEv : REvPos
      ({ role := .Root0, head := rcMark.head - 1, tape := setTape rcMark.tape rcMark.head true } : RConfig)
      (fun rcNext => NormalCheckpoint rcNext (seed (p + 1)) 0 (o - (2 * ↑p + 10))) := by
    rw [hRootEq, ← RKL_padL_rep .Root0 (o - 4 - 2 * ↑p) [] (cells (List.replicate (p + 1) .pU)) 8]
    change REvPos (RKL .Root0 (o - 4 - 2 * ↑p)
      [false, false, false, false, false, false, false, false]
      (cells (List.replicate (p + 1) .pU))) _
    refine posLL rfl <| evLL rfl <| evLL rfl <| evLL rfl <| evLL rfl <| evLR rfl <| evRR rfl ?_
    have hbFin : o - 4 - 2 * ↑p - 1 - 1 - 1 - 1 - 1 + 1 =
        (o - (2 * ↑p + 10)) + 2 * ↑([Pr.pU].length) := by
      simp; omega
    have hrcFin : [true, true, false, false] =
        rc [.pU] ++ ([false, false] ++ rc (List.replicate 0 .pN)) := rfl
    have hcellsFin : true :: false :: true :: false :: cells (List.replicate (p + 1) .pU) =
        cells ([Pr.pN, Pr.pN] ++ List.replicate (p + 1) .pU) := rfl
    rw [hbFin, hrcFin, hcellsFin]
    refine rev_of_pos (tailNormalize (List.cons_ne_nil _ _) 0 0 (o - (2 * ↑p + 10))
      [.pU] ([.pN, .pN] ++ List.replicate (p + 1) .pU) ?_)
    have hsp : contourPairs [.D (.fin 0) (towerOmega (p + 1))] =
        [.pU, .pN, .pN] ++ List.replicate (p + 1) .pU :=
      contourPairs_seed (p + 1)
    rw [hsp, jTags, List.append_nil]
    rfl
  obtain ⟨nPost, rcNext, hnPost, hsPost, hNext⟩ := hPostEv
  exact ⟨nPre, nPost, rcMark, rcNext, hnPost, hsPre, hMarkRole, hMarkBit, hsPost, hNext⟩

theorem renew_from_empty (p : Nat) (o : Int) {rc : RConfig}
    (h : NormalCheckpoint rc [] p o) :
    ∃ (nPre nPost : Nat) (rcMark rcNext : RConfig),
      0 < nPost ∧
      RStepsNoMark nPre rc rcMark ∧
      rcMark.role = .RenewTestT ∧
      rcMark.tape rcMark.head = false ∧
      RStepsNoMark nPost
        { role := .Root0, head := rcMark.head - 1, tape := setTape rcMark.tape rcMark.head true }
        rcNext ∧
      NormalCheckpoint rcNext (seed (p + 1)) 0 (o - (2 * ↑p + 10)) :=
  renew_from_empty_aux p o h

theorem boot_phase :
    ∃ (nPre nPost : Nat) (rcMark rcMount : RConfig),
      0 < nPost ∧
      RStepsNoMark nPre initRConfig rcMark ∧
      rcMark.role = .RenewTestT ∧
      rcMark.tape rcMark.head = false ∧
      RStepsNoMark nPost
        { role := .Root0, head := rcMark.head - 1, tape := setTape rcMark.tape rcMark.head true }
        rcMount ∧
      AtCheckpoint rcMount (seed 1) 0 := by
  have hInit : NormalCheckpoint initRConfig [] 0 2 :=
    ⟨rfl, rfl, initRConfig_tape_eq⟩
  obtain ⟨nPre, nPost, rcMark, rcMount, hnPost, hsPre, hRole, hBit, hsPost, hNorm⟩ :=
    renew_from_empty 0 2 hInit
  exact ⟨nPre, nPost, rcMark, rcMount, hnPost, hsPre, hRole, hBit, hsPost,
    ⟨rfl, _, .inl hNorm⟩⟩

theorem renew_phase {rc : RConfig} {p : Nat}
    (h : AtCheckpoint rc [] p) :
    ∃ (nPre nPost : Nat) (rcMark rcNext : RConfig),
      0 < nPost ∧
      RStepsNoMark nPre rc rcMark ∧
      rcMark.role = .RenewTestT ∧
      rcMark.tape rcMark.head = false ∧
      RStepsNoMark nPost
        { role := .Root0, head := rcMark.head - 1, tape := setTape rcMark.tape rcMark.head true }
        rcNext ∧
      AtCheckpoint rcNext (seed (p + 1)) 0 := by
  obtain ⟨_, o, hNorm⟩ := atCheckpoint_nil_iff.mp h
  obtain ⟨nPre, nPost, rcMark, rcNext, hnPost, hsPre, hRole, hBit, hsPost, hNext⟩ :=
    renew_from_empty p o hNorm
  exact ⟨nPre, nPost, rcMark, rcNext, hnPost, hsPre, hRole, hBit, hsPost,
    ⟨rfl, _, .inl hNext⟩⟩

end BuchholzBeeper.Machine59
