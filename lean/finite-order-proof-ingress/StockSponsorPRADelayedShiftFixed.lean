import StockSponsorPRADelayedShiftMode

/-!
**Search terms** · closed expression | arbitrary binder level | liftSlot fixed
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair)
open Aperture.PRA
open Aperture.PRA.StockWordFields (push_model tail_model)
open Aperture.PRA.StockPairRaw (cons_eta)
open StockD4CodeHeader (frame instr plan mk okPR and_eval eq_eval)
open StockD4CodeBasic (header sel f p)
open StockD4CodeSigned (vals fields sel_eval)
open StockD4CodeMux (mux chosen select)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawPaint (paintPR)
open StockIndexedUnifiedPRRawRoles (big)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]


open StockD4CodeHeader (instr_mk frame_mk plan_mk)
open StockD4CompanionInvariant (wanted previous)
open StockD4LeafInfer (tagWord firstArg)
open StockSponsor.Static.Occurrence (target inferAt)

namespace ShiftMode
open Static (Rep Branch dispatch readTag)
open Static.Identity (Data eqCase apCase negCase andCase allCase trivialCase)
open Aperture.Code (left right)
set_option maxHeartbeats 700000
open RichGentzen (E Tree Br Line)
open Static (Task Clause)
variable {X : Type} {u : X → Nat}

set_option linter.unusedSimpArgs false
open Static.Identity (atom)
open StockIndexedUnifiedPRTable (priorPR tablePR appendPR)
open Numeric (Safe)

-- Closing.fixed uses the same induction for a nonzero replacement mode.
theorem bound_index (L i d : M) (h : i <ₚ d) :
    at3 Static.replacement L i d = node1M 1 i := by
  let g := push L (push i (push d Fin.elim0))
  have g1 : g 1 = i := rfl
  have g2 : g 2 = d := rfl
  change eval Static.replacement g = _
  unfold Static.replacement
  rw [ltIfTrue _ _ _ _ _ (by rw [Equations.proj,Equations.proj,g2,g1]; exact h)]
  unfold StockIndexedUnifiedPRArithmetic.unary
  simp only [push_model,StockWordFields.const_model,Equations.proj,Equations.zero,g1]
  rfl

theorem fixed {e d : M} (h : Numeric.Safe d e) (L : M) : renameWord L d e = e := by
  let good := fun key : M => Numeric.Safe (G key) (F key) → renameWord L (G key) (F key) = F key
  have all : ∀ key, good key := by
    apply strongQF
    · unfold good Numeric.Safe renameWord wfEM closedEM F G pairN tri
      pra_matrix
    intro key ih
    unfold good at *
    rintro ⟨hw,hcl⟩
    let w := F key; let dep := G key
    have hkey : key = pairN w dep := (StockPairRaw.pair_eta key).symm
    change wfEM w = O at hw; change closedEM w dep = O at hcl
    change renameWord L dep w = w
    rw [wfEM_rec] at hw; rw [closedEM_rec] at hcl; rw [renameWord_rec]
    by_cases c0 : fieldM w 0 = lit 0
    · rw [c0]; simp [lit_eq_iff]
    rw [ite_eq_right c0] at hw
    by_cases c1 : fieldM w 0 = lit 1
    · rw [ite_eq_left c1] at hw hcl ⊢
      have hlt : fieldM w 1 <ₚ dep := ite_one_iff.mp hcl
      rw [bound_index _ _ _ hlt,← ite_one_iff.mp hw]
    rw [ite_eq_right c1] at hw hcl ⊢
    by_cases c2 : fieldM w 0 = lit 2
    · rw [c2]; simp [lit_eq_iff]
    rw [ite_eq_right c2] at hw
    have hsub : ∀ (k : Nat), 2 ≤ k → fieldM w 0 = lit k →
        (wfEM (fieldM w 1) = O → closedEM (fieldM w 1) dep = O → renameWord L dep (fieldM w 1) = fieldM w 1) ∧
        (wfEM (fieldM w 2) = O → closedEM (fieldM w 2) dep = O → renameWord L dep (fieldM w 2) = fieldM w 2) ∧
        (wfEM (fieldM w 2) = O → closedEM (fieldM w 2) (S dep) = O → renameWord L (S dep) (fieldM w 2) = fieldM w 2) := by
      intro k hk htk
      have ⟨hs1, hs2⟩ := fieldM_slack_M (w := w) (by rw [htk]; exact Template.lit_le hk)
      have hlt1 : pairN (fieldM w 1) dep <ₚ key := by
        rw [hkey]; have h := combinedKey_M (d := dep) (e := Z) hs1 (leZ O); rwa [addZ] at h
      have hlt2 : pairN (fieldM w 2) dep <ₚ key := by
        rw [hkey]; have h := combinedKey_M (d := dep) (e := Z) hs2 (leZ O); rwa [addZ] at h
      have hlt2s : pairN (fieldM w 2) (S dep) <ₚ key := by
        rw [hkey]; have h := combinedKey_M (d := dep) (e := O) hs2 (leR O); rwa [O, addS, addZ] at h
      refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
      · have r := (ih _ hlt1); rw [fstPair, sndPair] at r; exact r ⟨a, b⟩
      · have r := (ih _ hlt2); rw [fstPair, sndPair] at r; exact r ⟨a, b⟩
      · have r := (ih _ hlt2s); rw [fstPair, sndPair] at r; exact r ⟨a, b⟩
    by_cases c3 : fieldM w 0 = lit 3
    · rw [ite_eq_left c3] at hw hcl ⊢
      obtain ⟨he, h1⟩ := ite_one_iff.mp hw
      rw [(hsub 3 (by decide) c3).1 h1 hcl, ← ite_one_iff.mp he]
    rw [ite_eq_right c3] at hw hcl ⊢
    by_cases c4 : fieldM w 0 = lit 4
    · rw [ite_eq_left c4] at hw hcl ⊢
      obtain ⟨he, h12⟩ := ite_one_iff.mp hw; obtain ⟨h1, h2⟩ := ite_one_iff.mp h12
      obtain ⟨hc1, hc2⟩ := ite_one_iff.mp hcl
      rw [(hsub 4 (by decide) c4).1 h1 hc1, (hsub 4 (by decide) c4).2.1 h2 hc2, ← ite_one_iff.mp he]
    rw [ite_eq_right c4] at hw hcl ⊢
    by_cases c5 : fieldM w 0 = lit 5
    · rw [ite_eq_left c5] at hw hcl ⊢
      obtain ⟨he, h12⟩ := ite_one_iff.mp hw; obtain ⟨h1, h2⟩ := ite_one_iff.mp h12
      obtain ⟨hc1, hc2⟩ := ite_one_iff.mp hcl
      rw [(hsub 5 (by decide) c5).1 h1 hc1, (hsub 5 (by decide) c5).2.1 h2 hc2, ← ite_one_iff.mp he]
    rw [ite_eq_right c5] at hw hcl ⊢
    by_cases c6 : fieldM w 0 = lit 6
    · rw [ite_eq_left c6] at hw hcl ⊢
      obtain ⟨he, h2⟩ := ite_one_iff.mp hw
      rw [(hsub 6 (by decide) c6).2.2 h2 hcl, ← ite_one_iff.mp he]
    rw [ite_eq_right c6] at hw hcl ⊢
    by_cases c7 : fieldM w 0 = lit 7
    · rw [c7]; simp [lit_eq_iff]
    rw [ite_eq_right c7] at hw
    by_cases c8 : fieldM w 0 = lit 8
    · rw [ite_eq_left c8] at hw hcl ⊢
      obtain ⟨he, h12⟩ := ite_one_iff.mp hw; obtain ⟨h1, h2⟩ := ite_one_iff.mp h12
      obtain ⟨hc1, hc2⟩ := ite_one_iff.mp hcl
      rw [(hsub 8 (by decide) c8).1 h1 hc1, (hsub 8 (by decide) c8).2.1 h2 hc2, ← ite_one_iff.mp he]
    rw [ite_eq_right c8] at hw hcl ⊢
    by_cases c9 : fieldM w 0 = lit 9
    · rw [ite_eq_left c9] at hw hcl ⊢
      obtain ⟨he, h12⟩ := ite_one_iff.mp hw; obtain ⟨h1, h2⟩ := ite_one_iff.mp h12
      obtain ⟨hc1, hc2⟩ := ite_one_iff.mp hcl
      rw [(hsub 9 (by decide) c9).1 h1 hc1, (hsub 9 (by decide) c9).2.1 h2 hc2, ← ite_one_iff.mp he]
    rw [ite_eq_right c9] at hw hcl ⊢
    by_cases c10 : fieldM w 0 = lit 10
    · rw [ite_eq_left c10] at hw hcl ⊢
      obtain ⟨he, h1⟩ := ite_one_iff.mp hw
      rw [(hsub 10 (by decide) c10).1 h1 hcl, ← ite_one_iff.mp he]
    rw [ite_eq_right c10] at hw hcl ⊢
    by_cases c11 : fieldM w 0 = lit 11
    · rw [ite_eq_left c11] at hw hcl ⊢
      obtain ⟨he, h12⟩ := ite_one_iff.mp hw; obtain ⟨h1, h2⟩ := ite_one_iff.mp h12
      obtain ⟨hc1, hc2⟩ := ite_one_iff.mp hcl
      rw [(hsub 11 (by decide) c11).1 h1 hc1, (hsub 11 (by decide) c11).2.1 h2 hc2, ← ite_one_iff.mp he]
    rw [ite_eq_right c11] at hw hcl ⊢
    by_cases c12 : fieldM w 0 = lit 12
    · rw [ite_eq_left c12] at hw hcl ⊢
      obtain ⟨he, h2⟩ := ite_one_iff.mp hw
      rw [(hsub 12 (by decide) c12).2.2 h2 hcl, ← ite_one_iff.mp he]
    rw [ite_eq_right c12] at hw; exact False.elim (zeroNeOne hw)
  have r := all (pairN e d)
  unfold good at r
  rw [fstPair,sndPair] at r
  exact r h

theorem stable {e : M} (h : Numeric.Safe Z e) : Numeric.Stable e :=
  ⟨h,fixed h Z⟩

#print axioms stable
#print axioms fixed
end ShiftMode
end StockSponsor.PRA.Delayed
