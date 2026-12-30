import StockSponsorPRAStaticMachine
import StockSponsorPRAILine
import StockSponsorPRASeats
import StockSponsorProviderPR
import StockSponsorWitnessPR

/-!
**Search terms** · arbitrary PRA model | plugM_rec | closedEPR | roofM | brRoofPR |
paintEM_plug | paintEM_extend_fresh | paintLinePR | iLineSlotsM_paintLineM |
treeCheckPR | checked Tree constructor library | checked Line constructor library |
frozen provider contracts make0..make5

Establishes the shared arbitrary-PRA-model expression, painting, freshness, and
proof-tree checking library for all source-compiler rules and theory providers:
1. Exact recursive unfolding `plugM_rec` of `StockIndexedUnifiedPRRawPlug.plugPR`
   in every PRA model `[Ops M] [Model M]` via `triGap_M`, `fieldM_slack_M`, and `combinedKey_M`.
2. PR closedness `closedEPR` (`closedEM e d = O` iff every `.slot i` in `e` has `i <ₚ d`),
   `roofM` / `brRoofPR`, and painting `paintEM` / `paintBrPR` / `paintLinePR`:
   - `paintEM_plug`: `closedRenM ρ = O → paintEM ρ (plugM t d a) = plugM (paintEM ρ t) d (paintEM ρ a)`
   - `paintEM_extend_fresh` / `paintBrM_extend_fresh`: extending `ρ` at a fresh nominal
     `n ≥ roofM a` (`n ≥ brRoofM F`) leaves `paintEM` (`paintBrM`) unchanged.
   - `iLineSlotsM_paintLineM`: `iLineSlotsM (paintLineM ρ d) = iLineSlotsM d` (slot-invariant under
     arbitrary runtime specialization) and `iLineCheckM_paintLineM`.
3. Genuine PR tree checker `treeCheckPR : PR 2` (`treeCheckM t F = O`) built over
   `StockSponsor.Static.tick` + `period 2`, verified via `close_rec_M` and `clause_unfold_M`.
4. Checked `Tree` constructor library (`treeCheck_bot` .. `treeCheck_betaF`) and checked
   `Line` / `ILine` constructor library so downstream providers compose checked constructors
   without unfolding `treeCheckPR`, tables, or pairing.
5. Exact frozen provider obligation statements on the actual PR compilers `Provider.make0..make5`.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pred chooseZero add sub eqIf ltIf pair first second hd tl
  left right constant consCode iterate)
open Aperture.PRA
open Aperture.PRA.StockPairRaw (cons_eta head_zero tail_zero)
open Aperture.PRA.StockWordFields (push_model const_model tail_model head_model)
open Aperture.PRA.StockRawAppend (value_model app appPR app_exact app_zero app_cons)
open StockIndexedUnifiedPRScaffold (tailPR valuePR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRRawRoles (lenPR big)
open StockIndexedUnifiedPRTable (priorPR tablePR appendPR)
open StockIndexedUnifiedPRTableAt (three tableAt appendAt)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawPlug (plugStep plugPR)
open StockIndexedUnifiedPRRawPaint (lookupStep lookupPR paintStep paintPR)
open StockIndexedUnifiedPRRawPaintRows (mapVec roofStep roofPR)
open StockSponsor.Static (tick period)

attribute [local instance] Classical.propDecidable

variable {M : Type} [Ops M] [Model M]

local macro "peel_tag" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| repeat first
    | rw [ite_eq_left (rfl : (lit _ : _) = lit _)] $(loc)?
    | rw [ite_eq_right (lit_ne (by decide))] $(loc)?)

/-! ### `maxM` (`StockIndexedUnifiedPRRawRoles.big`) in arbitrary PRA models -/

def maxM (a b : M) : M := Aperture.PRA.cond (a ⊖ₚ b) b a

theorem bigE {k : Nat} (a b : PR k) (v : Fin k → M) :
    eval (big a b) v = maxM (eval a v) (eval b v) := by
  unfold big maxM; rw [chooseE, subE]

theorem maxM_of_le {a b : M} (h : a ≤ₚ b) : maxM a b = b := by
  unfold maxM; rw [h, condZ]

theorem maxM_of_gt {a b : M} (h : b <ₚ a) : maxM a b = a := by
  unfold maxM
  have hne : a ⊖ₚ b ≠ Z := fun hz => lt_not_le h hz
  rw [condNZ hne]

theorem le_maxM_left (a b : M) : a ≤ₚ maxM a b := by
  rcases leOrLt a b with h | h
  · rw [maxM_of_le h]; exact h
  · rw [maxM_of_gt h]; exact leR a

theorem le_maxM_right (a b : M) : b ≤ₚ maxM a b := by
  rcases leOrLt a b with h | h
  · rw [maxM_of_le h]; exact leR b
  · rw [maxM_of_gt h]; exact leTrans (leStep b) h

theorem maxM_le_iff {a b c : M} : maxM a b ≤ₚ c ↔ a ≤ₚ c ∧ b ≤ₚ c := by
  constructor
  · intro h; exact ⟨leTrans (le_maxM_left a b) h, leTrans (le_maxM_right a b) h⟩
  · rintro ⟨ha, hb⟩
    rcases leOrLt a b with h | h
    · rwa [maxM_of_le h]
    · rwa [maxM_of_gt h]

/-! ### `triGap_M`, `fieldM_slack_M`, `combinedKey_M`, and exact `plugM_rec` -/

private theorem tail_lt_of_ne_zero {x : M} (hx : x ≠ Z) : Aperture.PRA.tail x <ₚ x := by
  have h := consGrows (Aperture.PRA.head x) (Aperture.PRA.tail x)
  rwa [cons_eta x hx] at h

private theorem sub_le_self_M (a b : M) : a ⊖ₚ b ≤ₚ a := by
  refine Model.induction (fun x => a ⊖ₚ x ≤ₚ a) (by unfold LEq; pra_matrix) ?_ ?_ b
  · rw [subZ]; exact leR a
  · intro x ih
    rw [subS]
    by_cases hz : a ⊖ₚ x = Z
    · rw [hz, predZ]; exact leZ a
    · exact leTrans (leStep _) (by rwa [pos hz])

theorem triGap_M {a b : M} (hlt : a <ₚ b) : (tri a ⊕ₚ a) ⊕ₚ O ≤ₚ tri b := by
  revert hlt
  refine Model.induction (fun x => a <ₚ x → (tri a ⊕ₚ a) ⊕ₚ O ≤ₚ tri x)
    (by unfold LEq tri; pra_matrix) ?_ ?_ b
  · intro h; exact False.elim (lt_not_le h (leZ _))
  · intro x ih hSx
    rcases leOrLt a x with hax | hxa
    · by_cases heq : a = x
      · rw [← heq, triS, addAssoc, O, addS, addZ, addS]
        exact leR _
      · have hlt : a <ₚ x := by
          rcases leOrLt x a with h1 | h1
          · exact False.elim (heq (le_antisym_M hax h1))
          · exact h1
        rw [triS]
        exact leTrans (ih hlt) (leTrans (leParts _ _) (leStep _))
    · exfalso; exact lt_not_le hSx hxa

theorem combinedKey_M {a b d e : M} (hroom : S a <ₚ b) (hoff : e ≤ₚ O) :
    pairN a (d ⊕ₚ e) <ₚ pairN b d := by
  have h1 : a ⊕ₚ (d ⊕ₚ e) <ₚ b ⊕ₚ d := by
    have hsum : S (a ⊕ₚ (d ⊕ₚ e)) ≤ₚ S (a ⊕ₚ (d ⊕ₚ O)) :=
      leSucc (add_le_add_M (leR a) (add_le_add_M (leR d) hoff))
    have h2 : S (a ⊕ₚ (d ⊕ₚ O)) = S (S a) ⊕ₚ d := by
      rw [O, addS, addZ, addS, addSucc, addSucc]
    rw [h2] at hsum
    exact leTrans hsum (add_le_add_M hroom (leR d))
  have htg := triGap_M h1
  change S (tri (a ⊕ₚ (d ⊕ₚ e)) ⊕ₚ (d ⊕ₚ e)) ≤ₚ tri (b ⊕ₚ d) ⊕ₚ d
  have hle1 : S (tri (a ⊕ₚ (d ⊕ₚ e)) ⊕ₚ (d ⊕ₚ e)) ≤ₚ (tri (a ⊕ₚ (d ⊕ₚ e)) ⊕ₚ (a ⊕ₚ (d ⊕ₚ e))) ⊕ₚ O := by
    rw [O, addS, addZ]
    exact leSucc (add_le_add_M (leR _) (leParts' a (d ⊕ₚ e)))
  exact leTrans (leTrans hle1 htg) (leParts _ _)

theorem fieldM_slack_M {w : M} (ht : lit 2 ≤ₚ fieldM w 0) :
    S (fieldM w 1) <ₚ w ∧ S (fieldM w 2) <ₚ w := by
  have hnz : w ≠ Z := fun ez => by
    rw [ez, fieldM_Z] at ht
    rw [lit_succ 1] at ht
    exact lt_not_le ht (leZ _)
  have h4 : lit 4 ≤ₚ w := by
    have hhd : lit 2 ≤ₚ Aperture.PRA.head w := by
      rwa [show fieldM w 0 = Aperture.PRA.head w from by
        conv => lhs; rw [← cons_eta w hnz, fieldM_cons_zero]] at ht
    have hw : w = S (pairN (Aperture.PRA.head w) (Aperture.PRA.tail w)) := (cons_eta w hnz).symm
    rw [hw]
    have hp : tri (lit 2) ≤ₚ pairN (Aperture.PRA.head w) (Aperture.PRA.tail w) := by
      change tri (lit 2) ≤ₚ tri (Aperture.PRA.head w ⊕ₚ Aperture.PRA.tail w) ⊕ₚ Aperture.PRA.tail w
      have hmono : ∀ (x y : M), x ≤ₚ y → tri x ≤ₚ tri y := fun x y hxy => by
        rcases leOrLt y x with hyx | hlt
        · rw [le_antisym_M hxy hyx]; exact leR _
        · exact leTrans (leParts _ _) (leTrans (leParts _ _) (triGap_M hlt))
      exact leTrans (hmono _ _ (leTrans hhd (leParts _ _))) (leParts _ _)
    have ht2 : tri (lit 2 : M) = lit 3 := by
      rw [lit_succ 1, triS, lit_one, O, triS, triZ, addZ, addSucc, addZero]
      rw [lit_succ 2, lit_succ 1, lit_one, O]
    rw [ht2] at hp
    rw [lit_succ 3]; exact leSucc hp
  constructor
  · by_cases htl : Aperture.PRA.tail w = Z
    · have hf1 : fieldM w 1 = Z := by
        conv => lhs; rw [← cons_eta w hnz, fieldM_cons_succ, htl, fieldM_Z]
      rw [hf1]
      exact leTrans (by rw [lit_succ 3, lit_succ 2]; exact leSucc (leSucc (leZ _)) : S (S Z) ≤ₚ lit 4) h4
    · have hf1 : fieldM w 1 = Aperture.PRA.head (Aperture.PRA.tail w) := by
        conv => lhs; rw [← cons_eta w hnz, fieldM_cons_succ, ← cons_eta _ htl, fieldM_cons_zero]
      rw [hf1]
      have h1 : S (Aperture.PRA.head (Aperture.PRA.tail w)) ≤ₚ Aperture.PRA.tail w := by
        conv => rhs; rw [← cons_eta _ htl]
        exact leSucc (leTrans (leParts _ _) (StockPairRaw.pair_large _ _))
      have h2 : S (Aperture.PRA.tail w) ≤ₚ w := by
        conv => rhs; rw [← cons_eta w hnz]
        exact consGrows _ _
      exact leTrans (leSucc h1) h2
  · by_cases htl : Aperture.PRA.tail w = Z
    · have hf2 : fieldM w 2 = Z := by
        conv => lhs; rw [← cons_eta w hnz, fieldM_cons_succ, htl, fieldM_Z]
      rw [hf2]
      exact leTrans (by rw [lit_succ 3, lit_succ 2]; exact leSucc (leSucc (leZ _)) : S (S Z) ≤ₚ lit 4) h4
    · by_cases htl2 : Aperture.PRA.tail (Aperture.PRA.tail w) = Z
      · have hf2 : fieldM w 2 = Z := by
          conv => lhs; rw [← cons_eta w hnz, fieldM_cons_succ, ← cons_eta _ htl, fieldM_cons_succ, htl2, fieldM_Z]
        rw [hf2]
        exact leTrans (by rw [lit_succ 3, lit_succ 2]; exact leSucc (leSucc (leZ _)) : S (S Z) ≤ₚ lit 4) h4
      · have hf2 : fieldM w 2 = Aperture.PRA.head (Aperture.PRA.tail (Aperture.PRA.tail w)) := by
          conv => lhs; rw [← cons_eta w hnz, fieldM_cons_succ, ← cons_eta _ htl, fieldM_cons_succ,
            ← cons_eta _ htl2, fieldM_cons_zero]
        rw [hf2]
        have h1 : S (Aperture.PRA.head (Aperture.PRA.tail (Aperture.PRA.tail w))) ≤ₚ
            Aperture.PRA.tail (Aperture.PRA.tail w) := by
          conv => rhs; rw [← cons_eta _ htl2]
          exact leSucc (leTrans (leParts _ _) (StockPairRaw.pair_large _ _))
        have h2 : S (Aperture.PRA.tail (Aperture.PRA.tail w)) ≤ₚ Aperture.PRA.tail w := by
          conv => rhs; rw [← cons_eta _ htl]
          exact consGrows _ _
        have h3 : S (Aperture.PRA.tail w) ≤ₚ w := by
          conv => rhs; rw [← cons_eta w hnz]
          exact consGrows _ _
        exact leTrans (leSucc h1) (leTrans h2 (leTrans (leStep _) h3))

def plugM (val d w : M) : M := at2 plugPR (pairN w d) val

private theorem lit_le_of_nat {a b : Nat} (h : a ≤ b) : (lit a : M) ≤ₚ lit b := by
  induction h with
  | refl => exact leR _
  | step _ ih => rw [lit_succ]; exact leTrans ih (leStep _)

private theorem unaryE_M (tag : Nat) (x : PR 3) (v : Fin 3 → M) :
    eval (StockIndexedUnifiedPRArithmetic.unary tag x) v = node1M tag (eval x v) := by
  unfold StockIndexedUnifiedPRArithmetic.unary
  simp only [push_model, const_model, Equations.zero]; rfl

private theorem node2E_M (tag : Nat) (x y : PR 3) (v : Fin 3 → M) :
    eval (StockIndexedUnifiedPRPaintThin.node2 tag x y) v = node2M tag (eval x v) (eval y v) := by
  unfold StockIndexedUnifiedPRPaintThin.node2 StockIndexedUnifiedPRPaintThin.vector2
  simp only [push_model, const_model, Equations.zero]; rfl

theorem plugM_rec (val d w : M) :
    let t := fieldM w 0
    let f1 := fieldM w 1
    let f2 := fieldM w 2
    plugM val d w =
      if t = lit 1 then (if f1 = d then val else w)
      else if t = lit 3 then eSuccM (plugM val d f1)
      else if t = lit 4 then eAddM (plugM val d f1) (plugM val d f2)
      else if t = lit 5 then eMulM (plugM val d f1) (plugM val d f2)
      else if t = lit 6 then eAbsM f1 (plugM val (S d) f2)
      else if t = lit 8 then eEqM (plugM val d f1) (plugM val d f2)
      else if t = lit 9 then eApM (plugM val d f1) (plugM val d f2)
      else if t = lit 10 then eNegM (plugM val d f1)
      else if t = lit 11 then eConjM (plugM val d f1) (plugM val d f2)
      else if t = lit 12 then eAllM f1 (plugM val (S d) f2)
      else w := by
  intro t f1 f2
  rw [plugM, plugPR, appendAt_eq]
  let tb := at2 (tableAt plugStep) (pairN w d) val
  change at3 plugStep (pairN w d) tb val = _
  unfold at3 plugStep
  have hp0 : push (pairN w d) (push tb (push val Fin.elim0)) 0 = pairN w d := rfl
  have hp1 : push (pairN w d) (push tb (push val Fin.elim0)) 1 = tb := rfl
  have hp2 : push (pairN w d) (push tb (push val Fin.elim0)) 2 = val := rfl
  simp only [pMatchIte, unaryE_M, node2E_M, pairE, incE, oneE, priorE, fieldE, Equations.proj,
    hp0, hp1, fE, gE, fstPair, sndPair]
  have h1 : ∀ (k : Nat), 2 ≤ k → fieldM w 0 = lit k →
      valAtM (pairN w d ⊖ₚ S (pairN f1 d)) tb = plugM val d f1 ∧
      valAtM (pairN w d ⊖ₚ S (pairN f2 d)) tb = plugM val d f2 ∧
      valAtM (pairN w d ⊖ₚ S (pairN f2 (S d))) tb = plugM val (S d) f2 := by
    intro k hk htk
    have ⟨hs1, hs2⟩ := fieldM_slack_M (w := w) (by rw [htk]; exact lit_le_of_nat hk)
    have hlt1 : pairN f1 d <ₚ pairN w d := by
      have h := combinedKey_M (d := d) (e := Z) hs1 (leZ O); rwa [addZ] at h
    have hlt2 : pairN f2 d <ₚ pairN w d := by
      have h := combinedKey_M (d := d) (e := Z) hs2 (leZ O); rwa [addZ] at h
    have hlt2s : pairN f2 (S d) <ₚ pairN w d := by
      have h := combinedKey_M (d := d) (e := O) hs2 (leR O); rwa [O, addS, addZ] at h
    exact ⟨priorM_tableAtM plugStep val hlt1,
           priorM_tableAtM plugStep val hlt2,
           priorM_tableAtM plugStep val hlt2s⟩
  by_cases c1 : t = lit 1
  · rw [ite_eq_left c1, ite_eq_left c1]
    by_cases he : f1 = d
    · rw [eqIfSame _ _ _ _ _ (by simp only [fieldE, oneE, Equations.proj, hp0, fE, gE, fstPair, sndPair]; exact he),
        ite_eq_left he, Equations.proj, hp2]
    · rw [eqIfDiff _ _ _ _ _ (by simp only [fieldE, oneE, Equations.proj, hp0, fE, gE, fstPair, sndPair]; exact he),
        ite_eq_right he, oneE, Equations.proj, hp0, fE, fstPair]
  rw [ite_eq_right c1, ite_eq_right c1]
  by_cases c3 : t = lit 3
  · rw [ite_eq_left c3, ite_eq_left c3, (h1 3 (by decide) c3).1]; rfl
  rw [ite_eq_right c3, ite_eq_right c3]
  by_cases c4 : t = lit 4
  · rw [ite_eq_left c4, ite_eq_left c4, (h1 4 (by decide) c4).1, (h1 4 (by decide) c4).2.1]; rfl
  rw [ite_eq_right c4, ite_eq_right c4]
  by_cases c5 : t = lit 5
  · rw [ite_eq_left c5, ite_eq_left c5, (h1 5 (by decide) c5).1, (h1 5 (by decide) c5).2.1]; rfl
  rw [ite_eq_right c5, ite_eq_right c5]
  by_cases c6 : t = lit 6
  · rw [ite_eq_left c6, ite_eq_left c6, (h1 6 (by decide) c6).2.2]; rfl
  rw [ite_eq_right c6, ite_eq_right c6]
  by_cases c8 : t = lit 8
  · rw [ite_eq_left c8, ite_eq_left c8, (h1 8 (by decide) c8).1, (h1 8 (by decide) c8).2.1]; rfl
  rw [ite_eq_right c8, ite_eq_right c8]
  by_cases c9 : t = lit 9
  · rw [ite_eq_left c9, ite_eq_left c9, (h1 9 (by decide) c9).1, (h1 9 (by decide) c9).2.1]; rfl
  rw [ite_eq_right c9, ite_eq_right c9]
  by_cases c10 : t = lit 10
  · rw [ite_eq_left c10, ite_eq_left c10, (h1 10 (by decide) c10).1]; rfl
  rw [ite_eq_right c10, ite_eq_right c10]
  by_cases c11 : t = lit 11
  · rw [ite_eq_left c11, ite_eq_left c11, (h1 11 (by decide) c11).1, (h1 11 (by decide) c11).2.1]; rfl
  rw [ite_eq_right c11, ite_eq_right c11]
  by_cases c12 : t = lit 12
  · rw [ite_eq_left c12, ite_eq_left c12, (h1 12 (by decide) c12).2.2]; rfl
  rw [ite_eq_right c12, ite_eq_right c12]

/-! ### PR closedness `closedEPR` (no free `.slot` at or above depth `d`) -/

def closedEStepPR : PR 2 :=
  let key := PR.proj 0
  let tb := PR.proj 1
  let w := one Aperture.Code.first key
  let dep := one Aperture.Code.second key
  let f1 := field w 1
  let f2 := field w 2
  let c1 := priorPR key (pair f1 dep) tb
  let c2 := priorPR key (pair f2 dep) tb
  let c2s := priorPR key (pair f2 (inc dep)) tb
  matchTag w 1 (pLt f1 dep)
    (matchTag w 3 c1
    (matchTag w 4 (pAnd c1 c2)
    (matchTag w 5 (pAnd c1 c2)
    (matchTag w 6 c2s
    (matchTag w 8 (pAnd c1 c2)
    (matchTag w 9 (pAnd c1 c2)
    (matchTag w 10 c1
    (matchTag w 11 (pAnd c1 c2)
    (matchTag w 12 c2s (inc .zero))))))))))

def closedEPR : PR 1 := appendPR closedEStepPR
def closedEM (e d : M) : M := at1 closedEPR (pairN e d)

theorem closedEM_rec (e d : M) :
    let t := fieldM e 0
    let f1 := fieldM e 1
    let f2 := fieldM e 2
    closedEM e d =
      if t = lit 1 then (if f1 <ₚ d then O else Z)
      else if t = lit 3 then closedEM f1 d
      else if t = lit 4 then (if closedEM f1 d = O ∧ closedEM f2 d = O then O else Z)
      else if t = lit 5 then (if closedEM f1 d = O ∧ closedEM f2 d = O then O else Z)
      else if t = lit 6 then closedEM f2 (S d)
      else if t = lit 8 then (if closedEM f1 d = O ∧ closedEM f2 d = O then O else Z)
      else if t = lit 9 then (if closedEM f1 d = O ∧ closedEM f2 d = O then O else Z)
      else if t = lit 10 then closedEM f1 d
      else if t = lit 11 then (if closedEM f1 d = O ∧ closedEM f2 d = O then O else Z)
      else if t = lit 12 then closedEM f2 (S d)
      else O := by
  intro t f1 f2
  rw [closedEM, closedEPR, appendPR_eq]
  let tb := at1 (tablePR closedEStepPR) (pairN e d)
  change at2 closedEStepPR (pairN e d) tb = _
  unfold at2 closedEStepPR
  have hp0 : push (pairN e d) (push tb Fin.elim0) 0 = pairN e d := rfl
  have hp1 : push (pairN e d) (push tb Fin.elim0) 1 = tb := rfl
  simp only [pMatchIte, pLtE, pAndE, pairE, incE, oneE, priorE, fieldE, Equations.proj,
    Equations.zero, hp0, hp1, fE, gE, fstPair, sndPair]
  have h1 : ∀ (k : Nat), 2 ≤ k → fieldM e 0 = lit k →
      valAtM (pairN e d ⊖ₚ S (pairN f1 d)) tb = closedEM f1 d ∧
      valAtM (pairN e d ⊖ₚ S (pairN f2 d)) tb = closedEM f2 d ∧
      valAtM (pairN e d ⊖ₚ S (pairN f2 (S d))) tb = closedEM f2 (S d) := by
    intro k hk htk
    have ⟨hs1, hs2⟩ := fieldM_slack_M (w := e) (by rw [htk]; exact lit_le_of_nat hk)
    have hlt1 : pairN f1 d <ₚ pairN e d := by
      have h := combinedKey_M (d := d) (e := Z) hs1 (leZ O); rwa [addZ] at h
    have hlt2 : pairN f2 d <ₚ pairN e d := by
      have h := combinedKey_M (d := d) (e := Z) hs2 (leZ O); rwa [addZ] at h
    have hlt2s : pairN f2 (S d) <ₚ pairN e d := by
      have h := combinedKey_M (d := d) (e := O) hs2 (leR O); rwa [O, addS, addZ] at h
    exact ⟨priorM_tableM closedEStepPR hlt1,
           priorM_tableM closedEStepPR hlt2,
           priorM_tableM closedEStepPR hlt2s⟩
  by_cases c1 : t = lit 1
  · rw [ite_eq_left c1, ite_eq_left c1]
  rw [ite_eq_right c1, ite_eq_right c1]
  by_cases c3 : t = lit 3
  · rw [ite_eq_left c3, ite_eq_left c3, (h1 3 (by decide) c3).1]
  rw [ite_eq_right c3, ite_eq_right c3]
  by_cases c4 : t = lit 4
  · rw [ite_eq_left c4, ite_eq_left c4, (h1 4 (by decide) c4).1, (h1 4 (by decide) c4).2.1]
  rw [ite_eq_right c4, ite_eq_right c4]
  by_cases c5 : t = lit 5
  · rw [ite_eq_left c5, ite_eq_left c5, (h1 5 (by decide) c5).1, (h1 5 (by decide) c5).2.1]
  rw [ite_eq_right c5, ite_eq_right c5]
  by_cases c6 : t = lit 6
  · rw [ite_eq_left c6, ite_eq_left c6, (h1 6 (by decide) c6).2.2]
  rw [ite_eq_right c6, ite_eq_right c6]
  by_cases c8 : t = lit 8
  · rw [ite_eq_left c8, ite_eq_left c8, (h1 8 (by decide) c8).1, (h1 8 (by decide) c8).2.1]
  rw [ite_eq_right c8, ite_eq_right c8]
  by_cases c9 : t = lit 9
  · rw [ite_eq_left c9, ite_eq_left c9, (h1 9 (by decide) c9).1, (h1 9 (by decide) c9).2.1]
  rw [ite_eq_right c9, ite_eq_right c9]
  by_cases c10 : t = lit 10
  · rw [ite_eq_left c10, ite_eq_left c10, (h1 10 (by decide) c10).1]
  rw [ite_eq_right c10, ite_eq_right c10]
  by_cases c11 : t = lit 11
  · rw [ite_eq_left c11, ite_eq_left c11, (h1 11 (by decide) c11).1, (h1 11 (by decide) c11).2.1]
  rw [ite_eq_right c11, ite_eq_right c11]
  by_cases c12 : t = lit 12
  · rw [ite_eq_left c12, ite_eq_left c12, (h1 12 (by decide) c12).2.2]
  rw [ite_eq_right c12, ite_eq_right c12]; rfl

theorem closedEM_p (s n d : M) : closedEM (ePM s n) d = O := by
  rw [closedEM_rec, ePM, fieldM_node2_0]; peel_tag

theorem closedEM_zero (d : M) : closedEM (eZeroM : M) d = O := by
  rw [closedEM_rec, eZeroM, fieldM_node0_0]; peel_tag

theorem closedEM_bot (d : M) : closedEM (eBotM : M) d = O := by
  rw [closedEM_rec, eBotM, fieldM_node0_0]; peel_tag

theorem closedEM_succ (a d : M) : closedEM (eSuccM a) d = closedEM a d := by
  rw [closedEM_rec, eSuccM, fieldM_node1_0, fieldM_node1_1]; peel_tag

theorem closedEM_add (a b d : M) :
    closedEM (eAddM a b) d = O ↔ closedEM a d = O ∧ closedEM b d = O := by
  rw [closedEM_rec, eAddM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; exact ite_one_iff

theorem closedEM_mul (a b d : M) :
    closedEM (eMulM a b) d = O ↔ closedEM a d = O ∧ closedEM b d = O := by
  rw [closedEM_rec, eMulM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; exact ite_one_iff

theorem closedEM_abs (s a d : M) : closedEM (eAbsM s a) d = closedEM a (S d) := by
  rw [closedEM_rec, eAbsM, fieldM_node2_0, fieldM_node2_2]; peel_tag

theorem closedEM_eq (a b d : M) :
    closedEM (eEqM a b) d = O ↔ closedEM a d = O ∧ closedEM b d = O := by
  rw [closedEM_rec, eEqM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; exact ite_one_iff

theorem closedEM_ap (a b d : M) :
    closedEM (eApM a b) d = O ↔ closedEM a d = O ∧ closedEM b d = O := by
  rw [closedEM_rec, eApM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; exact ite_one_iff

theorem closedEM_neg (a d : M) : closedEM (eNegM a) d = closedEM a d := by
  rw [closedEM_rec, eNegM, fieldM_node1_0, fieldM_node1_1]; peel_tag

theorem closedEM_conj (a b d : M) :
    closedEM (eConjM a b) d = O ↔ closedEM a d = O ∧ closedEM b d = O := by
  rw [closedEM_rec, eConjM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; exact ite_one_iff

theorem closedEM_all (s a d : M) : closedEM (eAllM s a) d = closedEM a (S d) := by
  rw [closedEM_rec, eAllM, fieldM_node2_0, fieldM_node2_2]; peel_tag

/-- Monotonicity of `closedEM` in depth `d`: closed at `d` implies closed at `d + Δ`. -/
theorem closedEM_mono {e d d' : M} (hle : d ≤ₚ d') (hc : closedEM e d = O) :
    closedEM e d' = O := by
  let Δ := d' ⊖ₚ d
  have hd' : d ⊕ₚ Δ = d' := invSub d d' hle
  rw [← hd']
  let q : PR 2 :=
    chooseZero (eqIf (one closedEPR (.proj 0)) (inc .zero) (inc .zero) .zero) .zero
      (eqIf (one closedEPR (pair (one Aperture.Code.first (.proj 0))
          (add (one Aperture.Code.second (.proj 0)) (.proj 1)))) (inc .zero) .zero (inc .zero))
  have hq : ∀ key : M, at2 q key Δ = Z ↔
      (closedEM (F key) (G key) = O → closedEM (F key) (G key ⊕ₚ Δ) = O) := by
    intro key; unfold at2 q
    have hp0 : push key (push Δ Fin.elim0) 0 = key := rfl
    have hp1 : push key (push Δ Fin.elim0) 1 = Δ := rfl
    rw [chooseE]
    have hc1 : closedEM (F key) (G key) = at1 closedEPR key := by
      rw [closedEM, StockPairRaw.pair_eta]
    by_cases h1 : closedEM (F key) (G key) = O
    · rw [eqIfSame _ _ _ _ _ (by rw [oneE, Equations.proj, hp0, incE, Equations.zero, ← hc1]; exact h1),
        incE, Equations.zero, condS]
      by_cases h2 : closedEM (F key) (G key ⊕ₚ Δ) = O
      · rw [eqIfSame _ _ _ _ _ (by rw [oneE, pairE, oneE, addE, oneE, Equations.proj, Equations.proj, hp0, hp1, fE, gE, incE, Equations.zero]; exact h2),
          Equations.zero]
        exact ⟨fun _ _ => h2, fun _ => rfl⟩
      · rw [eqIfDiff _ _ _ _ _ (by rw [oneE, pairE, oneE, addE, oneE, Equations.proj, Equations.proj, hp0, hp1, fE, gE, incE, Equations.zero]; exact h2),
          incE, Equations.zero]
        exact ⟨fun ez => False.elim (Equations.nz Z ez), fun f => False.elim (h2 (f h1))⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [oneE, Equations.proj, hp0, incE, Equations.zero, ← hc1]; exact h1),
        Equations.zero, condZ]
      exact ⟨fun _ h => False.elim (h1 h), fun _ => rfl⟩
  have hall := strong_induction q Δ (fun key ih => by
    rw [hq]; intro hok
    let w := F key; let dep := G key
    have hkey : key = pairN w dep := (StockPairRaw.pair_eta key).symm
    change closedEM w dep = O at hok
    change closedEM w (dep ⊕ₚ Δ) = O
    rw [closedEM_rec] at hok ⊢
    by_cases c1 : fieldM w 0 = lit 1
    · rw [ite_eq_left c1] at hok ⊢
      exact ite_one_iff.mpr (leTrans (ite_one_iff.mp hok) (leParts _ _))
    rw [ite_eq_right c1] at hok ⊢
    have hsub : ∀ (k : Nat), 2 ≤ k → fieldM w 0 = lit k →
        (closedEM (fieldM w 1) dep = O → closedEM (fieldM w 1) (dep ⊕ₚ Δ) = O) ∧
        (closedEM (fieldM w 2) dep = O → closedEM (fieldM w 2) (dep ⊕ₚ Δ) = O) ∧
        (closedEM (fieldM w 2) (S dep) = O → closedEM (fieldM w 2) (S (dep ⊕ₚ Δ)) = O) := by
      intro k hk htk
      have ⟨hs1, hs2⟩ := fieldM_slack_M (w := w) (by rw [htk]; exact lit_le_of_nat hk)
      have hlt1 : pairN (fieldM w 1) dep <ₚ key := by
        rw [hkey]; have h := combinedKey_M (d := dep) (e := Z) hs1 (leZ O); rwa [addZ] at h
      have hlt2 : pairN (fieldM w 2) dep <ₚ key := by
        rw [hkey]; have h := combinedKey_M (d := dep) (e := Z) hs2 (leZ O); rwa [addZ] at h
      have hlt2s : pairN (fieldM w 2) (S dep) <ₚ key := by
        rw [hkey]; have h := combinedKey_M (d := dep) (e := O) hs2 (leR O); rwa [O, addS, addZ] at h
      refine ⟨?_, ?_, ?_⟩
      · have r := (hq _).mp (ih _ hlt1); rwa [fstPair, sndPair] at r
      · have r := (hq _).mp (ih _ hlt2); rwa [fstPair, sndPair] at r
      · have r := (hq _).mp (ih _ hlt2s); rw [fstPair, sndPair, addSucc] at r; exact r
    by_cases c3 : fieldM w 0 = lit 3
    · rw [ite_eq_left c3] at hok ⊢; exact (hsub 3 (by decide) c3).1 hok
    rw [ite_eq_right c3] at hok ⊢
    by_cases c4 : fieldM w 0 = lit 4
    · rw [ite_eq_left c4] at hok ⊢; obtain ⟨a, b⟩ := ite_one_iff.mp hok
      exact ite_one_iff.mpr ⟨(hsub 4 (by decide) c4).1 a, (hsub 4 (by decide) c4).2.1 b⟩
    rw [ite_eq_right c4] at hok ⊢
    by_cases c5 : fieldM w 0 = lit 5
    · rw [ite_eq_left c5] at hok ⊢; obtain ⟨a, b⟩ := ite_one_iff.mp hok
      exact ite_one_iff.mpr ⟨(hsub 5 (by decide) c5).1 a, (hsub 5 (by decide) c5).2.1 b⟩
    rw [ite_eq_right c5] at hok ⊢
    by_cases c6 : fieldM w 0 = lit 6
    · rw [ite_eq_left c6] at hok ⊢; exact (hsub 6 (by decide) c6).2.2 hok
    rw [ite_eq_right c6] at hok ⊢
    by_cases c8 : fieldM w 0 = lit 8
    · rw [ite_eq_left c8] at hok ⊢; obtain ⟨a, b⟩ := ite_one_iff.mp hok
      exact ite_one_iff.mpr ⟨(hsub 8 (by decide) c8).1 a, (hsub 8 (by decide) c8).2.1 b⟩
    rw [ite_eq_right c8] at hok ⊢
    by_cases c9 : fieldM w 0 = lit 9
    · rw [ite_eq_left c9] at hok ⊢; obtain ⟨a, b⟩ := ite_one_iff.mp hok
      exact ite_one_iff.mpr ⟨(hsub 9 (by decide) c9).1 a, (hsub 9 (by decide) c9).2.1 b⟩
    rw [ite_eq_right c9] at hok ⊢
    by_cases c10 : fieldM w 0 = lit 10
    · rw [ite_eq_left c10] at hok ⊢; exact (hsub 10 (by decide) c10).1 hok
    rw [ite_eq_right c10] at hok ⊢
    by_cases c11 : fieldM w 0 = lit 11
    · rw [ite_eq_left c11] at hok ⊢; obtain ⟨a, b⟩ := ite_one_iff.mp hok
      exact ite_one_iff.mpr ⟨(hsub 11 (by decide) c11).1 a, (hsub 11 (by decide) c11).2.1 b⟩
    rw [ite_eq_right c11] at hok ⊢
    by_cases c12 : fieldM w 0 = lit 12
    · rw [ite_eq_left c12] at hok ⊢; exact (hsub 12 (by decide) c12).2.2 hok
    rw [ite_eq_right c12]) (pairN e d)
  have r := (hq (pairN e d)).mp hall
  rw [fstPair, sndPair] at r
  exact r hc

/-! Exact canonical `E` syntax predicate `wfEPR : PR 1` (`wfEM w = O` iff `w` is built from the
13 canonical `E` constructors). Needed only so `plugM val d w = w` on closed `w` doesn't strip
non-canonical trailing garbage on malformed words. -/
def wfEStepPR : PR 2 :=
  let w := PR.proj 0
  let tb := PR.proj 1
  let f1 := field w 1
  let f2 := field w 2
  let c1 := priorPR w f1 tb
  let c2 := priorPR w f2 tb
  matchTag w 0 (pEq w (pNode2 0 f1 f2))
    (matchTag w 1 (pEq w (pNode1 1 f1))
    (matchTag w 2 (pEq w (pNode0 2))
    (matchTag w 3 (pAnd (pEq w (pNode1 3 f1)) c1)
    (matchTag w 4 (pAnd (pEq w (pNode2 4 f1 f2)) (pAnd c1 c2))
    (matchTag w 5 (pAnd (pEq w (pNode2 5 f1 f2)) (pAnd c1 c2))
    (matchTag w 6 (pAnd (pEq w (pNode2 6 f1 f2)) c2)
    (matchTag w 7 (pEq w (pNode0 7))
    (matchTag w 8 (pAnd (pEq w (pNode2 8 f1 f2)) (pAnd c1 c2))
    (matchTag w 9 (pAnd (pEq w (pNode2 9 f1 f2)) (pAnd c1 c2))
    (matchTag w 10 (pAnd (pEq w (pNode1 10 f1)) c1)
    (matchTag w 11 (pAnd (pEq w (pNode2 11 f1 f2)) (pAnd c1 c2))
    (matchTag w 12 (pAnd (pEq w (pNode2 12 f1 f2)) c2) .zero))))))))))))

def wfEPR : PR 1 := appendPR wfEStepPR
def wfEM (e : M) : M := at1 wfEPR e

theorem wfEM_rec (e : M) :
    let t := fieldM e 0
    let f1 := fieldM e 1
    let f2 := fieldM e 2
    wfEM e =
      if t = lit 0 then (if e = ePM f1 f2 then O else Z)
      else if t = lit 1 then (if e = node1M 1 f1 then O else Z)
      else if t = lit 2 then (if e = eZeroM then O else Z)
      else if t = lit 3 then (if (if e = eSuccM f1 then (O : M) else Z) = O ∧ wfEM f1 = O then O else Z)
      else if t = lit 4 then (if (if e = eAddM f1 f2 then (O : M) else Z) = O ∧
        (if wfEM f1 = O ∧ wfEM f2 = O then (O : M) else Z) = O then O else Z)
      else if t = lit 5 then (if (if e = eMulM f1 f2 then (O : M) else Z) = O ∧
        (if wfEM f1 = O ∧ wfEM f2 = O then (O : M) else Z) = O then O else Z)
      else if t = lit 6 then (if (if e = eAbsM f1 f2 then (O : M) else Z) = O ∧ wfEM f2 = O then O else Z)
      else if t = lit 7 then (if e = eBotM then O else Z)
      else if t = lit 8 then (if (if e = eEqM f1 f2 then (O : M) else Z) = O ∧
        (if wfEM f1 = O ∧ wfEM f2 = O then (O : M) else Z) = O then O else Z)
      else if t = lit 9 then (if (if e = eApM f1 f2 then (O : M) else Z) = O ∧
        (if wfEM f1 = O ∧ wfEM f2 = O then (O : M) else Z) = O then O else Z)
      else if t = lit 10 then (if (if e = eNegM f1 then (O : M) else Z) = O ∧ wfEM f1 = O then O else Z)
      else if t = lit 11 then (if (if e = eConjM f1 f2 then (O : M) else Z) = O ∧
        (if wfEM f1 = O ∧ wfEM f2 = O then (O : M) else Z) = O then O else Z)
      else if t = lit 12 then (if (if e = eAllM f1 f2 then (O : M) else Z) = O ∧ wfEM f2 = O then O else Z)
      else Z := by
  intro t f1 f2
  rw [wfEM, wfEPR, appendPR_eq]
  let tb := at1 (tablePR wfEStepPR) e
  change at2 wfEStepPR e tb = _
  unfold at2 wfEStepPR
  have hp0 : push e (push tb Fin.elim0) 0 = e := rfl
  have hp1 : push e (push tb Fin.elim0) 1 = tb := rfl
  simp only [pMatchIte, pAndE, pEqE, pNode0E, pNode1E, pNode2E, priorE, fieldE, Equations.proj,
    Equations.zero, hp0, hp1]
  by_cases c0 : t = lit 0
  · rw [ite_eq_left c0, ite_eq_left c0]; rfl
  rw [ite_eq_right c0, ite_eq_right c0]
  have hnz : e ≠ Z := fun ez => c0 (by dsimp only [t]; rw [ez, fieldM_Z, lit_zero])
  rw [priorM_tableM wfEStepPR (fieldM_lt_any hnz 1), priorM_tableM wfEStepPR (fieldM_lt_any hnz 2)]
  rfl

/-- Combined closed well-formed term check `termOkPR : PR 2` (`at2 termOkPR _ t = O` iff
`wfEM t = O ∧ closedEM t Z = O`). -/
def termOkPR : PR 2 := pAnd (one wfEPR (.proj 1)) (one closedEPR (pair (.proj 1) .zero))
def termOkM (t : M) : M := at2 termOkPR Z t

theorem termOkM_iff (s t : M) : at2 termOkPR s t = O ↔ wfEM t = O ∧ closedEM t Z = O := by
  unfold at2 termOkPR
  have hp1 : push s (push t Fin.elim0) 1 = t := rfl
  rw [pAndE, oneE, oneE, pairE, Equations.proj, Equations.zero, hp1, ite_one_iff]; rfl

theorem plugM_of_closed_wf {e d val : M} (hwf : wfEM e = O) (hc : closedEM e d = O) :
    plugM val d e = e := by
  let q : PR 2 :=
    chooseZero (pAnd (one wfEPR (one Aperture.Code.first (.proj 0))) (one closedEPR (.proj 0))) .zero
      (eqIf (two plugPR (.proj 0) (.proj 1)) (one Aperture.Code.first (.proj 0)) .zero (inc .zero))
  have hq : ∀ key : M, at2 q key val = Z ↔
      (wfEM (F key) = O ∧ closedEM (F key) (G key) = O → plugM val (G key) (F key) = F key) := by
    intro key; unfold at2 q
    have hp0 : push key (push val Fin.elim0) 0 = key := rfl
    have hp1 : push key (push val Fin.elim0) 1 = val := rfl
    rw [chooseE, pAndE, oneE, oneE, oneE, Equations.proj, hp0, fE]
    have hc1 : at1 closedEPR key = closedEM (F key) (G key) := by
      rw [closedEM, StockPairRaw.pair_eta]
    rw [hc1]; change cond (if wfEM (F key) = O ∧ closedEM (F key) (G key) = O then O else Z) _ _ = Z ↔ _
    by_cases h1 : wfEM (F key) = O ∧ closedEM (F key) (G key) = O
    · rw [ite_eq_left h1, condO]
      have hp : at2 plugPR key val = plugM val (G key) (F key) := by
        rw [plugM, StockPairRaw.pair_eta]
      by_cases h2 : plugM val (G key) (F key) = F key
      · rw [eqIfSame _ _ _ _ _ (by rw [twoE, oneE, Equations.proj, Equations.proj, hp0, hp1, fE, hp]; exact h2),
          Equations.zero]
        exact ⟨fun _ _ => h2, fun _ => rfl⟩
      · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, oneE, Equations.proj, Equations.proj, hp0, hp1, fE, hp]; exact h2),
          incE, Equations.zero]
        exact ⟨fun ez => False.elim (Equations.nz Z ez), fun f => False.elim (h2 (f h1))⟩
    · rw [ite_eq_right h1, condZ, Equations.zero]
      exact ⟨fun _ h => False.elim (h1 h), fun _ => rfl⟩
  have hall := strong_induction q val (fun key ih => by
    rw [hq]; rintro ⟨hw, hcl⟩
    let w := F key; let dep := G key
    have hkey : key = pairN w dep := (StockPairRaw.pair_eta key).symm
    change wfEM w = O at hw; change closedEM w dep = O at hcl
    change plugM val dep w = w
    rw [wfEM_rec] at hw; rw [closedEM_rec] at hcl; rw [plugM_rec]
    by_cases c0 : fieldM w 0 = lit 0
    · rw [c0]; peel_tag
    rw [ite_eq_right c0] at hw
    by_cases c1 : fieldM w 0 = lit 1
    · rw [ite_eq_left c1] at hw hcl ⊢
      have hlt : fieldM w 1 <ₚ dep := ite_one_iff.mp hcl
      rw [ite_eq_right (fun (heq : fieldM w 1 = dep) => lt_not_le (heq ▸ hlt) (leR dep))]
    rw [ite_eq_right c1] at hw hcl ⊢
    by_cases c2 : fieldM w 0 = lit 2
    · rw [c2]; peel_tag
    rw [ite_eq_right c2] at hw
    have hsub : ∀ (k : Nat), 2 ≤ k → fieldM w 0 = lit k →
        (wfEM (fieldM w 1) = O → closedEM (fieldM w 1) dep = O → plugM val dep (fieldM w 1) = fieldM w 1) ∧
        (wfEM (fieldM w 2) = O → closedEM (fieldM w 2) dep = O → plugM val dep (fieldM w 2) = fieldM w 2) ∧
        (wfEM (fieldM w 2) = O → closedEM (fieldM w 2) (S dep) = O → plugM val (S dep) (fieldM w 2) = fieldM w 2) := by
      intro k hk htk
      have ⟨hs1, hs2⟩ := fieldM_slack_M (w := w) (by rw [htk]; exact lit_le_of_nat hk)
      have hlt1 : pairN (fieldM w 1) dep <ₚ key := by
        rw [hkey]; have h := combinedKey_M (d := dep) (e := Z) hs1 (leZ O); rwa [addZ] at h
      have hlt2 : pairN (fieldM w 2) dep <ₚ key := by
        rw [hkey]; have h := combinedKey_M (d := dep) (e := Z) hs2 (leZ O); rwa [addZ] at h
      have hlt2s : pairN (fieldM w 2) (S dep) <ₚ key := by
        rw [hkey]; have h := combinedKey_M (d := dep) (e := O) hs2 (leR O); rwa [O, addS, addZ] at h
      refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
      · have r := (hq _).mp (ih _ hlt1); rw [fstPair, sndPair] at r; exact r ⟨a, b⟩
      · have r := (hq _).mp (ih _ hlt2); rw [fstPair, sndPair] at r; exact r ⟨a, b⟩
      · have r := (hq _).mp (ih _ hlt2s); rw [fstPair, sndPair] at r; exact r ⟨a, b⟩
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
    · rw [c7]; peel_tag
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
    rw [ite_eq_right c12] at hw; exact False.elim (zeroNeOne hw)) (pairN e d)
  have r := (hq (pairN e d)).mp hall
  rw [fstPair, sndPair] at r
  exact r ⟨hwf, hc⟩

/-! ### `roofM`, `brRoofPR`, `renLookupM`, `paintEM`, `paintBrPR`, and `paintLinePR` -/

def roofM (e : M) : M := at1 roofPR e

theorem roofM_rec (e : M) :
    let t := fieldM e 0
    let f1 := fieldM e 1
    let f2 := fieldM e 2
    roofM e =
      if t = lit 0 then S f2
      else if t = lit 3 then roofM f1
      else if t = lit 4 then maxM (roofM f1) (roofM f2)
      else if t = lit 5 then maxM (roofM f1) (roofM f2)
      else if t = lit 6 then roofM f2
      else if t = lit 8 then maxM (roofM f1) (roofM f2)
      else if t = lit 9 then maxM (roofM f1) (roofM f2)
      else if t = lit 10 then roofM f1
      else if t = lit 11 then maxM (roofM f1) (roofM f2)
      else if t = lit 12 then roofM f2
      else Z := by
  intro t f1 f2
  rw [roofM, roofPR, appendPR_eq]
  let tb := at1 (tablePR roofStep) e
  change at2 roofStep e tb = _
  unfold at2 roofStep
  have hp0 : push e (push tb Fin.elim0) 0 = e := rfl
  have hp1 : push e (push tb Fin.elim0) 1 = tb := rfl
  simp only [pMatchIte, bigE, incE, priorE, fieldE, Equations.proj, Equations.zero, hp0, hp1]
  by_cases c0 : t = lit 0
  · rw [ite_eq_left c0, ite_eq_left c0]
  rw [ite_eq_right c0, ite_eq_right c0]
  have hnz : e ≠ Z := fun ez => c0 (by dsimp only [t]; rw [ez, fieldM_Z, lit_zero])
  rw [priorM_tableM roofStep (fieldM_lt_any hnz 1), priorM_tableM roofStep (fieldM_lt_any hnz 2)]
  rfl

def brRoofPR : PR 1 :=
  two (foldrPR (big (one roofPR (field (.proj 0) 1)) (.proj 1))) (.proj 0) .zero

def brRoofM (F : M) : M := at1 brRoofPR F

theorem brRoofM_Z : brRoofM (Z : M) = Z := by
  unfold brRoofM brRoofPR at1; rw [twoE, Equations.proj, Equations.zero]; exact foldrM_Z _ Z

theorem brRoofM_cons (s F : M) : brRoofM (consN s F) = maxM (roofM (fieldM s 1)) (brRoofM F) := by
  have heq : ∀ w : M, brRoofM w = foldrM (big (one roofPR (field (.proj 0) 1)) (.proj 1)) w Z := by
    intro w; unfold brRoofM brRoofPR at1; rw [twoE, Equations.proj, Equations.zero]; rfl
  rw [heq, foldrM_cons, ← heq]
  unfold at2
  have hp0 : push s (push (brRoofM F) Fin.elim0) 0 = s := rfl
  have hp1 : push s (push (brRoofM F) Fin.elim0) 1 = brRoofM F := rfl
  rw [bigE, oneE, fieldE, Equations.proj, Equations.proj, hp0, hp1]; rfl

theorem brRoofM_mem {s F : M} (hm : memM s F = O) : roofM (fieldM s 1) ≤ₚ brRoofM F := by
  let q : PR 2 :=
    chooseZero (eqIf (two memPR (.proj 1) (.proj 0)) (inc .zero) (inc .zero) .zero) .zero
      (chooseZero (sub (one roofPR (field (.proj 1) 1)) (one brRoofPR (.proj 0))) .zero (inc .zero))
  have hq : ∀ xs : M, at2 q xs s = Z ↔ (memM s xs = O → roofM (fieldM s 1) ≤ₚ brRoofM xs) := by
    intro xs; unfold at2 q
    have hp0 : push xs (push s Fin.elim0) 0 = xs := rfl
    have hp1 : push xs (push s Fin.elim0) 1 = s := rfl
    rw [chooseE]
    by_cases h1 : memM s xs = O
    · rw [eqIfSame _ _ _ _ _ (by rw [twoE, Equations.proj, Equations.proj, hp0, hp1, incE, Equations.zero]; exact h1),
        incE, Equations.zero, condS, chooseE, subE, oneE, fieldE, oneE, Equations.proj, Equations.proj,
        hp0, hp1, incE, Equations.zero]
      change cond (roofM (fieldM s 1) ⊖ₚ brRoofM xs) Z O = Z ↔ _
      by_cases h2 : roofM (fieldM s 1) ≤ₚ brRoofM xs
      · rw [h2, condZ]; exact ⟨fun _ _ => h2, fun _ => rfl⟩
      · rw [condNZ h2]; exact ⟨fun e => False.elim (oneNeZero e), fun f => False.elim (h2 (f h1))⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, Equations.proj, Equations.proj, hp0, hp1, incE, Equations.zero]; exact h1),
        Equations.zero, condZ]
      exact ⟨fun _ h => False.elim (h1 h), fun _ => rfl⟩
  have hall := strong_induction q s (fun xs ih => by
    rw [hq]; intro h
    by_cases hz : xs = Z
    · rw [hz, memM_Z] at h; exact False.elim (zeroNeOne h)
    · have htl : Aperture.PRA.tail xs <ₚ xs := tail_lt_of_ne_zero hz
      rw [← cons_eta xs hz, memM_cons] at h
      rw [← cons_eta xs hz, brRoofM_cons]
      by_cases he : Aperture.PRA.head xs = s
      · rw [he]; exact le_maxM_left _ _
      · rw [ite_eq_right he] at h
        exact leTrans ((hq _).mp (ih _ htl) h) (le_maxM_right _ _)) F
  exact (hq F).mp hall hm

/-- Freshness predicate `freshOkPR : PR 2` (`at2 freshOkPR (pairN s n) (pairN a F) = O` iff
`roofM a ≤ₚ n ∧ brRoofM F ≤ₚ n`). Matches `StockLazyQuantRun` (`a.roof ≤ n ∧ bound F ≤ n`). -/
def freshOkPR : PR 2 :=
  let n := one Aperture.Code.second (.proj 0)
  let a := one Aperture.Code.first (.proj 1)
  let F := one Aperture.Code.second (.proj 1)
  pAnd (chooseZero (sub (one roofPR a) n) (inc .zero) .zero)
    (chooseZero (sub (one brRoofPR F) n) (inc .zero) .zero)

theorem freshOkM_iff (s n a F : M) :
    at2 freshOkPR (pairN s n) (pairN a F) = O ↔ roofM a ≤ₚ n ∧ brRoofM F ≤ₚ n := by
  unfold at2 freshOkPR
  have hp0 : push (pairN s n) (push (pairN a F) Fin.elim0) 0 = pairN s n := rfl
  have hp1 : push (pairN s n) (push (pairN a F) Fin.elim0) 1 = pairN a F := rfl
  simp only [pAndE, chooseE, subE, oneE, incE, Equations.proj, Equations.zero, hp0, hp1,
    fE, gE, fstPair, sndPair]
  change (if cond (roofM a ⊖ₚ n) O Z = O ∧ cond (brRoofM F ⊖ₚ n) O Z = O then (O : M) else Z) = O ↔ _
  rw [ite_one_iff]
  have hle : ∀ x y : M, (cond (x ⊖ₚ y) O Z = (O : M)) ↔ x ≤ₚ y := fun x y => by
    by_cases h : x ≤ₚ y
    · rw [h, condZ]; exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [condNZ h]; exact ⟨fun e => False.elim (zeroNeOne e), fun hx => False.elim (h hx)⟩
  rw [hle, hle]

/-! ### Renaming / painting (`bindM`, `closedRenPR`, `renLookupM`, `paintEM`, `paintBrPR`, `paintLinePR`) -/

def bindM (s n t : M) : M := node3M 22 s n t

def closedRenPR : PR 1 :=
  two (foldrPR (pAnd (two termOkPR .zero (field (.proj 0) 3)) (.proj 1))) (.proj 0) (inc .zero)

def closedRenM (ρ : M) : M := at1 closedRenPR ρ

theorem closedRenM_Z : closedRenM (Z : M) = O := by
  unfold closedRenM closedRenPR at1
  have hp0 : push (Z : M) Fin.elim0 0 = Z := rfl
  rw [twoE, Equations.proj, incE, Equations.zero, hp0]
  exact foldrM_Z _ O

theorem closedRenM_cons (s n t ρ : M) :
    closedRenM (consN (bindM s n t) ρ) = O ↔ wfEM t = O ∧ closedEM t Z = O ∧ closedRenM ρ = O := by
  have heq : ∀ w : M, closedRenM w =
      foldrM (pAnd (two termOkPR .zero (field (.proj 0) 3)) (.proj 1)) w O := by
    intro w; unfold closedRenM closedRenPR at1
    rw [twoE, Equations.proj, incE, Equations.zero]; rfl
  rw [heq, foldrM_cons, ← heq]
  unfold at2
  have hp0 : push (bindM s n t) (push (closedRenM ρ) Fin.elim0) 0 = bindM s n t := rfl
  have hp1 : push (bindM s n t) (push (closedRenM ρ) Fin.elim0) 1 = closedRenM ρ := rfl
  rw [pAndE, twoE, fieldE, Equations.proj, Equations.proj, Equations.zero, hp0, hp1,
    bindM, fieldM_node3_3, ite_one_iff, termOkM_iff]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

def renLookupM (ρ s n : M) : M := at2 lookupPR ρ (pairN s n)

theorem renLookupM_Z (s n : M) : renLookupM Z s n = ePM s n := by
  rw [renLookupM, lookupPR, appendAt_eq]
  generalize at2 (tableAt lookupStep) Z (pairN s n) = tb
  change at3 lookupStep Z tb (pairN s n) = ePM s n
  unfold at3 lookupStep
  have hp0 : push (Z : M) (push tb (push (pairN s n) Fin.elim0)) 0 = Z := rfl
  have hp2 : push (Z : M) (push tb (push (pairN s n) Fin.elim0)) 2 = pairN s n := rfl
  rw [eqIfSame _ _ _ _ _ (by rw [Equations.proj, Equations.zero, hp0]),
    node2E_M, oneE, oneE, Equations.proj, hp2, fE, gE, fstPair, sndPair]; rfl

theorem renLookupM_cons (s0 n0 t0 ρ s n : M) :
    renLookupM (consN (bindM s0 n0 t0) ρ) s n =
      if pairN s0 n0 = pairN s n then t0 else renLookupM ρ s n := by
  rw [renLookupM, lookupPR, appendAt_eq]
  let w := consN (bindM s0 n0 t0) ρ
  let tb := at2 (tableAt lookupStep) w (pairN s n)
  change at3 lookupStep w tb (pairN s n) = _
  unfold at3 lookupStep
  have hp0 : push w (push tb (push (pairN s n) Fin.elim0)) 0 = w := rfl
  have hp1 : push w (push tb (push (pairN s n) Fin.elim0)) 1 = tb := rfl
  have hp2 : push w (push tb (push (pairN s n) Fin.elim0)) 2 = pairN s n := rfl
  have hhd : eval (one Aperture.Code.first (one pred (.proj 0))) (push w (push tb (push (pairN s n) Fin.elim0))) =
      bindM s0 n0 t0 := by
    rw [oneE, onePredE, Equations.proj, hp0, fE]; change F (Aperture.PRA.P (S (pairN (bindM s0 n0 t0) ρ))) = _
    rw [predS, fstPair]
  have htl : eval (one Aperture.Code.second (one pred (.proj 0))) (push w (push tb (push (pairN s n) Fin.elim0))) = ρ := by
    rw [oneE, onePredE, Equations.proj, hp0, gE]; change G (Aperture.PRA.P (S (pairN (bindM s0 n0 t0) ρ))) = _
    rw [predS, sndPair]
  have hkey : eval (pair (field (one Aperture.Code.first (one pred (.proj 0))) 1)
      (field (one Aperture.Code.first (one pred (.proj 0))) 2))
      (push w (push tb (push (pairN s n) Fin.elim0))) = pairN s0 n0 := by
    rw [pairE, fieldE, fieldE, hhd, bindM, fieldM_node3_1, fieldM_node3_2]
  rw [eqIfDiff _ _ _ _ _ (by rw [Equations.proj, Equations.zero, hp0]; exact Equations.nz _)]
  by_cases he : pairN s0 n0 = pairN s n
  · rw [eqIfSame _ _ _ _ _ (by rw [hkey, Equations.proj, hp2]; exact he), ite_eq_left he,
      fieldE, hhd, bindM, fieldM_node3_3]
  · rw [eqIfDiff _ _ _ _ _ (by rw [hkey, Equations.proj, hp2]; exact he), ite_eq_right he,
      priorE, Equations.proj, Equations.proj, hp0, hp1, htl]
    exact priorM_tableAtM lookupStep (pairN s n) (consGrows (bindM s0 n0 t0) ρ)

theorem closed_wf_renLookupM {ρ : M} (hρ : closedRenM ρ = O) (s n : M) :
    wfEM (renLookupM ρ s n) = O ∧ closedEM (renLookupM ρ s n) Z = O := by
  let q : PR 2 :=
    chooseZero (eqIf (one closedRenPR (.proj 0)) (inc .zero) (inc .zero) .zero) .zero
      (eqIf (two termOkPR .zero (two lookupPR (.proj 0) (.proj 1))) (inc .zero) .zero (inc .zero))
  have hq : ∀ r : M, at2 q r (pairN s n) = Z ↔
      (closedRenM r = O → wfEM (renLookupM r s n) = O ∧ closedEM (renLookupM r s n) Z = O) := by
    intro r; unfold at2 q
    have hp0 : push r (push (pairN s n) Fin.elim0) 0 = r := rfl
    have hp1 : push r (push (pairN s n) Fin.elim0) 1 = pairN s n := rfl
    rw [chooseE]
    by_cases h1 : closedRenM r = O
    · rw [eqIfSame _ _ _ _ _ (by rw [oneE, Equations.proj, hp0, incE, Equations.zero]; exact h1),
        incE, Equations.zero, condS]
      by_cases h2 : wfEM (renLookupM r s n) = O ∧ closedEM (renLookupM r s n) Z = O
      · rw [eqIfSame _ _ _ _ _ (by
          rw [twoE, twoE, Equations.proj, Equations.proj, Equations.zero, hp0, hp1, incE, Equations.zero]
          exact (termOkM_iff Z _).mpr h2), Equations.zero]
        exact ⟨fun _ _ => h2, fun _ => rfl⟩
      · rw [eqIfDiff _ _ _ _ _ (by
          rw [twoE, twoE, Equations.proj, Equations.proj, Equations.zero, hp0, hp1, incE, Equations.zero]
          exact fun e => h2 ((termOkM_iff Z _).mp e)), incE, Equations.zero]
        exact ⟨fun ez => False.elim (Equations.nz Z ez), fun f => False.elim (h2 (f h1))⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [oneE, Equations.proj, hp0, incE, Equations.zero]; exact h1),
        Equations.zero, condZ]
      exact ⟨fun _ h => False.elim (h1 h), fun _ => rfl⟩
  have hall := strong_induction q (pairN s n) (fun r ih => by
    rw [hq]; intro hr
    by_cases hz : r = Z
    · rw [hz, renLookupM_Z]
      exact ⟨by rw [wfEM_rec, ePM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; exact ite_eq_left rfl,
             closedEM_p s n Z⟩
    · have htl : Aperture.PRA.tail r <ₚ r := tail_lt_of_ne_zero hz
      have hr' : r = consN (Aperture.PRA.head r) (Aperture.PRA.tail r) := (cons_eta r hz).symm
      -- Extract closedRenM on head and tail
      have hcr : closedRenM (consN (Aperture.PRA.head r) (Aperture.PRA.tail r)) = O := hr' ▸ hr
      have hcr_unfold : wfEM (fieldM (Aperture.PRA.head r) 3) = O ∧
          closedEM (fieldM (Aperture.PRA.head r) 3) Z = O ∧
          closedRenM (Aperture.PRA.tail r) = O := by
        have heq : ∀ w : M, closedRenM w =
            foldrM (pAnd (two termOkPR .zero (field (.proj 0) 3)) (.proj 1)) w O := by
          intro w; unfold closedRenM closedRenPR at1
          rw [twoE, Equations.proj, incE, Equations.zero]; rfl
        rw [heq, foldrM_cons, ← heq] at hcr
        unfold at2 at hcr
        have hp0 : push (Aperture.PRA.head r) (push (closedRenM (Aperture.PRA.tail r)) Fin.elim0) 0 =
            Aperture.PRA.head r := rfl
        have hp1 : push (Aperture.PRA.head r) (push (closedRenM (Aperture.PRA.tail r)) Fin.elim0) 1 =
            closedRenM (Aperture.PRA.tail r) := rfl
        rw [pAndE, twoE, fieldE, Equations.proj, Equations.proj, Equations.zero, hp0, hp1,
          ite_one_iff, termOkM_iff] at hcr
        exact ⟨hcr.1.1, hcr.1.2, hcr.2⟩
      -- Unfold lookupStep on r directly
      let tb := at2 (tableAt lookupStep) r (pairN s n)
      have hstep : at3 lookupStep r tb (pairN s n) =
          if pairN (fieldM (Aperture.PRA.head r) 1) (fieldM (Aperture.PRA.head r) 2) = pairN s n
          then fieldM (Aperture.PRA.head r) 3
          else renLookupM (Aperture.PRA.tail r) s n := by
        unfold at3 lookupStep
        have hp0 : push r (push tb (push (pairN s n) Fin.elim0)) 0 = r := rfl
        have hp1 : push r (push tb (push (pairN s n) Fin.elim0)) 1 = tb := rfl
        have hp2 : push r (push tb (push (pairN s n) Fin.elim0)) 2 = pairN s n := rfl
        have hhd : eval (one Aperture.Code.first (one pred (.proj 0)))
            (push r (push tb (push (pairN s n) Fin.elim0))) = Aperture.PRA.head r := by
          rw [oneE, onePredE, Equations.proj, hp0, fE]
          conv => lhs; rw [hr']; change F (Aperture.PRA.P (S (pairN (Aperture.PRA.head r) (Aperture.PRA.tail r))))
          rw [predS, fstPair]
        have htl' : eval (one Aperture.Code.second (one pred (.proj 0)))
            (push r (push tb (push (pairN s n) Fin.elim0))) = Aperture.PRA.tail r := by
          rw [oneE, onePredE, Equations.proj, hp0, gE]
          conv => lhs; rw [hr']; change G (Aperture.PRA.P (S (pairN (Aperture.PRA.head r) (Aperture.PRA.tail r))))
          rw [predS, sndPair]
        have hkey : eval (pair (field (one Aperture.Code.first (one pred (.proj 0))) 1)
            (field (one Aperture.Code.first (one pred (.proj 0))) 2))
            (push r (push tb (push (pairN s n) Fin.elim0))) =
            pairN (fieldM (Aperture.PRA.head r) 1) (fieldM (Aperture.PRA.head r) 2) := by
          rw [pairE, fieldE, fieldE, hhd]
        rw [eqIfDiff _ _ _ _ _ (by rw [Equations.proj, Equations.zero, hp0]; exact hz)]
        by_cases he : pairN (fieldM (Aperture.PRA.head r) 1) (fieldM (Aperture.PRA.head r) 2) = pairN s n
        · rw [eqIfSame _ _ _ _ _ (by rw [hkey, Equations.proj, hp2]; exact he), ite_eq_left he,
            fieldE, hhd]
        · rw [eqIfDiff _ _ _ _ _ (by rw [hkey, Equations.proj, hp2]; exact he), ite_eq_right he,
            priorE, Equations.proj, Equations.proj, hp0, hp1, htl']
          exact priorM_tableAtM lookupStep (pairN s n) htl
      have hl_eq : renLookupM r s n = at3 lookupStep r tb (pairN s n) := by
        rw [renLookupM, lookupPR, appendAt_eq]
      rw [hl_eq, hstep]
      by_cases he : pairN (fieldM (Aperture.PRA.head r) 1) (fieldM (Aperture.PRA.head r) 2) = pairN s n
      · rw [ite_eq_left he]; exact ⟨hcr_unfold.1, hcr_unfold.2.1⟩
      · rw [ite_eq_right he]; exact (hq _).mp (ih _ htl) hcr_unfold.2.2) ρ
  exact (hq ρ).mp hall hρ

def paintEM (ρ e : M) : M := at2 paintPR e ρ

theorem paintEM_rec (ρ e : M) :
    let t := fieldM e 0
    let f1 := fieldM e 1
    let f2 := fieldM e 2
    paintEM ρ e =
      if t = lit 0 then renLookupM ρ f1 f2
      else if t = lit 3 then eSuccM (paintEM ρ f1)
      else if t = lit 4 then eAddM (paintEM ρ f1) (paintEM ρ f2)
      else if t = lit 5 then eMulM (paintEM ρ f1) (paintEM ρ f2)
      else if t = lit 6 then eAbsM f1 (paintEM ρ f2)
      else if t = lit 8 then eEqM (paintEM ρ f1) (paintEM ρ f2)
      else if t = lit 9 then eApM (paintEM ρ f1) (paintEM ρ f2)
      else if t = lit 10 then eNegM (paintEM ρ f1)
      else if t = lit 11 then eConjM (paintEM ρ f1) (paintEM ρ f2)
      else if t = lit 12 then eAllM f1 (paintEM ρ f2)
      else e := by
  intro t f1 f2
  rw [paintEM, paintPR, appendAt_eq]
  let tb := at2 (tableAt paintStep) e ρ
  change at3 paintStep e tb ρ = _
  unfold at3 paintStep
  have hp0 : push e (push tb (push ρ Fin.elim0)) 0 = e := rfl
  have hp1 : push e (push tb (push ρ Fin.elim0)) 1 = tb := rfl
  have hp2 : push e (push tb (push ρ Fin.elim0)) 2 = ρ := rfl
  simp only [pMatchIte, unaryE_M, node2E_M, twoE, pairE, priorE, fieldE, Equations.proj,
    hp0, hp1, hp2]
  by_cases c0 : t = lit 0
  · rw [ite_eq_left c0, ite_eq_left c0]; rfl
  rw [ite_eq_right c0, ite_eq_right c0]
  have hnz : e ≠ Z := fun ez => c0 (by dsimp only [t]; rw [ez, fieldM_Z, lit_zero])
  rw [priorM_tableAtM paintStep ρ (fieldM_lt_any hnz 1),
    priorM_tableAtM paintStep ρ (fieldM_lt_any hnz 2)]
  rfl

theorem paintEM_p (ρ s n : M) : paintEM ρ (ePM s n) = renLookupM ρ s n := by
  rw [paintEM_rec, ePM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
theorem paintEM_zero (ρ : M) : paintEM ρ (eZeroM : M) = eZeroM := by
  rw [paintEM_rec, eZeroM, fieldM_node0_0]; peel_tag
theorem paintEM_bot (ρ : M) : paintEM ρ (eBotM : M) = eBotM := by
  rw [paintEM_rec, eBotM, fieldM_node0_0]; peel_tag
theorem paintEM_succ (ρ a : M) : paintEM ρ (eSuccM a) = eSuccM (paintEM ρ a) := by
  rw [paintEM_rec, eSuccM, fieldM_node1_0, fieldM_node1_1]; peel_tag
theorem paintEM_add (ρ a b : M) : paintEM ρ (eAddM a b) = eAddM (paintEM ρ a) (paintEM ρ b) := by
  rw [paintEM_rec, eAddM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
theorem paintEM_mul (ρ a b : M) : paintEM ρ (eMulM a b) = eMulM (paintEM ρ a) (paintEM ρ b) := by
  rw [paintEM_rec, eMulM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
theorem paintEM_abs (ρ s a : M) : paintEM ρ (eAbsM s a) = eAbsM s (paintEM ρ a) := by
  rw [paintEM_rec, eAbsM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
theorem paintEM_eq (ρ a b : M) : paintEM ρ (eEqM a b) = eEqM (paintEM ρ a) (paintEM ρ b) := by
  rw [paintEM_rec, eEqM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
theorem paintEM_ap (ρ a b : M) : paintEM ρ (eApM a b) = eApM (paintEM ρ a) (paintEM ρ b) := by
  rw [paintEM_rec, eApM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
theorem paintEM_neg (ρ a : M) : paintEM ρ (eNegM a) = eNegM (paintEM ρ a) := by
  rw [paintEM_rec, eNegM, fieldM_node1_0, fieldM_node1_1]; peel_tag
theorem paintEM_conj (ρ a b : M) : paintEM ρ (eConjM a b) = eConjM (paintEM ρ a) (paintEM ρ b) := by
  rw [paintEM_rec, eConjM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
theorem paintEM_all (ρ s a : M) : paintEM ρ (eAllM s a) = eAllM s (paintEM ρ a) := by
  rw [paintEM_rec, eAllM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag

theorem closed_wf_paintEM {ρ : M} (hρ : closedRenM ρ = O) {e d : M}
    (hwf : wfEM e = O) (hc : closedEM e d = O) :
    wfEM (paintEM ρ e) = O ∧ closedEM (paintEM ρ e) d = O := by
  let q : PR 2 :=
    chooseZero (pAnd (one wfEPR (one Aperture.Code.first (.proj 0))) (one closedEPR (.proj 0))) .zero
      (eqIf (pAnd (one wfEPR (two paintPR (one Aperture.Code.first (.proj 0)) (.proj 1)))
          (one closedEPR (pair (two paintPR (one Aperture.Code.first (.proj 0)) (.proj 1))
            (one Aperture.Code.second (.proj 0)))))
        (inc .zero) .zero (inc .zero))
  have hq : ∀ key : M, at2 q key ρ = Z ↔
      (wfEM (F key) = O ∧ closedEM (F key) (G key) = O →
        wfEM (paintEM ρ (F key)) = O ∧ closedEM (paintEM ρ (F key)) (G key) = O) := by
    intro key; unfold at2 q
    have hp0 : push key (push ρ Fin.elim0) 0 = key := rfl
    have hp1 : push key (push ρ Fin.elim0) 1 = ρ := rfl
    have hc1 : at1 closedEPR key = closedEM (F key) (G key) := by rw [closedEM, StockPairRaw.pair_eta]
    rw [chooseE, pAndE, oneE, oneE, oneE, Equations.proj, hp0, fE, hc1]
    change cond (if wfEM (F key) = O ∧ closedEM (F key) (G key) = O then O else Z) _ _ = Z ↔ _
    by_cases h1 : wfEM (F key) = O ∧ closedEM (F key) (G key) = O
    · rw [ite_eq_left h1, condO]
      by_cases h2 : wfEM (paintEM ρ (F key)) = O ∧ closedEM (paintEM ρ (F key)) (G key) = O
      · rw [eqIfSame _ _ _ _ _ (by
          simp only [pAndE, oneE, pairE, twoE, Equations.proj, hp0, hp1, fE, gE, incE, Equations.zero]
          exact ite_eq_left h2), Equations.zero]
        exact ⟨fun _ _ => h2, fun _ => rfl⟩
      · rw [eqIfDiff _ _ _ _ _ (by
          simp only [pAndE, oneE, pairE, twoE, Equations.proj, hp0, hp1, fE, gE, incE, Equations.zero]
          exact fun e => h2 (ite_one_iff.mp e)), incE, Equations.zero]
        exact ⟨fun ez => False.elim (Equations.nz Z ez), fun f => False.elim (h2 (f h1))⟩
    · rw [ite_eq_right h1, condZ, Equations.zero]
      exact ⟨fun _ h => False.elim (h1 h), fun _ => rfl⟩
  have hall := strong_induction q ρ (fun key ih => by
    rw [hq]; rintro ⟨hw, hcl⟩
    let w := F key; let dep := G key
    have hkey : key = pairN w dep := (StockPairRaw.pair_eta key).symm
    change wfEM w = O at hw; change closedEM w dep = O at hcl
    change wfEM (paintEM ρ w) = O ∧ closedEM (paintEM ρ w) dep = O
    rw [wfEM_rec] at hw; rw [closedEM_rec] at hcl; rw [paintEM_rec]
    by_cases c0 : fieldM w 0 = lit 0
    · rw [ite_eq_left c0]
      obtain ⟨hwl, hcl0⟩ := closed_wf_renLookupM hρ (fieldM w 1) (fieldM w 2)
      exact ⟨hwl, closedEM_mono (leZ dep) hcl0⟩
    rw [ite_eq_right c0] at hw ⊢
    by_cases c1 : fieldM w 0 = lit 1
    · rw [ite_eq_left c1] at hw hcl
      have he : w = node1M 1 (fieldM w 1) := ite_one_iff.mp hw
      have hlt : fieldM w 1 <ₚ dep := ite_one_iff.mp hcl
      rw [c1]; peel_tag
      exact ⟨by rw [wfEM_rec, c1]; peel_tag; exact ite_eq_left he,
             by rw [closedEM_rec, c1]; peel_tag; exact ite_eq_left hlt⟩
    rw [ite_eq_right c1] at hw hcl
    by_cases c2 : fieldM w 0 = lit 2
    · rw [ite_eq_left c2] at hw
      rw [c2]; peel_tag
      rw [ite_one_iff.mp hw]
      exact ⟨by rw [wfEM_rec, eZeroM, fieldM_node0_0]; peel_tag; exact ite_eq_left rfl, closedEM_zero dep⟩
    rw [ite_eq_right c2] at hw
    have hsub : ∀ (k : Nat), 2 ≤ k → fieldM w 0 = lit k →
        (wfEM (fieldM w 1) = O → closedEM (fieldM w 1) dep = O →
          wfEM (paintEM ρ (fieldM w 1)) = O ∧ closedEM (paintEM ρ (fieldM w 1)) dep = O) ∧
        (wfEM (fieldM w 2) = O → closedEM (fieldM w 2) dep = O →
          wfEM (paintEM ρ (fieldM w 2)) = O ∧ closedEM (paintEM ρ (fieldM w 2)) dep = O) ∧
        (wfEM (fieldM w 2) = O → closedEM (fieldM w 2) (S dep) = O →
          wfEM (paintEM ρ (fieldM w 2)) = O ∧ closedEM (paintEM ρ (fieldM w 2)) (S dep) = O) := by
      intro k hk htk
      have ⟨hs1, hs2⟩ := fieldM_slack_M (w := w) (by rw [htk]; exact lit_le_of_nat hk)
      have hlt1 : pairN (fieldM w 1) dep <ₚ key := by
        rw [hkey]; have h := combinedKey_M (d := dep) (e := Z) hs1 (leZ O); rwa [addZ] at h
      have hlt2 : pairN (fieldM w 2) dep <ₚ key := by
        rw [hkey]; have h := combinedKey_M (d := dep) (e := Z) hs2 (leZ O); rwa [addZ] at h
      have hlt2s : pairN (fieldM w 2) (S dep) <ₚ key := by
        rw [hkey]; have h := combinedKey_M (d := dep) (e := O) hs2 (leR O); rwa [O, addS, addZ] at h
      refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
      · have r := (hq _).mp (ih _ hlt1); rw [fstPair, sndPair] at r; exact r ⟨a, b⟩
      · have r := (hq _).mp (ih _ hlt2); rw [fstPair, sndPair] at r; exact r ⟨a, b⟩
      · have r := (hq _).mp (ih _ hlt2s); rw [fstPair, sndPair] at r; exact r ⟨a, b⟩
    by_cases c3 : fieldM w 0 = lit 3
    · rw [ite_eq_left c3] at hw hcl ⊢; obtain ⟨_, h1⟩ := ite_one_iff.mp hw
      obtain ⟨a, b⟩ := (hsub 3 (by decide) c3).1 h1 hcl
      exact ⟨by rw [wfEM_rec, eSuccM, fieldM_node1_0, fieldM_node1_1]; peel_tag; exact ite_one_iff.mpr ⟨ite_eq_left rfl, a⟩,
             by rw [closedEM_succ]; exact b⟩
    rw [ite_eq_right c3] at hw hcl ⊢
    by_cases c4 : fieldM w 0 = lit 4
    · rw [ite_eq_left c4] at hw hcl ⊢
      obtain ⟨_, h12⟩ := ite_one_iff.mp hw; obtain ⟨h1, h2⟩ := ite_one_iff.mp h12
      obtain ⟨hc1, hc2⟩ := ite_one_iff.mp hcl
      obtain ⟨a1, b1⟩ := (hsub 4 (by decide) c4).1 h1 hc1
      obtain ⟨a2, b2⟩ := (hsub 4 (by decide) c4).2.1 h2 hc2
      exact ⟨by rw [wfEM_rec, eAddM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; exact ite_one_iff.mpr ⟨ite_eq_left rfl, ite_one_iff.mpr ⟨a1, a2⟩⟩,
             (closedEM_add _ _ _).mpr ⟨b1, b2⟩⟩
    rw [ite_eq_right c4] at hw hcl ⊢
    by_cases c5 : fieldM w 0 = lit 5
    · rw [ite_eq_left c5] at hw hcl ⊢
      obtain ⟨_, h12⟩ := ite_one_iff.mp hw; obtain ⟨h1, h2⟩ := ite_one_iff.mp h12
      obtain ⟨hc1, hc2⟩ := ite_one_iff.mp hcl
      obtain ⟨a1, b1⟩ := (hsub 5 (by decide) c5).1 h1 hc1
      obtain ⟨a2, b2⟩ := (hsub 5 (by decide) c5).2.1 h2 hc2
      exact ⟨by rw [wfEM_rec, eMulM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; exact ite_one_iff.mpr ⟨ite_eq_left rfl, ite_one_iff.mpr ⟨a1, a2⟩⟩,
             (closedEM_mul _ _ _).mpr ⟨b1, b2⟩⟩
    rw [ite_eq_right c5] at hw hcl ⊢
    by_cases c6 : fieldM w 0 = lit 6
    · rw [ite_eq_left c6] at hw hcl ⊢; obtain ⟨_, h2⟩ := ite_one_iff.mp hw
      obtain ⟨a, b⟩ := (hsub 6 (by decide) c6).2.2 h2 hcl
      exact ⟨by rw [wfEM_rec, eAbsM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; exact ite_one_iff.mpr ⟨ite_eq_left rfl, a⟩,
             by rw [closedEM_abs]; exact b⟩
    rw [ite_eq_right c6] at hw hcl ⊢
    by_cases c7 : fieldM w 0 = lit 7
    · rw [ite_eq_left c7] at hw; rw [c7]; peel_tag; rw [ite_one_iff.mp hw]
      exact ⟨by rw [wfEM_rec, eBotM, fieldM_node0_0]; peel_tag; exact ite_eq_left rfl, closedEM_bot dep⟩
    rw [ite_eq_right c7] at hw
    by_cases c8 : fieldM w 0 = lit 8
    · rw [ite_eq_left c8] at hw hcl ⊢
      obtain ⟨_, h12⟩ := ite_one_iff.mp hw; obtain ⟨h1, h2⟩ := ite_one_iff.mp h12
      obtain ⟨hc1, hc2⟩ := ite_one_iff.mp hcl
      obtain ⟨a1, b1⟩ := (hsub 8 (by decide) c8).1 h1 hc1
      obtain ⟨a2, b2⟩ := (hsub 8 (by decide) c8).2.1 h2 hc2
      exact ⟨by rw [wfEM_rec, eEqM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; exact ite_one_iff.mpr ⟨ite_eq_left rfl, ite_one_iff.mpr ⟨a1, a2⟩⟩,
             (closedEM_eq _ _ _).mpr ⟨b1, b2⟩⟩
    rw [ite_eq_right c8] at hw hcl ⊢
    by_cases c9 : fieldM w 0 = lit 9
    · rw [ite_eq_left c9] at hw hcl ⊢
      obtain ⟨_, h12⟩ := ite_one_iff.mp hw; obtain ⟨h1, h2⟩ := ite_one_iff.mp h12
      obtain ⟨hc1, hc2⟩ := ite_one_iff.mp hcl
      obtain ⟨a1, b1⟩ := (hsub 9 (by decide) c9).1 h1 hc1
      obtain ⟨a2, b2⟩ := (hsub 9 (by decide) c9).2.1 h2 hc2
      exact ⟨by rw [wfEM_rec, eApM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; exact ite_one_iff.mpr ⟨ite_eq_left rfl, ite_one_iff.mpr ⟨a1, a2⟩⟩,
             (closedEM_ap _ _ _).mpr ⟨b1, b2⟩⟩
    rw [ite_eq_right c9] at hw hcl ⊢
    by_cases c10 : fieldM w 0 = lit 10
    · rw [ite_eq_left c10] at hw hcl ⊢; obtain ⟨_, h1⟩ := ite_one_iff.mp hw
      obtain ⟨a, b⟩ := (hsub 10 (by decide) c10).1 h1 hcl
      exact ⟨by rw [wfEM_rec, eNegM, fieldM_node1_0, fieldM_node1_1]; peel_tag; exact ite_one_iff.mpr ⟨ite_eq_left rfl, a⟩,
             by rw [closedEM_neg]; exact b⟩
    rw [ite_eq_right c10] at hw hcl ⊢
    by_cases c11 : fieldM w 0 = lit 11
    · rw [ite_eq_left c11] at hw hcl ⊢
      obtain ⟨_, h12⟩ := ite_one_iff.mp hw; obtain ⟨h1, h2⟩ := ite_one_iff.mp h12
      obtain ⟨hc1, hc2⟩ := ite_one_iff.mp hcl
      obtain ⟨a1, b1⟩ := (hsub 11 (by decide) c11).1 h1 hc1
      obtain ⟨a2, b2⟩ := (hsub 11 (by decide) c11).2.1 h2 hc2
      exact ⟨by rw [wfEM_rec, eConjM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; exact ite_one_iff.mpr ⟨ite_eq_left rfl, ite_one_iff.mpr ⟨a1, a2⟩⟩,
             (closedEM_conj _ _ _).mpr ⟨b1, b2⟩⟩
    rw [ite_eq_right c11] at hw hcl ⊢
    by_cases c12 : fieldM w 0 = lit 12
    · rw [ite_eq_left c12] at hw hcl ⊢; obtain ⟨_, h2⟩ := ite_one_iff.mp hw
      obtain ⟨a, b⟩ := (hsub 12 (by decide) c12).2.2 h2 hcl
      exact ⟨by rw [wfEM_rec, eAllM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; exact ite_one_iff.mpr ⟨ite_eq_left rfl, a⟩,
             by rw [closedEM_all]; exact b⟩
    rw [ite_eq_right c12] at hw; exact False.elim (zeroNeOne hw)) (pairN e d)
  have r := (hq (pairN e d)).mp hall
  rw [fstPair, sndPair] at r
  exact r ⟨hwf, hc⟩

/-- **Fundamental substitution commutation in arbitrary PRA models:**
for any closed renaming `ρ`, painting commutes with de Bruijn `plugM` on ALL `a, t, d : M`! -/
theorem paintEM_plug {ρ : M} (hρ : closedRenM ρ = O) (t d a : M) :
    paintEM ρ (plugM t d a) = plugM (paintEM ρ t) d (paintEM ρ a) := by
  let q : PR 2 :=
    let key := PR.proj 0
    let ρ' := one Aperture.Code.first (.proj 1)
    let t' := one Aperture.Code.second (.proj 1)
    let lhs := two paintPR (two plugPR key t') ρ'
    let rhs := two plugPR (pair (two paintPR (one Aperture.Code.first key) ρ') (one Aperture.Code.second key))
      (two paintPR t' ρ')
    eqIf lhs rhs .zero (inc .zero)
  have hq : ∀ key : M, at2 q key (pairN ρ t) = Z ↔
      paintEM ρ (plugM t (G key) (F key)) = plugM (paintEM ρ t) (G key) (paintEM ρ (F key)) := by
    intro key; unfold at2 q
    have hp0 : push key (push (pairN ρ t) Fin.elim0) 0 = key := rfl
    have hp1 : push key (push (pairN ρ t) Fin.elim0) 1 = pairN ρ t := rfl
    have hlhs : eval (two paintPR (two plugPR (.proj 0) (one Aperture.Code.second (.proj 1)))
        (one Aperture.Code.first (.proj 1)))
        (push key (push (pairN ρ t) Fin.elim0)) = paintEM ρ (plugM t (G key) (F key)) := by
      rw [twoE, twoE, oneE, oneE, Equations.proj, Equations.proj, hp0, hp1, fE, gE, fstPair, sndPair]
      unfold paintEM plugM; rw [StockPairRaw.pair_eta]
    have hrhs : eval (two plugPR (pair (two paintPR (one Aperture.Code.first (.proj 0))
        (one Aperture.Code.first (.proj 1)))
        (one Aperture.Code.second (.proj 0)))
        (two paintPR (one Aperture.Code.second (.proj 1)) (one Aperture.Code.first (.proj 1))))
        (push key (push (pairN ρ t) Fin.elim0)) = plugM (paintEM ρ t) (G key) (paintEM ρ (F key)) := by
      simp only [twoE, pairE, oneE, Equations.proj, hp0, hp1, fE, gE, fstPair, sndPair]; rfl
    by_cases h : paintEM ρ (plugM t (G key) (F key)) = plugM (paintEM ρ t) (G key) (paintEM ρ (F key))
    · rw [eqIfSame _ _ _ _ _ (by rw [hlhs, hrhs]; exact h), Equations.zero]
      exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [hlhs, hrhs]; exact h), incE, Equations.zero]
      exact ⟨fun ez => False.elim (Equations.nz Z ez), fun he => False.elim (h he)⟩
  have hall := strong_induction q (pairN ρ t) (fun key ih => by
    rw [hq]
    let w := F key; let dep := G key
    have hkey : key = pairN w dep := (StockPairRaw.pair_eta key).symm
    change paintEM ρ (plugM t dep w) = plugM (paintEM ρ t) dep (paintEM ρ w)
    rw [plugM_rec t dep w, paintEM_rec ρ w]
    by_cases c0 : fieldM w 0 = lit 0
    · rw [c0]; peel_tag
      rw [paintEM_rec ρ w, c0]; peel_tag
      obtain ⟨hwl, hcl0⟩ := closed_wf_renLookupM hρ (fieldM w 1) (fieldM w 2)
      exact (plugM_of_closed_wf hwl (closedEM_mono (leZ dep) hcl0)).symm
    by_cases c1 : fieldM w 0 = lit 1
    · rw [c1]; peel_tag
      by_cases he : fieldM w 1 = dep
      · rw [ite_eq_left he, plugM_rec (paintEM ρ t) dep w, c1]; peel_tag; rw [ite_eq_left he]
      · rw [ite_eq_right he, paintEM_rec ρ w, c1]; peel_tag
        rw [plugM_rec (paintEM ρ t) dep w, c1]; peel_tag; rw [ite_eq_right he]
    have hsub : ∀ (k : Nat), 2 ≤ k → fieldM w 0 = lit k →
        paintEM ρ (plugM t dep (fieldM w 1)) = plugM (paintEM ρ t) dep (paintEM ρ (fieldM w 1)) ∧
        paintEM ρ (plugM t dep (fieldM w 2)) = plugM (paintEM ρ t) dep (paintEM ρ (fieldM w 2)) ∧
        paintEM ρ (plugM t (S dep) (fieldM w 2)) = plugM (paintEM ρ t) (S dep) (paintEM ρ (fieldM w 2)) := by
      intro k hk htk
      have ⟨hs1, hs2⟩ := fieldM_slack_M (w := w) (by rw [htk]; exact lit_le_of_nat hk)
      have hlt1 : pairN (fieldM w 1) dep <ₚ key := by
        rw [hkey]; have h := combinedKey_M (d := dep) (e := Z) hs1 (leZ O); rwa [addZ] at h
      have hlt2 : pairN (fieldM w 2) dep <ₚ key := by
        rw [hkey]; have h := combinedKey_M (d := dep) (e := Z) hs2 (leZ O); rwa [addZ] at h
      have hlt2s : pairN (fieldM w 2) (S dep) <ₚ key := by
        rw [hkey]; have h := combinedKey_M (d := dep) (e := O) hs2 (leR O); rwa [O, addS, addZ] at h
      refine ⟨?_, ?_, ?_⟩
      · have r := (hq _).mp (ih _ hlt1); rwa [fstPair, sndPair] at r
      · have r := (hq _).mp (ih _ hlt2); rwa [fstPair, sndPair] at r
      · have r := (hq _).mp (ih _ hlt2s); rwa [fstPair, sndPair] at r
    rw [ite_eq_right c0, ite_eq_right c1]
    by_cases c3 : fieldM w 0 = lit 3
    · rw [ite_eq_left c3, ite_eq_left c3, paintEM_succ, (hsub 3 (by decide) c3).1,
        plugM_rec (paintEM ρ t) dep (eSuccM _)]
      simp only [eSuccM, fieldM_node1_0, fieldM_node1_1]; peel_tag; rw [ite_true]
    rw [ite_eq_right c3, ite_eq_right c3]
    by_cases c4 : fieldM w 0 = lit 4
    · rw [ite_eq_left c4, ite_eq_left c4, paintEM_add, (hsub 4 (by decide) c4).1, (hsub 4 (by decide) c4).2.1,
        plugM_rec (paintEM ρ t) dep (eAddM _ _)]
      simp only [eAddM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; rw [ite_true]
    rw [ite_eq_right c4, ite_eq_right c4]
    by_cases c5 : fieldM w 0 = lit 5
    · rw [ite_eq_left c5, ite_eq_left c5, paintEM_mul, (hsub 5 (by decide) c5).1, (hsub 5 (by decide) c5).2.1,
        plugM_rec (paintEM ρ t) dep (eMulM _ _)]
      simp only [eMulM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; rw [ite_true]
    rw [ite_eq_right c5, ite_eq_right c5]
    by_cases c6 : fieldM w 0 = lit 6
    · rw [ite_eq_left c6, ite_eq_left c6, paintEM_abs, (hsub 6 (by decide) c6).2.2,
        plugM_rec (paintEM ρ t) dep (eAbsM _ _)]
      simp only [eAbsM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; rw [ite_true]
    rw [ite_eq_right c6, ite_eq_right c6]
    by_cases c8 : fieldM w 0 = lit 8
    · rw [ite_eq_left c8, ite_eq_left c8, paintEM_eq, (hsub 8 (by decide) c8).1, (hsub 8 (by decide) c8).2.1,
        plugM_rec (paintEM ρ t) dep (eEqM _ _)]
      simp only [eEqM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; rw [ite_true]
    rw [ite_eq_right c8, ite_eq_right c8]
    by_cases c9 : fieldM w 0 = lit 9
    · rw [ite_eq_left c9, ite_eq_left c9, paintEM_ap, (hsub 9 (by decide) c9).1, (hsub 9 (by decide) c9).2.1,
        plugM_rec (paintEM ρ t) dep (eApM _ _)]
      simp only [eApM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; rw [ite_true]
    rw [ite_eq_right c9, ite_eq_right c9]
    by_cases c10 : fieldM w 0 = lit 10
    · rw [ite_eq_left c10, ite_eq_left c10, paintEM_neg, (hsub 10 (by decide) c10).1,
        plugM_rec (paintEM ρ t) dep (eNegM _)]
      simp only [eNegM, fieldM_node1_0, fieldM_node1_1]; peel_tag; rw [ite_true]
    rw [ite_eq_right c10, ite_eq_right c10]
    by_cases c11 : fieldM w 0 = lit 11
    · rw [ite_eq_left c11, ite_eq_left c11, paintEM_conj, (hsub 11 (by decide) c11).1, (hsub 11 (by decide) c11).2.1,
        plugM_rec (paintEM ρ t) dep (eConjM _ _)]
      simp only [eConjM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; rw [ite_true]
    rw [ite_eq_right c11, ite_eq_right c11]
    by_cases c12 : fieldM w 0 = lit 12
    · rw [ite_eq_left c12, ite_eq_left c12, paintEM_all, (hsub 12 (by decide) c12).2.2,
        plugM_rec (paintEM ρ t) dep (eAllM _ _)]
      simp only [eAllM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; rw [ite_true]
    rw [ite_eq_right c12, ite_eq_right c12]
    rw [paintEM_rec ρ w, ite_eq_right c0, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5,
      ite_eq_right c6, ite_eq_right c8, ite_eq_right c9, ite_eq_right c10, ite_eq_right c11,
      ite_eq_right c12]
    rw [plugM_rec (paintEM ρ t) dep w, ite_eq_right c1, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5,
      ite_eq_right c6, ite_eq_right c8, ite_eq_right c9, ite_eq_right c10, ite_eq_right c11,
      ite_eq_right c12]) (pairN a d)
  have r := (hq (pairN a d)).mp hall
  rwa [fstPair, sndPair] at r

/-- Extending a renaming `ρ` at a fresh nominal `n ≥ roofM a` does not change `paintEM ρ a`. -/
theorem paintEM_extend_fresh {a s n v ρ : M} (hfr : roofM a ≤ₚ n) :
    paintEM (consN (bindM s n v) ρ) a = paintEM ρ a := by
  let cfg := pairN ρ (pairN (pairN s n) v)
  let q : PR 2 :=
    let w := PR.proj 0
    let ρ' := one Aperture.Code.first (.proj 1)
    let snv := one Aperture.Code.second (.proj 1)
    let s' := one Aperture.Code.first (one Aperture.Code.first snv)
    let n' := one Aperture.Code.second (one Aperture.Code.first snv)
    let v' := one Aperture.Code.second snv
    chooseZero (sub (one roofPR w) n')
      (eqIf (two paintPR w (pushPR (pNode3 22 s' n' v') ρ')) (two paintPR w ρ') .zero (inc .zero))
      .zero
  have hq : ∀ w : M, at2 q w cfg = Z ↔
      (roofM w ≤ₚ n → paintEM (consN (bindM s n v) ρ) w = paintEM ρ w) := by
    intro w; unfold at2 q
    have hp0 : push w (push cfg Fin.elim0) 0 = w := rfl
    have hp1 : push w (push cfg Fin.elim0) 1 = cfg := rfl
    simp only [chooseE, subE, oneE, Equations.proj, Equations.zero, hp0, hp1, fE, gE, cfg, fstPair, sndPair]
    change cond (roofM w ⊖ₚ n) _ Z = Z ↔ _
    have hρ' : eval (one Aperture.Code.first (.proj 1)) (push w (push cfg Fin.elim0)) = ρ := by
      rw [oneE, Equations.proj, hp1, fE, fstPair]
    have hbd : eval (pNode3 22 (one Aperture.Code.first (one Aperture.Code.first (one Aperture.Code.second (.proj 1))))
        (one Aperture.Code.second (one Aperture.Code.first (one Aperture.Code.second (.proj 1))))
        (one Aperture.Code.second (one Aperture.Code.second (.proj 1))))
        (push w (push cfg Fin.elim0)) = bindM s n v := by
      simp only [pNode3E, oneE, Equations.proj, hp1, fE, gE, cfg, fstPair, sndPair]; rfl
    by_cases h1 : roofM w ≤ₚ n
    · rw [h1, condZ]
      by_cases h2 : paintEM (consN (bindM s n v) ρ) w = paintEM ρ w
      · rw [eqIfSame _ _ _ _ _ (by rw [twoE, twoE, push_model, hρ', hbd, Equations.proj, hp0]; exact h2),
          Equations.zero]
        exact ⟨fun _ _ => h2, fun _ => rfl⟩
      · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, twoE, push_model, hρ', hbd, Equations.proj, hp0]; exact h2),
          incE, Equations.zero]
        exact ⟨fun ez => False.elim (Equations.nz Z ez), fun f => False.elim (h2 (f h1))⟩
    · rw [condNZ h1]; exact ⟨fun _ h => False.elim (h1 h), fun _ => rfl⟩
  have hall := strong_induction q cfg (fun w ih => by
    rw [hq]; intro hr
    rw [roofM_rec] at hr; rw [paintEM_rec (consN (bindM s n v) ρ) w, paintEM_rec ρ w]
    by_cases c0 : fieldM w 0 = lit 0
    · simp only [ite_eq_left c0] at hr ⊢
      rw [renLookupM_cons]
      have hne : pairN s n ≠ pairN (fieldM w 1) (fieldM w 2) := fun heq => by
        have hn : n = fieldM w 2 := by
          have := congrArg G heq; rwa [sndPair, sndPair] at this
        rw [← hn] at hr; exact lt_not_le hr (leR n)
      rw [ite_eq_right hne]
    simp only [ite_eq_right c0] at hr ⊢
    have hnz : w ≠ Z := fun ez => c0 (by rw [ez, fieldM_Z, lit_zero])
    have ih1 := (hq _).mp (ih _ (fieldM_lt_any hnz 1))
    have ih2 := (hq _).mp (ih _ (fieldM_lt_any hnz 2))
    by_cases c3 : fieldM w 0 = lit 3
    · simp only [ite_eq_left c3] at hr ⊢; rw [ih1 hr]
    simp only [ite_eq_right c3] at hr ⊢
    by_cases c4 : fieldM w 0 = lit 4
    · simp only [ite_eq_left c4] at hr ⊢; obtain ⟨r1, r2⟩ := maxM_le_iff.mp hr; rw [ih1 r1, ih2 r2]
    simp only [ite_eq_right c4] at hr ⊢
    by_cases c5 : fieldM w 0 = lit 5
    · simp only [ite_eq_left c5] at hr ⊢; obtain ⟨r1, r2⟩ := maxM_le_iff.mp hr; rw [ih1 r1, ih2 r2]
    simp only [ite_eq_right c5] at hr ⊢
    by_cases c6 : fieldM w 0 = lit 6
    · simp only [ite_eq_left c6] at hr ⊢; rw [ih2 hr]
    simp only [ite_eq_right c6] at hr ⊢
    by_cases c8 : fieldM w 0 = lit 8
    · simp only [ite_eq_left c8] at hr ⊢; obtain ⟨r1, r2⟩ := maxM_le_iff.mp hr; rw [ih1 r1, ih2 r2]
    simp only [ite_eq_right c8] at hr ⊢
    by_cases c9 : fieldM w 0 = lit 9
    · simp only [ite_eq_left c9] at hr ⊢; obtain ⟨r1, r2⟩ := maxM_le_iff.mp hr; rw [ih1 r1, ih2 r2]
    simp only [ite_eq_right c9] at hr ⊢
    by_cases c10 : fieldM w 0 = lit 10
    · simp only [ite_eq_left c10] at hr ⊢; rw [ih1 hr]
    simp only [ite_eq_right c10] at hr ⊢
    by_cases c11 : fieldM w 0 = lit 11
    · simp only [ite_eq_left c11] at hr ⊢; obtain ⟨r1, r2⟩ := maxM_le_iff.mp hr; rw [ih1 r1, ih2 r2]
    simp only [ite_eq_right c11] at hr ⊢
    by_cases c12 : fieldM w 0 = lit 12
    · simp only [ite_eq_left c12] at hr ⊢; rw [ih2 hr]
    simp only [ite_eq_right c12]) a
  exact (hq a).mp hall hfr

def paintSignedPR : PR 2 :=
  pushPR (field (.proj 0) 0) (pushPR (two paintPR (field (.proj 0) 1) (.proj 1)) .zero)

def paintSignedM (ρ s : M) : M := at2 paintSignedPR s ρ

def paintBrPR : PR 2 := mapVec paintSignedPR
def paintBrM (ρ F : M) : M := at2 paintBrPR F ρ

theorem paintSignedM_pos (ρ a : M) : paintSignedM ρ (sPosM a) = sPosM (paintEM ρ a) := by
  unfold paintSignedM paintSignedPR at2
  have hp0 : push (sPosM a) (push ρ Fin.elim0) 0 = sPosM a := rfl
  have hp1 : push (sPosM a) (push ρ Fin.elim0) 1 = ρ := rfl
  rw [push_model, push_model, fieldE, twoE, fieldE, Equations.proj, Equations.proj, Equations.zero,
    hp0, hp1, sPosM, fieldM_node1_0, fieldM_node1_1]; rfl

theorem paintSignedM_neg (ρ a : M) : paintSignedM ρ (sNegM a) = sNegM (paintEM ρ a) := by
  unfold paintSignedM paintSignedPR at2
  have hp0 : push (sNegM a) (push ρ Fin.elim0) 0 = sNegM a := rfl
  have hp1 : push (sNegM a) (push ρ Fin.elim0) 1 = ρ := rfl
  rw [push_model, push_model, fieldE, twoE, fieldE, Equations.proj, Equations.proj, Equations.zero,
    hp0, hp1, sNegM, fieldM_node1_0, fieldM_node1_1]; rfl

theorem paintBrM_Z (ρ : M) : paintBrM ρ Z = Z := mapVec_Z paintSignedPR ρ

theorem paintBrM_cons (ρ s F : M) :
    paintBrM ρ (consN s F) = consN (paintSignedM ρ s) (paintBrM ρ F) :=
  mapVec_cons paintSignedPR s F ρ

theorem paintBrM_len (ρ F : M) : at1 lenPR (paintBrM ρ F) = at1 lenPR F :=
  mapVec_len paintSignedPR F ρ

theorem valAtM_paintBrM (ρ : M) {F i : M} (hlt : i <ₚ at1 lenPR F) :
    valAtM i (paintBrM ρ F) = paintSignedM ρ (valAtM i F) := by
  have htail : ∀ k : M, run tailPR k (paintBrM ρ F) = paintBrM ρ (run tailPR k F) := by
    refine Model.induction (fun k => run tailPR k (paintBrM ρ F) = paintBrM ρ (run tailPR k F))
      (by unfold paintBrM run; pra_matrix) ?_ ?_
    · rw [runZ, runZ]
    · intro k ih
      rw [runS, runS, ih, tail_model, tail_model]
      by_cases hz : run tailPR k F = Z
      · rw [hz, paintBrM_Z, tail_zero, paintBrM_Z]
      · conv => lhs; rw [← cons_eta (run tailPR k F) hz, paintBrM_cons, tailCons]
  rw [valAtM, valAtM, htail i]
  have hnz : run tailPR i F ≠ Z := run_tail_ne_zero hlt
  conv => lhs; rw [← cons_eta (run tailPR i F) hnz, paintBrM_cons, headCons]

theorem memM_paintBrM (ρ : M) {s F : M} (hm : memM s F = O) :
    memM (paintSignedM ρ s) (paintBrM ρ F) = O := by
  obtain ⟨hlt, hv⟩ := firstSlot_hit hm
  have hlt' : firstSlotM s F <ₚ at1 lenPR (paintBrM ρ F) := by rwa [paintBrM_len]
  have hv' : valAtM (firstSlotM s F) (paintBrM ρ F) = paintSignedM ρ s := by
    rw [valAtM_paintBrM ρ hlt, hv]
  -- memM of valAtM i xs = O whenever i < len xs
  have hmem_val : ∀ (xs i : M), i <ₚ at1 lenPR xs → memM (valAtM i xs) xs = O := by
    intro xs i hi
    have hstep : ∀ (k : M), k ≤ₚ i → memM (valAtM i xs) (run tailPR (i ⊖ₚ k) xs) = O := by
      refine Model.induction (fun k => k ≤ₚ i → memM (valAtM i xs) (run tailPR (i ⊖ₚ k) xs) = O)
        (by unfold LEq memM valAtM run; pra_matrix) ?_ ?_
      · intro _
        rw [subZ]
        have hnz : run tailPR i xs ≠ Z := run_tail_ne_zero hi
        conv => lhs; arg 2; rw [← cons_eta (run tailPR i xs) hnz]
        rw [memM_cons, valAtM, ite_eq_left rfl]
      · intro k ih hSk
        have hk : k ≤ₚ i := leTrans (leStep k) hSk
        have hne : i ⊖ₚ k ≠ Z := fun ez => lt_not_le hSk ez
        have hpred : i ⊖ₚ k = S (i ⊖ₚ S k) := by rw [subS]; exact (pos hne).symm
        have hih := ih hk
        rw [hpred, runS, tail_model] at hih
        have hnz : run tailPR (i ⊖ₚ S k) xs ≠ Z :=
          run_tail_ne_zero (leTrans (leSucc (sub_le_self_M _ _)) hi)
        conv => lhs; arg 2; rw [← cons_eta (run tailPR (i ⊖ₚ S k) xs) hnz]
        exact memM_cons_tail hih
    have hfin := hstep i (leR i)
    rwa [subSelf, runZ] at hfin
  rw [← hv']; exact hmem_val _ _ hlt'

theorem paintBrM_extend_fresh {F s n v ρ : M} (hfr : brRoofM F ≤ₚ n) :
    paintBrM (consN (bindM s n v) ρ) F = paintBrM ρ F := by
  let cfg := pairN ρ (pairN (pairN s n) v)
  let q : PR 2 :=
    let w := PR.proj 0
    let ρ' := one Aperture.Code.first (.proj 1)
    let snv := one Aperture.Code.second (.proj 1)
    let s' := one Aperture.Code.first (one Aperture.Code.first snv)
    let n' := one Aperture.Code.second (one Aperture.Code.first snv)
    let v' := one Aperture.Code.second snv
    chooseZero (sub (one brRoofPR w) n')
      (eqIf (two paintBrPR w (pushPR (pNode3 22 s' n' v') ρ')) (two paintBrPR w ρ') .zero (inc .zero))
      .zero
  have hq : ∀ w : M, at2 q w cfg = Z ↔
      (brRoofM w ≤ₚ n → paintBrM (consN (bindM s n v) ρ) w = paintBrM ρ w) := by
    intro w; unfold at2 q
    have hp0 : push w (push cfg Fin.elim0) 0 = w := rfl
    have hp1 : push w (push cfg Fin.elim0) 1 = cfg := rfl
    simp only [chooseE, subE, oneE, Equations.proj, Equations.zero, hp0, hp1, fE, gE, cfg, fstPair, sndPair]
    change cond (brRoofM w ⊖ₚ n) _ Z = Z ↔ _
    have hρ' : eval (one Aperture.Code.first (.proj 1)) (push w (push cfg Fin.elim0)) = ρ := by
      rw [oneE, Equations.proj, hp1, fE, fstPair]
    have hbd : eval (pNode3 22 (one Aperture.Code.first (one Aperture.Code.first (one Aperture.Code.second (.proj 1))))
        (one Aperture.Code.second (one Aperture.Code.first (one Aperture.Code.second (.proj 1))))
        (one Aperture.Code.second (one Aperture.Code.second (.proj 1))))
        (push w (push cfg Fin.elim0)) = bindM s n v := by
      simp only [pNode3E, oneE, Equations.proj, hp1, fE, gE, cfg, fstPair, sndPair]; rfl
    by_cases h1 : brRoofM w ≤ₚ n
    · rw [h1, condZ]
      by_cases h2 : paintBrM (consN (bindM s n v) ρ) w = paintBrM ρ w
      · rw [eqIfSame _ _ _ _ _ (by rw [twoE, twoE, push_model, hρ', hbd, Equations.proj, hp0]; exact h2),
          Equations.zero]
        exact ⟨fun _ _ => h2, fun _ => rfl⟩
      · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, twoE, push_model, hρ', hbd, Equations.proj, hp0]; exact h2),
          incE, Equations.zero]
        exact ⟨fun ez => False.elim (Equations.nz Z ez), fun f => False.elim (h2 (f h1))⟩
    · rw [condNZ h1]; exact ⟨fun _ h => False.elim (h1 h), fun _ => rfl⟩
  have hall := strong_induction q cfg (fun w ih => by
    rw [hq]; intro hr
    by_cases hz : w = Z
    · rw [hz, paintBrM_Z, paintBrM_Z]
    · have htl : Aperture.PRA.tail w <ₚ w := tail_lt_of_ne_zero hz
      rw [← cons_eta w hz, brRoofM_cons] at hr
      obtain ⟨hr1, hr2⟩ := maxM_le_iff.mp hr
      rw [← cons_eta w hz, paintBrM_cons, paintBrM_cons, (hq _).mp (ih _ htl) hr2]
      congr 1
      unfold paintSignedM paintSignedPR at2
      have ha0 : push (Aperture.PRA.head w) (push (consN (bindM s n v) ρ) Fin.elim0) 0 = Aperture.PRA.head w := rfl
      have ha1 : push (Aperture.PRA.head w) (push (consN (bindM s n v) ρ) Fin.elim0) 1 = consN (bindM s n v) ρ := rfl
      have hb0 : push (Aperture.PRA.head w) (push ρ Fin.elim0) 0 = Aperture.PRA.head w := rfl
      have hb1 : push (Aperture.PRA.head w) (push ρ Fin.elim0) 1 = ρ := rfl
      simp only [push_model, fieldE, twoE, Equations.proj, Equations.zero, ha0, ha1, hb0, hb1]
      exact congrArg (fun u => consN (fieldM (Aperture.PRA.head w) 0) (consN u Z))
        (paintEM_extend_fresh hr1)) F
  exact (hq F).mp hall hfr

/-! ### Renaming composition (`compRenPR`) and idempotence of empty renaming `Z` -/

theorem paintEM_wf_Z {e : M} (hw : wfEM e = O) : paintEM Z e = e := by
  let q : PR 1 :=
    chooseZero (eqIf (one wfEPR (.proj 0)) (inc .zero) (inc .zero) .zero) .zero
      (eqIf (two paintPR (.proj 0) .zero) (.proj 0) .zero (inc .zero))
  have hq : ∀ w : M, at1 q w = Z ↔ (wfEM w = O → paintEM Z w = w) := by
    intro w; unfold at1 q
    have hp0 : push w Fin.elim0 0 = w := rfl
    rw [chooseE]
    by_cases h1 : wfEM w = O
    · rw [eqIfSame _ _ _ _ _ (by rw [oneE, Equations.proj, hp0, incE, Equations.zero]; exact h1),
        incE, Equations.zero, condS]
      by_cases h2 : paintEM Z w = w
      · rw [eqIfSame _ _ _ _ _ (by rw [twoE, Equations.proj, Equations.zero, hp0]; exact h2),
          Equations.zero]
        exact ⟨fun _ _ => h2, fun _ => rfl⟩
      · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, Equations.proj, Equations.zero, hp0]; exact h2),
          incE, Equations.zero]
        exact ⟨fun ez => False.elim (Equations.nz Z ez), fun f => False.elim (h2 (f h1))⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [oneE, Equations.proj, hp0, incE, Equations.zero]; exact h1),
        Equations.zero, condZ]
      exact ⟨fun _ h => False.elim (h1 h), fun _ => rfl⟩
  have hall := strong_induction (one q (.proj 0)) Z (fun w ih => by
    have hrw : ∀ x : M, at2 (one q (.proj 0)) x Z = at1 q x := fun x => by
      unfold at2 at1; rw [oneE, Equations.proj]; rfl
    rw [hrw, hq]; intro hwf
    rw [wfEM_rec] at hwf; rw [paintEM_rec]
    by_cases c0 : fieldM w 0 = lit 0
    · rw [ite_eq_left c0] at hwf ⊢
      rw [renLookupM_Z, ← ite_one_iff.mp hwf]
    rw [ite_eq_right c0] at hwf ⊢
    have hnz : w ≠ Z := fun ez => c0 (by rw [ez, fieldM_Z, lit_zero])
    have ih1 := (hq _).mp ((hrw _ ▸ ih _ (fieldM_lt_any hnz 1)))
    have ih2 := (hq _).mp ((hrw _ ▸ ih _ (fieldM_lt_any hnz 2)))
    by_cases c1 : fieldM w 0 = lit 1
    · rw [c1]; peel_tag
    rw [ite_eq_right c1] at hwf
    by_cases c2 : fieldM w 0 = lit 2
    · rw [c2]; peel_tag
    rw [ite_eq_right c2] at hwf
    by_cases c3 : fieldM w 0 = lit 3
    · rw [ite_eq_left c3] at hwf ⊢; obtain ⟨he, h1⟩ := ite_one_iff.mp hwf
      rw [ih1 h1, ← ite_one_iff.mp he]
    rw [ite_eq_right c3] at hwf ⊢
    by_cases c4 : fieldM w 0 = lit 4
    · rw [ite_eq_left c4] at hwf ⊢
      obtain ⟨he, h12⟩ := ite_one_iff.mp hwf; obtain ⟨h1, h2⟩ := ite_one_iff.mp h12
      rw [ih1 h1, ih2 h2, ← ite_one_iff.mp he]
    rw [ite_eq_right c4] at hwf ⊢
    by_cases c5 : fieldM w 0 = lit 5
    · rw [ite_eq_left c5] at hwf ⊢
      obtain ⟨he, h12⟩ := ite_one_iff.mp hwf; obtain ⟨h1, h2⟩ := ite_one_iff.mp h12
      rw [ih1 h1, ih2 h2, ← ite_one_iff.mp he]
    rw [ite_eq_right c5] at hwf ⊢
    by_cases c6 : fieldM w 0 = lit 6
    · rw [ite_eq_left c6] at hwf ⊢; obtain ⟨he, h2⟩ := ite_one_iff.mp hwf
      rw [ih2 h2, ← ite_one_iff.mp he]
    rw [ite_eq_right c6] at hwf ⊢
    by_cases c7 : fieldM w 0 = lit 7
    · rw [c7]; peel_tag
    rw [ite_eq_right c7] at hwf
    by_cases c8 : fieldM w 0 = lit 8
    · rw [ite_eq_left c8] at hwf ⊢
      obtain ⟨he, h12⟩ := ite_one_iff.mp hwf; obtain ⟨h1, h2⟩ := ite_one_iff.mp h12
      rw [ih1 h1, ih2 h2, ← ite_one_iff.mp he]
    rw [ite_eq_right c8] at hwf ⊢
    by_cases c9 : fieldM w 0 = lit 9
    · rw [ite_eq_left c9] at hwf ⊢
      obtain ⟨he, h12⟩ := ite_one_iff.mp hwf; obtain ⟨h1, h2⟩ := ite_one_iff.mp h12
      rw [ih1 h1, ih2 h2, ← ite_one_iff.mp he]
    rw [ite_eq_right c9] at hwf ⊢
    by_cases c10 : fieldM w 0 = lit 10
    · rw [ite_eq_left c10] at hwf ⊢; obtain ⟨he, h1⟩ := ite_one_iff.mp hwf
      rw [ih1 h1, ← ite_one_iff.mp he]
    rw [ite_eq_right c10] at hwf ⊢
    by_cases c11 : fieldM w 0 = lit 11
    · rw [ite_eq_left c11] at hwf ⊢
      obtain ⟨he, h12⟩ := ite_one_iff.mp hwf; obtain ⟨h1, h2⟩ := ite_one_iff.mp h12
      rw [ih1 h1, ih2 h2, ← ite_one_iff.mp he]
    rw [ite_eq_right c11] at hwf ⊢
    by_cases c12 : fieldM w 0 = lit 12
    · rw [ite_eq_left c12] at hwf ⊢; obtain ⟨he, h2⟩ := ite_one_iff.mp hwf
      rw [ih2 h2, ← ite_one_iff.mp he]
    rw [ite_eq_right c12] at hwf; exact False.elim (zeroNeOne hwf)) e
  have hrw : at2 (one q (.proj 0)) e Z = at1 q e := by unfold at2 at1; rw [oneE, Equations.proj]; rfl
  exact (hq e).mp (hrw ▸ hall) hw

def paintBindPR : PR 2 :=
  pNode3 22 (field (.proj 0) 1) (field (.proj 0) 2) (two paintPR (field (.proj 0) 3) (.proj 1))

def compRenPR : PR 2 :=
  two appPR (two (mapVec paintBindPR) (.proj 1) (.proj 0)) (.proj 0)

def compRenM (σ ρ : M) : M := at2 compRenPR σ ρ

theorem compRenM_Z_right (σ : M) : compRenM σ Z = σ := by
  unfold compRenM compRenPR at2
  have hp0 : push σ (push Z Fin.elim0) 0 = σ := rfl
  have hp1 : push σ (push Z Fin.elim0) 1 = Z := rfl
  rw [twoE, twoE, Equations.proj, Equations.proj, hp0, hp1, app_exact, mapVec_Z, app_zero]

theorem compRenM_cons_right (σ b ρ : M) :
    compRenM σ (consN b ρ) =
      consN (bindM (fieldM b 1) (fieldM b 2) (paintEM σ (fieldM b 3))) (compRenM σ ρ) := by
  unfold compRenM compRenPR at2
  have hp0 : push σ (push (consN b ρ) Fin.elim0) 0 = σ := rfl
  have hp1 : push σ (push (consN b ρ) Fin.elim0) 1 = consN b ρ := rfl
  have hp0' : push σ (push ρ Fin.elim0) 0 = σ := rfl
  have hp1' : push σ (push ρ Fin.elim0) 1 = ρ := rfl
  rw [twoE, twoE, Equations.proj, Equations.proj, hp0, hp1, app_exact, mapVec_cons, app_cons,
    twoE, twoE, Equations.proj, Equations.proj, hp0', hp1', app_exact]
  congr 1
  unfold paintBindPR at2
  have ha0 : push b (push σ Fin.elim0) 0 = b := rfl
  have ha1 : push b (push σ Fin.elim0) 1 = σ := rfl
  rw [pNode3E, fieldE, fieldE, twoE, fieldE, Equations.proj, Equations.proj, ha0, ha1]; rfl

private theorem closedRenM_cons_raw (b ρ : M) :
    closedRenM (consN b ρ) = O ↔ wfEM (fieldM b 3) = O ∧ closedEM (fieldM b 3) Z = O ∧ closedRenM ρ = O := by
  have heq : ∀ w : M, closedRenM w =
      foldrM (pAnd (two termOkPR .zero (field (.proj 0) 3)) (.proj 1)) w O := by
    intro w; unfold closedRenM closedRenPR at1
    rw [twoE, Equations.proj, incE, Equations.zero]; rfl
  rw [heq, foldrM_cons, ← heq]
  unfold at2
  have hp0 : push b (push (closedRenM ρ) Fin.elim0) 0 = b := rfl
  have hp1 : push b (push (closedRenM ρ) Fin.elim0) 1 = closedRenM ρ := rfl
  rw [pAndE, twoE, fieldE, Equations.proj, Equations.proj, Equations.zero, hp0, hp1,
    ite_one_iff, termOkM_iff]
  exact ⟨fun ⟨⟨a, c⟩, d⟩ => ⟨a, c, d⟩, fun ⟨a, c, d⟩ => ⟨⟨a, c⟩, d⟩⟩

private theorem renLookupM_cons_raw (b ρ s n : M) :
    renLookupM (consN b ρ) s n =
      if pairN (fieldM b 1) (fieldM b 2) = pairN s n then fieldM b 3 else renLookupM ρ s n := by
  rw [renLookupM, lookupPR, appendAt_eq]
  let w := consN b ρ
  let tb := at2 (tableAt lookupStep) w (pairN s n)
  change at3 lookupStep w tb (pairN s n) = _
  unfold at3 lookupStep
  have hp0 : push w (push tb (push (pairN s n) Fin.elim0)) 0 = w := rfl
  have hp1 : push w (push tb (push (pairN s n) Fin.elim0)) 1 = tb := rfl
  have hp2 : push w (push tb (push (pairN s n) Fin.elim0)) 2 = pairN s n := rfl
  have hhd : eval (one Aperture.Code.first (one pred (.proj 0))) (push w (push tb (push (pairN s n) Fin.elim0))) = b := by
    rw [oneE, onePredE, Equations.proj, hp0, fE]; change F (Aperture.PRA.P (S (pairN b ρ))) = _
    rw [predS, fstPair]
  have htl : eval (one Aperture.Code.second (one pred (.proj 0))) (push w (push tb (push (pairN s n) Fin.elim0))) = ρ := by
    rw [oneE, onePredE, Equations.proj, hp0, gE]; change G (Aperture.PRA.P (S (pairN b ρ))) = _
    rw [predS, sndPair]
  have hkey : eval (pair (field (one Aperture.Code.first (one pred (.proj 0))) 1)
      (field (one Aperture.Code.first (one pred (.proj 0))) 2))
      (push w (push tb (push (pairN s n) Fin.elim0))) = pairN (fieldM b 1) (fieldM b 2) := by
    rw [pairE, fieldE, fieldE, hhd]
  rw [eqIfDiff _ _ _ _ _ (by rw [Equations.proj, Equations.zero, hp0]; exact Equations.nz _)]
  by_cases he : pairN (fieldM b 1) (fieldM b 2) = pairN s n
  · rw [eqIfSame _ _ _ _ _ (by rw [hkey, Equations.proj, hp2]; exact he), ite_eq_left he, fieldE, hhd]
  · rw [eqIfDiff _ _ _ _ _ (by rw [hkey, Equations.proj, hp2]; exact he), ite_eq_right he,
      priorE, Equations.proj, Equations.proj, hp0, hp1, htl]
    exact priorM_tableAtM lookupStep (pairN s n) (consGrows b ρ)

theorem closedRenM_compRenM {σ ρ : M} (hσ : closedRenM σ = O) (hρ : closedRenM ρ = O) :
    closedRenM (compRenM σ ρ) = O := by
  let q : PR 2 :=
    chooseZero (eqIf (one closedRenPR (.proj 0)) (inc .zero) (inc .zero) .zero) .zero
      (eqIf (one closedRenPR (two compRenPR (.proj 1) (.proj 0))) (inc .zero) .zero (inc .zero))
  have hq : ∀ r : M, at2 q r σ = Z ↔ (closedRenM r = O → closedRenM (compRenM σ r) = O) := by
    intro r; unfold at2 q
    have hp0 : push r (push σ Fin.elim0) 0 = r := rfl
    have hp1 : push r (push σ Fin.elim0) 1 = σ := rfl
    rw [chooseE]
    by_cases h1 : closedRenM r = O
    · rw [eqIfSame _ _ _ _ _ (by rw [oneE, Equations.proj, hp0, incE, Equations.zero]; exact h1),
        incE, Equations.zero, condS]
      by_cases h2 : closedRenM (compRenM σ r) = O
      · rw [eqIfSame _ _ _ _ _ (by rw [oneE, twoE, Equations.proj, Equations.proj, hp0, hp1, incE, Equations.zero]; exact h2),
          Equations.zero]
        exact ⟨fun _ _ => h2, fun _ => rfl⟩
      · rw [eqIfDiff _ _ _ _ _ (by rw [oneE, twoE, Equations.proj, Equations.proj, hp0, hp1, incE, Equations.zero]; exact h2),
          incE, Equations.zero]
        exact ⟨fun ez => False.elim (Equations.nz Z ez), fun f => False.elim (h2 (f h1))⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [oneE, Equations.proj, hp0, incE, Equations.zero]; exact h1),
        Equations.zero, condZ]
      exact ⟨fun _ h => False.elim (h1 h), fun _ => rfl⟩
  have hall := strong_induction q σ (fun r ih => by
    rw [hq]; intro hr
    by_cases hz : r = Z
    · rw [hz, compRenM_Z_right]; exact hσ
    · have htl : Aperture.PRA.tail r <ₚ r := tail_lt_of_ne_zero hz
      rw [← cons_eta r hz] at hr ⊢
      obtain ⟨hw, hcl, hrt⟩ := (closedRenM_cons_raw _ _).mp hr
      rw [compRenM_cons_right]
      obtain ⟨hw', hcl'⟩ := closed_wf_paintEM hσ hw hcl
      exact (closedRenM_cons _ _ _ _).mpr ⟨hw', hcl', (hq _).mp (ih _ htl) hrt⟩) ρ
  exact (hq ρ).mp hall hρ

theorem renLookupM_compRenM (σ ρ s n : M) :
    renLookupM (compRenM σ ρ) s n = paintEM σ (renLookupM ρ s n) := by
  let cfg := pairN σ (pairN s n)
  let q : PR 2 :=
    let r := PR.proj 0
    let σ' := one Aperture.Code.first (.proj 1)
    let sn := one Aperture.Code.second (.proj 1)
    eqIf (two lookupPR (two compRenPR σ' r) sn) (two paintPR (two lookupPR r sn) σ') .zero (inc .zero)
  have hq : ∀ r : M, at2 q r cfg = Z ↔
      renLookupM (compRenM σ r) s n = paintEM σ (renLookupM r s n) := by
    intro r; unfold at2 q
    have hp0 : push r (push cfg Fin.elim0) 0 = r := rfl
    have hp1 : push r (push cfg Fin.elim0) 1 = cfg := rfl
    have hσ' : eval (one Aperture.Code.first (.proj 1)) (push r (push cfg Fin.elim0)) = σ := by
      rw [oneE, Equations.proj, hp1, fE, fstPair]
    have hsn : eval (one Aperture.Code.second (.proj 1)) (push r (push cfg Fin.elim0)) = pairN s n := by
      rw [oneE, Equations.proj, hp1, gE, sndPair]
    by_cases h : renLookupM (compRenM σ r) s n = paintEM σ (renLookupM r s n)
    · rw [eqIfSame _ _ _ _ _ (by rw [twoE, twoE, twoE, twoE, Equations.proj, hp0, hσ', hsn]; exact h),
        Equations.zero]
      exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, twoE, twoE, twoE, Equations.proj, hp0, hσ', hsn]; exact h),
        incE, Equations.zero]
      exact ⟨fun ez => False.elim (Equations.nz Z ez), fun he => False.elim (h he)⟩
  refine (hq ρ).mp (strong_induction q cfg (fun r ih => ?_) ρ)
  rw [hq]
  by_cases hz : r = Z
  · rw [hz, compRenM_Z_right, renLookupM_Z, paintEM_p]
  · have htl : Aperture.PRA.tail r <ₚ r := tail_lt_of_ne_zero hz
    rw [← cons_eta r hz, compRenM_cons_right, renLookupM_cons, renLookupM_cons_raw]
    by_cases he : pairN (fieldM (Aperture.PRA.head r) 1) (fieldM (Aperture.PRA.head r) 2) = pairN s n
    · rw [ite_eq_left he, ite_eq_left he]
    · rw [ite_eq_right he, ite_eq_right he]; exact (hq _).mp (ih _ htl)

/-- **Unconditional renaming composition in arbitrary PRA models** (zero `wfEM` hypothesis!). -/
theorem paintEM_compRenM (σ ρ e : M) :
    paintEM (compRenM σ ρ) e = paintEM σ (paintEM ρ e) := by
  let cfg := pairN σ ρ
  let q : PR 2 :=
    let w := PR.proj 0
    let σ' := one Aperture.Code.first (.proj 1)
    let ρ' := one Aperture.Code.second (.proj 1)
    eqIf (two paintPR w (two compRenPR σ' ρ')) (two paintPR (two paintPR w ρ') σ') .zero (inc .zero)
  have hq : ∀ w : M, at2 q w cfg = Z ↔
      paintEM (compRenM σ ρ) w = paintEM σ (paintEM ρ w) := by
    intro w; unfold at2 q
    have hp0 : push w (push cfg Fin.elim0) 0 = w := rfl
    have hp1 : push w (push cfg Fin.elim0) 1 = cfg := rfl
    have hσ' : eval (one Aperture.Code.first (.proj 1)) (push w (push cfg Fin.elim0)) = σ := by
      rw [oneE, Equations.proj, hp1, fE, fstPair]
    have hρ' : eval (one Aperture.Code.second (.proj 1)) (push w (push cfg Fin.elim0)) = ρ := by
      rw [oneE, Equations.proj, hp1, gE, sndPair]
    by_cases h : paintEM (compRenM σ ρ) w = paintEM σ (paintEM ρ w)
    · rw [eqIfSame _ _ _ _ _ (by rw [twoE, twoE, twoE, twoE, Equations.proj, hp0, hσ', hρ']; exact h),
        Equations.zero]
      exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, twoE, twoE, twoE, Equations.proj, hp0, hσ', hρ']; exact h),
        incE, Equations.zero]
      exact ⟨fun ez => False.elim (Equations.nz Z ez), fun he => False.elim (h he)⟩
  refine (hq e).mp (strong_induction q cfg (fun w ih => ?_) e)
  rw [hq]
  rw [paintEM_rec (compRenM σ ρ) w, paintEM_rec ρ w]
  by_cases c0 : fieldM w 0 = lit 0
  · rw [ite_eq_left c0, ite_eq_left c0]; exact renLookupM_compRenM σ ρ _ _
  rw [ite_eq_right c0, ite_eq_right c0]
  have hnz : w ≠ Z := fun ez => c0 (by rw [ez, fieldM_Z, lit_zero])
  have ih1 := (hq _).mp (ih _ (fieldM_lt_any hnz 1))
  have ih2 := (hq _).mp (ih _ (fieldM_lt_any hnz 2))
  by_cases c3 : fieldM w 0 = lit 3
  · rw [ite_eq_left c3, ite_eq_left c3, paintEM_succ, ih1]
  rw [ite_eq_right c3, ite_eq_right c3]
  by_cases c4 : fieldM w 0 = lit 4
  · rw [ite_eq_left c4, ite_eq_left c4, paintEM_add, ih1, ih2]
  rw [ite_eq_right c4, ite_eq_right c4]
  by_cases c5 : fieldM w 0 = lit 5
  · rw [ite_eq_left c5, ite_eq_left c5, paintEM_mul, ih1, ih2]
  rw [ite_eq_right c5, ite_eq_right c5]
  by_cases c6 : fieldM w 0 = lit 6
  · rw [ite_eq_left c6, ite_eq_left c6, paintEM_abs, ih2]
  rw [ite_eq_right c6, ite_eq_right c6]
  by_cases c8 : fieldM w 0 = lit 8
  · rw [ite_eq_left c8, ite_eq_left c8, paintEM_eq, ih1, ih2]
  rw [ite_eq_right c8, ite_eq_right c8]
  by_cases c9 : fieldM w 0 = lit 9
  · rw [ite_eq_left c9, ite_eq_left c9, paintEM_ap, ih1, ih2]
  rw [ite_eq_right c9, ite_eq_right c9]
  by_cases c10 : fieldM w 0 = lit 10
  · rw [ite_eq_left c10, ite_eq_left c10, paintEM_neg, ih1]
  rw [ite_eq_right c10, ite_eq_right c10]
  by_cases c11 : fieldM w 0 = lit 11
  · rw [ite_eq_left c11, ite_eq_left c11, paintEM_conj, ih1, ih2]
  rw [ite_eq_right c11, ite_eq_right c11]
  by_cases c12 : fieldM w 0 = lit 12
  · rw [ite_eq_left c12, ite_eq_left c12, paintEM_all, ih2]
  rw [ite_eq_right c12, ite_eq_right c12]
  rw [paintEM_rec σ w, ite_eq_right c0, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5,
    ite_eq_right c6, ite_eq_right c8, ite_eq_right c9, ite_eq_right c10, ite_eq_right c11,
    ite_eq_right c12]

theorem paintSignedM_compRenM (σ ρ s : M) :
    paintSignedM (compRenM σ ρ) s = paintSignedM σ (paintSignedM ρ s) := by
  have hev : ∀ (r x : M), paintSignedM r x = consN (fieldM x 0) (consN (paintEM r (fieldM x 1)) Z) := by
    intro r x; unfold paintSignedM paintSignedPR at2
    have hp0 : push x (push r Fin.elim0) 0 = x := rfl
    have hp1 : push x (push r Fin.elim0) 1 = r := rfl
    rw [push_model, push_model, fieldE, twoE, fieldE, Equations.proj, Equations.proj, Equations.zero,
      hp0, hp1]; rfl
  rw [hev, hev, hev, fieldM_cons_zero, fieldM_cons_succ, fieldM_cons_zero, paintEM_compRenM]

theorem paintBrM_compRenM (σ ρ F : M) :
    paintBrM (compRenM σ ρ) F = paintBrM σ (paintBrM ρ F) := by
  let cfg := pairN σ ρ
  let q : PR 2 :=
    let w := PR.proj 0
    let σ' := one Aperture.Code.first (.proj 1)
    let ρ' := one Aperture.Code.second (.proj 1)
    eqIf (two paintBrPR w (two compRenPR σ' ρ')) (two paintBrPR (two paintBrPR w ρ') σ') .zero (inc .zero)
  have hq : ∀ w : M, at2 q w cfg = Z ↔
      paintBrM (compRenM σ ρ) w = paintBrM σ (paintBrM ρ w) := by
    intro w; unfold at2 q
    have hp0 : push w (push cfg Fin.elim0) 0 = w := rfl
    have hp1 : push w (push cfg Fin.elim0) 1 = cfg := rfl
    have hσ' : eval (one Aperture.Code.first (.proj 1)) (push w (push cfg Fin.elim0)) = σ := by
      rw [oneE, Equations.proj, hp1, fE, fstPair]
    have hρ' : eval (one Aperture.Code.second (.proj 1)) (push w (push cfg Fin.elim0)) = ρ := by
      rw [oneE, Equations.proj, hp1, gE, sndPair]
    by_cases h : paintBrM (compRenM σ ρ) w = paintBrM σ (paintBrM ρ w)
    · rw [eqIfSame _ _ _ _ _ (by rw [twoE, twoE, twoE, twoE, Equations.proj, hp0, hσ', hρ']; exact h),
        Equations.zero]
      exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, twoE, twoE, twoE, Equations.proj, hp0, hσ', hρ']; exact h),
        incE, Equations.zero]
      exact ⟨fun ez => False.elim (Equations.nz Z ez), fun he => False.elim (h he)⟩
  refine (hq F).mp (strong_induction q cfg (fun w ih => ?_) F)
  rw [hq]
  by_cases hz : w = Z
  · rw [hz, paintBrM_Z, paintBrM_Z, paintBrM_Z]
  · have htl : Aperture.PRA.tail w <ₚ w := tail_lt_of_ne_zero hz
    rw [← cons_eta w hz, paintBrM_cons, paintBrM_cons, paintBrM_cons,
      paintSignedM_compRenM, (hq _).mp (ih _ htl)]

/-! ### Explicit-slot `ILine` painting (`paintLinePR`) preserving `iLineSlotsM` and `iLineCheckM` -/

def paintLineStepPR : PR 3 :=
  let d := PR.proj 0
  let tb := PR.proj 1
  let ρ := PR.proj 2
  let f1 := field d 1
  let f2 := field d 2
  let f3 := field d 3
  let p1 := priorPR d f1 tb
  let p2 := priorPR d f2 tb
  let p3 := priorPR d f3 tb
  let e1 := two paintPR f1 ρ
  let e2 := two paintPR f2 ρ
  matchTag d 0 (pNode3 0 e1 e2 f3)
    (matchTag d 1 (pNode1 1 e1)
    (matchTag d 2 (pNode1 2 p1)
    (matchTag d 3 (pNode2 3 p1 p2)
    (matchTag d 4 (pNode1 4 p1)
    (matchTag d 5 (pNode2 5 p1 p2)
    (matchTag d 6 (pNode2 6 p1 p2)
    (matchTag d 7 (pNode3 7 e1 e2 p3)
    (matchTag d 8 (pNode1 8 e1)
    (matchTag d 9 (pNode2 9 e1 e2)
    (matchTag d 10 (pNode1 10 e1)
    (matchTag d 11 (pNode2 11 e1 e2) d)))))))))))

def paintLinePR : PR 2 := appendAt paintLineStepPR
def paintLineM (ρ d : M) : M := at2 paintLinePR d ρ

theorem paintLineM_rec (ρ d : M) :
    let t := fieldM d 0
    let f1 := fieldM d 1
    let f2 := fieldM d 2
    let f3 := fieldM d 3
    paintLineM ρ d =
      if t = lit 0 then node3M 0 (paintEM ρ f1) (paintEM ρ f2) f3
      else if t = lit 1 then node1M 1 (paintEM ρ f1)
      else if t = lit 2 then node1M 2 (paintLineM ρ f1)
      else if t = lit 3 then node2M 3 (paintLineM ρ f1) (paintLineM ρ f2)
      else if t = lit 4 then node1M 4 (paintLineM ρ f1)
      else if t = lit 5 then node2M 5 (paintLineM ρ f1) (paintLineM ρ f2)
      else if t = lit 6 then node2M 6 (paintLineM ρ f1) (paintLineM ρ f2)
      else if t = lit 7 then node3M 7 (paintEM ρ f1) (paintEM ρ f2) (paintLineM ρ f3)
      else if t = lit 8 then node1M 8 (paintEM ρ f1)
      else if t = lit 9 then node2M 9 (paintEM ρ f1) (paintEM ρ f2)
      else if t = lit 10 then node1M 10 (paintEM ρ f1)
      else if t = lit 11 then node2M 11 (paintEM ρ f1) (paintEM ρ f2)
      else d := by
  intro t f1 f2 f3
  rw [paintLineM, paintLinePR, appendAt_eq]
  let tb := at2 (tableAt paintLineStepPR) d ρ
  change at3 paintLineStepPR d tb ρ = _
  unfold at3 paintLineStepPR
  have hp0 : push d (push tb (push ρ Fin.elim0)) 0 = d := rfl
  have hp1 : push d (push tb (push ρ Fin.elim0)) 1 = tb := rfl
  have hp2 : push d (push tb (push ρ Fin.elim0)) 2 = ρ := rfl
  simp only [pMatchIte, pNode3E, pNode2E, pNode1E, twoE, priorE, fieldE, Equations.proj, hp0, hp1, hp2]
  by_cases c0 : t = lit 0
  · rw [ite_eq_left c0, ite_eq_left c0]; rfl
  rw [ite_eq_right c0, ite_eq_right c0]
  have hnz : d ≠ Z := fun ez => c0 (by dsimp only [t]; rw [ez, fieldM_Z, lit_zero])
  rw [priorM_tableAtM paintLineStepPR ρ (fieldM_lt_any hnz 1),
    priorM_tableAtM paintLineStepPR ρ (fieldM_lt_any hnz 2),
    priorM_tableAtM paintLineStepPR ρ (fieldM_lt_any hnz 3)]
  rfl

theorem iLineSlotsM_paintLineM (ρ d : M) : iLineSlotsM (paintLineM ρ d) = iLineSlotsM d := by
  let q : PR 2 := eqIf (one iLineSlotsPR (two paintLinePR (.proj 0) (.proj 1)))
    (one iLineSlotsPR (.proj 0)) .zero (inc .zero)
  have hq : ∀ x : M, at2 q x ρ = Z ↔ iLineSlotsM (paintLineM ρ x) = iLineSlotsM x := by
    intro x; unfold at2 q
    have hp0 : push x (push ρ Fin.elim0) 0 = x := rfl
    have hp1 : push x (push ρ Fin.elim0) 1 = ρ := rfl
    by_cases h : iLineSlotsM (paintLineM ρ x) = iLineSlotsM x
    · rw [eqIfSame _ _ _ _ _ (by rw [oneE, oneE, twoE, Equations.proj, Equations.proj, hp0, hp1]; exact h),
        Equations.zero]
      exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [oneE, oneE, twoE, Equations.proj, Equations.proj, hp0, hp1]; exact h),
        incE, Equations.zero]
      exact ⟨fun ez => False.elim (Equations.nz Z ez), fun he => False.elim (h he)⟩
  refine (hq d).mp (strong_induction q ρ (fun x ih => ?_) d)
  rw [hq]
  rw [paintLineM_rec ρ x]
  by_cases c0 : fieldM x 0 = lit 0
  · rw [ite_eq_left c0, iLineSlotsM_rec (node3M 0 _ _ _), iLineSlotsM_rec x, fieldM_node3_0, fieldM_node3_3, c0]; peel_tag
  rw [ite_eq_right c0]
  have hnz : x ≠ Z := fun ez => c0 (by rw [ez, fieldM_Z, lit_zero])
  have ih1 := (hq _).mp (ih _ (fieldM_lt_any hnz 1))
  have ih2 := (hq _).mp (ih _ (fieldM_lt_any hnz 2))
  have ih3 := (hq _).mp (ih _ (fieldM_lt_any hnz 3))
  by_cases c1 : fieldM x 0 = lit 1
  · rw [ite_eq_left c1, iLineSlotsM_rec (node1M 1 _), iLineSlotsM_rec x, fieldM_node1_0, c1]; peel_tag
  rw [ite_eq_right c1]
  by_cases c2 : fieldM x 0 = lit 2
  · rw [ite_eq_left c2, iLineSlotsM_rec (node1M 2 _), iLineSlotsM_rec x, fieldM_node1_0, fieldM_node1_1, c2]; peel_tag; exact ih1
  rw [ite_eq_right c2]
  by_cases c3 : fieldM x 0 = lit 3
  · rw [ite_eq_left c3, iLineSlotsM_rec (node2M 3 _ _), iLineSlotsM_rec x, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2, c3]; peel_tag; rw [ih1, ih2]
  rw [ite_eq_right c3]
  by_cases c4 : fieldM x 0 = lit 4
  · rw [ite_eq_left c4, iLineSlotsM_rec (node1M 4 _), iLineSlotsM_rec x, fieldM_node1_0, fieldM_node1_1, c4]; peel_tag; exact ih1
  rw [ite_eq_right c4]
  by_cases c5 : fieldM x 0 = lit 5
  · rw [ite_eq_left c5, iLineSlotsM_rec (node2M 5 _ _), iLineSlotsM_rec x, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2, c5]; peel_tag; rw [ih1, ih2]
  rw [ite_eq_right c5]
  by_cases c6 : fieldM x 0 = lit 6
  · rw [ite_eq_left c6, iLineSlotsM_rec (node2M 6 _ _), iLineSlotsM_rec x, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2, c6]; peel_tag; rw [ih1, ih2]
  rw [ite_eq_right c6]
  by_cases c7 : fieldM x 0 = lit 7
  · rw [ite_eq_left c7, iLineSlotsM_rec (node3M 7 _ _ _), iLineSlotsM_rec x, fieldM_node3_0, fieldM_node3_3, c7]; peel_tag; exact ih3
  rw [ite_eq_right c7]
  by_cases c8 : fieldM x 0 = lit 8
  · rw [ite_eq_left c8, iLineSlotsM_rec (node1M 8 _), iLineSlotsM_rec x, fieldM_node1_0, c8]; peel_tag
  rw [ite_eq_right c8]
  by_cases c9 : fieldM x 0 = lit 9
  · rw [ite_eq_left c9, iLineSlotsM_rec (node2M 9 _ _), iLineSlotsM_rec x, fieldM_node2_0, c9]; peel_tag
  rw [ite_eq_right c9]
  by_cases c10 : fieldM x 0 = lit 10
  · rw [ite_eq_left c10, iLineSlotsM_rec (node1M 10 _), iLineSlotsM_rec x, fieldM_node1_0, c10]; peel_tag
  rw [ite_eq_right c10]
  by_cases c11 : fieldM x 0 = lit 11
  · rw [ite_eq_left c11, iLineSlotsM_rec (node2M 11 _ _), iLineSlotsM_rec x, fieldM_node2_0, c11]; peel_tag
  rw [ite_eq_right c11]

/-! ### Joint `iLineCheckM_paintLineM` (checked `ILine` + `lineEndsM` under any renaming `ρ`) -/

theorem iLineCheckM_paintLineM (ρ d F : M) (hok : iLineCheckM d F = O) :
    iLineCheckM (paintLineM ρ d) (paintBrM ρ F) = O ∧
    lineEndsM (paintLineM ρ d) = pairN (paintEM ρ (Aperture.PRA.F (lineEndsM d))) (paintEM ρ (G (lineEndsM d))) := by
  let cfg := pairN ρ F
  let q : PR 2 :=
    let d' := PR.proj 0
    let ρ' := one Aperture.Code.first (.proj 1)
    let F' := one Aperture.Code.second (.proj 1)
    let pd := two paintLinePR d' ρ'
    chooseZero (eqIf (two iLineCheckPR d' F') (inc .zero) (inc .zero) .zero) .zero
      (eqIf (pAnd (two iLineCheckPR pd (two paintBrPR F' ρ'))
          (pEq (one lineEndsPR pd)
            (pair (two paintPR (one Aperture.Code.first (one lineEndsPR d')) ρ')
              (two paintPR (one Aperture.Code.second (one lineEndsPR d')) ρ'))))
        (inc .zero) .zero (inc .zero))
  have hq : ∀ x : M, at2 q x cfg = Z ↔
      (iLineCheckM x F = O →
        iLineCheckM (paintLineM ρ x) (paintBrM ρ F) = O ∧
        lineEndsM (paintLineM ρ x) = pairN (paintEM ρ (Aperture.PRA.F (lineEndsM x))) (paintEM ρ (G (lineEndsM x)))) := by
    intro x; unfold at2 q
    have hp0 : push x (push cfg Fin.elim0) 0 = x := rfl
    have hp1 : push x (push cfg Fin.elim0) 1 = cfg := rfl
    have hρ' : eval (one Aperture.Code.first (.proj 1)) (push x (push cfg Fin.elim0)) = ρ := by
      rw [oneE, Equations.proj, hp1, fE, fstPair]
    have hF' : eval (one Aperture.Code.second (.proj 1)) (push x (push cfg Fin.elim0)) = F := by
      rw [oneE, Equations.proj, hp1, gE, sndPair]
    rw [chooseE]
    by_cases h1 : iLineCheckM x F = O
    · rw [eqIfSame _ _ _ _ _ (by rw [twoE, Equations.proj, hp0, hF', incE, Equations.zero]; exact h1),
        incE, Equations.zero, condS]
      by_cases h2 : iLineCheckM (paintLineM ρ x) (paintBrM ρ F) = O ∧
          lineEndsM (paintLineM ρ x) = pairN (paintEM ρ (Aperture.PRA.F (lineEndsM x))) (paintEM ρ (G (lineEndsM x)))
      · rw [eqIfSame _ _ _ _ _ (by
          simp only [pAndE, pEqE, twoE, oneE, pairE, Equations.proj, hp0, hρ', hF', fE, gE, incE, Equations.zero]
          exact ite_one_iff.mpr ⟨h2.1, ite_eq_left h2.2⟩), Equations.zero]
        exact ⟨fun _ _ => h2, fun _ => rfl⟩
      · rw [eqIfDiff _ _ _ _ _ (by
          simp only [pAndE, pEqE, twoE, oneE, pairE, Equations.proj, hp0, hρ', hF', fE, gE, incE, Equations.zero]
          intro he; obtain ⟨a, b⟩ := ite_one_iff.mp he; exact h2 ⟨a, ite_one_iff.mp b⟩),
          incE, Equations.zero]
        exact ⟨fun ez => False.elim (Equations.nz Z ez), fun f => False.elim (h2 (f h1))⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, Equations.proj, hp0, hF', incE, Equations.zero]; exact h1),
        Equations.zero, condZ]
      exact ⟨fun _ h => False.elim (h1 h), fun _ => rfl⟩
  have hall := strong_induction q cfg (fun x ih => by
    rw [hq]; intro hx
    have hc := iLineCheckM_rec x F; have he := lineEndsM_rec x; have hp := paintLineM_rec ρ x
    dsimp only at hc he hp
    rw [hc] at hx
    by_cases c0 : fieldM x 0 = lit 0
    · rw [ite_eq_left c0] at hx he hp
      simp only [ite_one_iff] at hx
      rw [hp]; refine ⟨?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]; peel_tag
        exact ite_one_iff.mpr ⟨ite_one_iff.mpr (by rw [paintBrM_len]; exact hx.1),
          ite_one_iff.mpr (by rw [valAtM_paintBrM ρ hx.1, hx.2, paintSignedM_pos, paintEM_eq])⟩
      · rw [lineEndsM_rec, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2]; peel_tag
        rw [he, fstPair, sndPair]
    rw [ite_eq_right c0] at hx he hp
    have hnz : x ≠ Z := fun ez => c0 (by rw [ez, fieldM_Z, lit_zero])
    have ih1 := (hq _).mp (ih _ (fieldM_lt_any hnz 1))
    have ih2 := (hq _).mp (ih _ (fieldM_lt_any hnz 2))
    have ih3 := (hq _).mp (ih _ (fieldM_lt_any hnz 3))
    by_cases c1 : fieldM x 0 = lit 1
    · rw [ite_eq_left c1] at he hp
      rw [hp]; refine ⟨?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node1_0]; peel_tag
      · rw [lineEndsM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag; rw [he, fstPair, sndPair]
    rw [ite_eq_right c1] at hx he hp
    by_cases c2 : fieldM x 0 = lit 2
    · rw [ite_eq_left c2] at hx he hp
      obtain ⟨a1, e1⟩ := ih1 hx
      rw [hp]; refine ⟨?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag; exact a1
      · rw [lineEndsM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag
        rw [e1, he, fstPair, sndPair, fstPair, sndPair]
    rw [ite_eq_right c2] at hx he hp
    by_cases c3 : fieldM x 0 = lit 3
    · rw [ite_eq_left c3] at hx he hp
      simp only [ite_one_iff] at hx; obtain ⟨h1, h2, hmid⟩ := hx
      obtain ⟨a1, e1⟩ := ih1 h1; obtain ⟨a2, e2⟩ := ih2 h2
      rw [hp]; refine ⟨?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
        exact ite_one_iff.mpr ⟨a1, ite_one_iff.mpr ⟨a2, ite_one_iff.mpr (by rw [e1, e2, sndPair, fstPair, hmid])⟩⟩
      · rw [lineEndsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
        rw [e1, e2, he, fstPair, sndPair, fstPair, sndPair]
    rw [ite_eq_right c3] at hx he hp
    by_cases c4 : fieldM x 0 = lit 4
    · rw [ite_eq_left c4] at hx he hp
      obtain ⟨a1, e1⟩ := ih1 hx
      rw [hp]; refine ⟨?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag; exact a1
      · rw [lineEndsM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag
        rw [e1, he, fstPair, sndPair, fstPair, sndPair, paintEM_succ, paintEM_succ]
    rw [ite_eq_right c4] at hx he hp
    by_cases c5 : fieldM x 0 = lit 5
    · rw [ite_eq_left c5] at hx he hp
      obtain ⟨h1, h2⟩ := ite_one_iff.mp hx
      obtain ⟨a1, e1⟩ := ih1 h1; obtain ⟨a2, e2⟩ := ih2 h2
      rw [hp]; refine ⟨?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
        exact ite_one_iff.mpr ⟨a1, a2⟩
      · rw [lineEndsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
        rw [e1, e2, he, fstPair, sndPair, fstPair, sndPair, fstPair, sndPair, paintEM_add, paintEM_add]
    rw [ite_eq_right c5] at hx he hp
    by_cases c6 : fieldM x 0 = lit 6
    · rw [ite_eq_left c6] at hx he hp
      obtain ⟨h1, h2⟩ := ite_one_iff.mp hx
      obtain ⟨a1, e1⟩ := ih1 h1; obtain ⟨a2, e2⟩ := ih2 h2
      rw [hp]; refine ⟨?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
        exact ite_one_iff.mpr ⟨a1, a2⟩
      · rw [lineEndsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
        rw [e1, e2, he, fstPair, sndPair, fstPair, sndPair, fstPair, sndPair, paintEM_mul, paintEM_mul]
    rw [ite_eq_right c6] at hx he hp
    by_cases c7 : fieldM x 0 = lit 7
    · rw [ite_eq_left c7] at hx he hp
      simp only [ite_one_iff] at hx; obtain ⟨h3, he3⟩ := hx
      obtain ⟨a3, e3⟩ := ih3 h3
      rw [hp]; refine ⟨?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]; peel_tag
        exact ite_one_iff.mpr ⟨a3, ite_one_iff.mpr (by rw [e3, he3, fstPair, sndPair, paintEM_succ, paintEM_succ])⟩
      · rw [lineEndsM_rec, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2]; peel_tag
        rw [he, fstPair, sndPair]
    rw [ite_eq_right c7] at hx he hp
    by_cases c8 : fieldM x 0 = lit 8
    · rw [ite_eq_left c8] at he hp
      rw [hp]; refine ⟨?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node1_0]; peel_tag
      · rw [lineEndsM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag
        rw [he, fstPair, sndPair, paintEM_add, paintEM_zero]
    rw [ite_eq_right c8] at hx he hp
    by_cases c9 : fieldM x 0 = lit 9
    · rw [ite_eq_left c9] at he hp
      rw [hp]; refine ⟨?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node2_0]; peel_tag
      · rw [lineEndsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
        rw [he, fstPair, sndPair, paintEM_add, paintEM_succ, paintEM_succ, paintEM_add]
    rw [ite_eq_right c9] at hx he hp
    by_cases c10 : fieldM x 0 = lit 10
    · rw [ite_eq_left c10] at he hp
      rw [hp]; refine ⟨?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node1_0]; peel_tag
      · rw [lineEndsM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag
        rw [he, fstPair, sndPair, paintEM_mul, paintEM_zero]
    rw [ite_eq_right c10] at hx he hp
    by_cases c11 : fieldM x 0 = lit 11
    · rw [ite_eq_left c11] at he hp
      rw [hp]; refine ⟨?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node2_0]; peel_tag
      · rw [lineEndsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
        rw [he, fstPair, sndPair, paintEM_mul, paintEM_succ, paintEM_add, paintEM_mul]
    rw [ite_eq_right c11] at hx; exact False.elim (zeroNeOne hx)) d
  exact (hq d).mp hall hok

/-! ### Genuine PR tree checker `treeCheckPR : PR 2` via `Static.tick` + `close_rec_M` -/

/-- Entry frame for `treeCheck`: tag `0` = evaluate `pairN t F`. -/
def treeCheckEntry : PR 1 := pair .zero (.proj 0)

/-- One-step transition for `treeCheck` (`b = 2` max subcalls):
- Frame `pairN Z (pairN t F)`: inspects `fieldM t 0` (tags `0..11`).
  - `0..3`: returns `doneM (O or Z)`.
  - `4, 5, 6, 8, 9, 10, 11`: checks local side condition; if `O`, issues 1 child call with
    continuation `pairN O Z`, else `doneM Z`.
  - `7` (`andF a b p q`): checks `mem (neg (conj a b)) F`; if `O`, issues left child call with
    continuation `pairN (lit 2) (pairN q (consN (sNeg b) F))`, else `doneM Z`.
- Frame `pairN O _`: passes child answer `y` through (`doneM y`).
- Frame `pairN (lit 2) (pairN q F2)`: if left child returned `O`, issues right child call
  `pairN q F2` with continuation `pairN O Z`; else `doneM Z`. -/
def treeCheckTurn : PR 1 :=
  let inp := PR.proj 0
  let fr := left inp
  let y := right inp
  let kTag := left fr
  let payload := right fr
  -- kTag = 0: evaluate (t, F)
  let t := left payload
  let F := right payload
  let f1 := field t 1
  let f2 := field t 2
  let f3 := field t 3
  let f4 := field t 4
  let ret1 := pair (inc .zero) .zero
  let doneB := fun ok => pair .zero ok
  let call1 := fun ok child => chooseZero ok (doneB .zero) (pair (inc child) ret1)
  let eLine := one lineEndsPR f1
  let eImp := one lineEndsPR f2
  let b0 := two memPR (pNode1 17 (pNode0 7)) F
  let b1 := pAnd (two memPR (pNode1 17 (pNode2 9 f1 f2)) F)
    (two memPR (pNode1 18 (pNode2 9 f1 f2)) F)
  let b2 := pAnd (two lineCheckPR f1 F)
    (two memPR (pNode1 18 (pNode2 8 (left eLine) (right eLine))) F)
  let b3 := pAnd (two lineCheckPR f2 F)
    (pEq eImp (pair (pNode1 3 f1) (pNode0 2)))
  let c4 := call1 (two memPR (pNode1 17 (pNode1 10 f1)) F)
    (pair f2 (pushPR (pNode1 18 f1) F))
  let c5 := call1 (two memPR (pNode1 18 (pNode1 10 f1)) F)
    (pair f2 (pushPR (pNode1 17 f1) F))
  let c6 := call1 (two memPR (pNode1 17 (pNode2 11 f1 f2)) F)
    (pair f3 (pushPR (pNode1 17 f1) (pushPR (pNode1 17 f2) F)))
  let c7 := chooseZero (two memPR (pNode1 18 (pNode2 11 f1 f2)) F)
    (doneB .zero)
    (pair (inc (pair f3 (pushPR (pNode1 18 f1) F)))
      (pair (constant 2) (pair f4 (pushPR (pNode1 18 f2) F))))
  let c8 := call1 (pAnd (two memPR (pNode1 17 (pNode2 12 f1 f2)) F) (two termOkPR f1 f3))
    (pair f4 (pushPR (pNode1 17 (two plugPR (pair f2 .zero) f3)) F))
  let c9 := call1 (pAnd (two memPR (pNode1 18 (pNode2 12 f1 f2)) F)
      (two freshOkPR (pair f1 f3) (pair f2 F)))
    (pair f4 (pushPR (pNode1 18 (two plugPR (pair f2 .zero) (pNode2 0 f1 f3))) F))
  let c10 := call1 (two memPR (pNode1 17 (pNode2 9 (pNode2 6 f1 f2) f3)) F)
    (pair f4 (pushPR (pNode1 17 (two plugPR (pair f2 .zero) f3)) F))
  let c11 := call1 (two memPR (pNode1 18 (pNode2 9 (pNode2 6 f1 f2) f3)) F)
    (pair f4 (pushPR (pNode1 18 (two plugPR (pair f2 .zero) f3)) F))
  let evalCase :=
    matchTag t 0 (doneB b0)
      (matchTag t 1 (doneB b1)
      (matchTag t 2 (doneB b2)
      (matchTag t 3 (doneB b3)
      (matchTag t 4 c4
      (matchTag t 5 c5
      (matchTag t 6 c6
      (matchTag t 7 c7
      (matchTag t 8 c8
      (matchTag t 9 c9
      (matchTag t 10 c10
      (matchTag t 11 c11 (doneB .zero))))))))))))
  -- kTag = 1: return y; kTag = 2: if y = O then call payload with ret1 else done Z
  let afterLeft := eqIf y (inc .zero) (pair (inc payload) ret1) (doneB .zero)
  chooseZero kTag evalCase (chooseZero (one pred kTag) (doneB y) afterLeft)

def treeCheckPR : PR 2 :=
  let key := pair (.proj 0) (.proj 1)
  one Aperture.Code.second
    (two (iterate (tick treeCheckEntry treeCheckTurn))
      (one (period 2) (inc (.proj 0)))
      (pair (pushPR (one treeCheckEntry key) .zero) .zero))

def treeCheckM (t F : M) : M := at2 treeCheckPR t F

theorem treeCheckM_eq_closeVal (t F : M) :
    treeCheckM t F = closeVal treeCheckEntry treeCheckTurn 2 (left (.proj 0)) (pairN t F) := by
  unfold treeCheckM treeCheckPR closeVal launchM stateM pushM at2
  have hp0 : push t (push F Fin.elim0) 0 = t := rfl
  have hp1 : push t (push F Fin.elim0) 1 = F := rfl
  rw [oneE, gE, twoE, iterate_eq_run, oneE, incE, pairE, push_model, oneE, pairE,
    Equations.proj, Equations.proj, Equations.zero, hp0, hp1]
  have hh : at1 (left (.proj 0)) (pairN t F) = t := by
    unfold at1; rw [leftE, Equations.proj]; exact fstPair t F
  rw [hh]

private theorem treeCheckTurn_ret1 (y : M) :
    at1 treeCheckTurn (pairN (pairN O Z) y) = doneM y := by
  unfold at1 treeCheckTurn
  have hp0 : push (pairN (pairN O Z) y) Fin.elim0 0 = pairN (pairN O Z) y := rfl
  rw [chooseE, leftE, leftE, Equations.proj, hp0, fstPair, fstPair, condO,
    chooseE, onePredE, leftE, leftE, Equations.proj, hp0, fstPair, fstPair]
  have hpO : Aperture.PRA.P (O : M) = Z := by rw [O, predS]
  rw [hpO, condZ, pairE, Equations.zero, rightE, Equations.proj, hp0, sndPair]; rfl

private theorem treeCheckTurn_afterLeft (q F2 y : M) :
    at1 treeCheckTurn (pairN (pairN (lit 2) (pairN q F2)) y) =
      if y = O then callM (pairN q F2) (pairN O Z) else doneM Z := by
  unfold at1 treeCheckTurn
  have hp0 : push (pairN (pairN (lit 2) (pairN q F2)) y) Fin.elim0 0 =
      pairN (pairN (lit 2) (pairN q F2)) y := rfl
  have h2nz : (lit 2 : M) ≠ Z := by rw [lit_succ 1]; exact Equations.nz _
  have h2p : Aperture.PRA.P (lit 2 : M) = O := by rw [lit_succ 1, predS, lit_one]
  rw [chooseE, leftE, leftE, Equations.proj, hp0, fstPair, fstPair, condNZ h2nz,
    chooseE, onePredE, leftE, leftE, Equations.proj, hp0, fstPair, fstPair, h2p, condO]
  by_cases hy : y = O
  · rw [eqIfSame _ _ _ _ _ (by rw [rightE, Equations.proj, hp0, sndPair, incE, Equations.zero]; exact hy),
      ite_eq_left hy, pairE, incE, rightE, leftE, Equations.proj, hp0, fstPair, sndPair,
      pairE, incE, Equations.zero]; rfl
  · rw [eqIfDiff _ _ _ _ _ (by rw [rightE, Equations.proj, hp0, sndPair, incE, Equations.zero]; exact hy),
      ite_eq_right hy, pairE, Equations.zero]; rfl

private theorem treeCheckTurn_eval (t F : M) :
    let tag := fieldM t 0
    let f1 := fieldM t 1; let f2 := fieldM t 2; let f3 := fieldM t 3; let f4 := fieldM t 4
    let ret1 := pairN O Z
    let eLine := lineEndsM f1
    let eImp := lineEndsM f2
    at1 treeCheckTurn (pairN (at1 treeCheckEntry (pairN t F)) Z) =
      if tag = lit 0 then doneM (memM (sPosM eBotM) F)
      else if tag = lit 1 then
        doneM (if memM (sPosM (eApM f1 f2)) F = O ∧ memM (sNegM (eApM f1 f2)) F = O then O else Z)
      else if tag = lit 2 then
        doneM (if lineCheckM f1 F = O ∧ memM (sNegM (eEqM (Aperture.PRA.F eLine) (G eLine))) F = O then O else Z)
      else if tag = lit 3 then
        doneM (if lineCheckM f2 F = O ∧ (if eImp = pairN (eSuccM f1) eZeroM then (O : M) else Z) = O then O else Z)
      else if tag = lit 4 then
        cond (memM (sPosM (eNegM f1)) F) (doneM Z) (callM (pairN f2 (consN (sNegM f1) F)) ret1)
      else if tag = lit 5 then
        cond (memM (sNegM (eNegM f1)) F) (doneM Z) (callM (pairN f2 (consN (sPosM f1) F)) ret1)
      else if tag = lit 6 then
        cond (memM (sPosM (eConjM f1 f2)) F) (doneM Z)
          (callM (pairN f3 (consN (sPosM f1) (consN (sPosM f2) F))) ret1)
      else if tag = lit 7 then
        cond (memM (sNegM (eConjM f1 f2)) F) (doneM Z)
          (callM (pairN f3 (consN (sNegM f1) F)) (pairN (lit 2) (pairN f4 (consN (sNegM f2) F))))
      else if tag = lit 8 then
        cond (if memM (sPosM (eAllM f1 f2)) F = O ∧ at2 termOkPR f1 f3 = O then O else Z) (doneM Z)
          (callM (pairN f4 (consN (sPosM (plugM f3 Z f2)) F)) ret1)
      else if tag = lit 9 then
        cond (if memM (sNegM (eAllM f1 f2)) F = O ∧ at2 freshOkPR (pairN f1 f3) (pairN f2 F) = O then O else Z) (doneM Z)
          (callM (pairN f4 (consN (sNegM (plugM (ePM f1 f3) Z f2)) F)) ret1)
      else if tag = lit 10 then
        cond (memM (sPosM (eApM (eAbsM f1 f2) f3)) F) (doneM Z)
          (callM (pairN f4 (consN (sPosM (plugM f3 Z f2)) F)) ret1)
      else if tag = lit 11 then
        cond (memM (sNegM (eApM (eAbsM f1 f2) f3)) F) (doneM Z)
          (callM (pairN f4 (consN (sNegM (plugM f3 Z f2)) F)) ret1)
      else doneM Z := by
  have he : at1 treeCheckEntry (pairN t F) = pairN Z (pairN t F) := by
    unfold at1 treeCheckEntry
    have hp0 : push (pairN t F) Fin.elim0 0 = pairN t F := rfl
    rw [pairE, Equations.zero, Equations.proj, hp0]
  rw [he]
  unfold at1 treeCheckTurn
  have hp0 : push (pairN (pairN Z (pairN t F)) Z) Fin.elim0 0 = pairN (pairN Z (pairN t F)) Z := rfl
  rw [chooseE, leftE, leftE, Equations.proj, hp0, fstPair, fstPair, condZ]
  simp only [pMatchIte, chooseE, pAndE, pEqE, pNode2E, pNode1E, pNode0E, push_model, pairE, incE,
    twoE, oneE, leftE, rightE, fieldE, constant_eval, Equations.proj, Equations.zero, hp0,
    fstPair, sndPair]
  rfl

/-- Every `(t, F)` in every PRA model `M` terminates under `treeCheck` via `close_rec_M`! -/
theorem treeCheck_terminates (t F : M) :
    Terminates treeCheckEntry treeCheckTurn 2 (left (.proj 0)) (pairN t F) := by
  let Pre : PR 2 := inc .zero
  let Post : PR 3 := inc .zero
  -- WaitOk checks: either k = pairN O Z, or (rem = O ∧ F k = lit 2 ∧ F (G k) <ₚ F x)
  let WaitOk : PR 3 :=
    let fr := PR.proj 1
    let x := one Aperture.Code.first (one Aperture.Code.first fr)
    let rem := one Aperture.Code.second (one Aperture.Code.first fr)
    let k := one Aperture.Code.first (one Aperture.Code.second fr)
    let kTag := one Aperture.Code.first k
    let kPay := one Aperture.Code.second k
    let isRet1 := pEq k (pair (inc .zero) .zero)
    let isAfter2 := pAnd (pEq rem (inc .zero))
      (pAnd (pEq kTag (constN 2)) (pLt (one Aperture.Code.first kPay) (one Aperture.Code.first x)))
    chooseZero isRet1 isAfter2 (inc .zero)
  have hW : ∀ x rem k aux expCh xCh : M,
      at3 WaitOk Z (shadowFrameM x rem k aux expCh) xCh = O ↔
        k = pairN O Z ∨ (rem = O ∧ Aperture.PRA.F k = lit 2 ∧ Aperture.PRA.F (G k) <ₚ Aperture.PRA.F x) := by
    intro x rem k aux expCh xCh
    unfold at3 WaitOk shadowFrameM
    have hp1 : push Z (push (pairN (pairN x rem) (pairN k (pairN aux expCh))) (push xCh Fin.elim0)) 1 =
        pairN (pairN x rem) (pairN k (pairN aux expCh)) := rfl
    simp only [chooseE, pEqE, pAndE, pLtE, pairE, incE, oneE, constN, const_model,
      Equations.proj, Equations.zero, hp1, fE, gE, fstPair, sndPair]
    change cond (if k = pairN O Z then O else Z)
      (if (if rem = O then O else Z) = O ∧
        (if (if Aperture.PRA.F k = lit 2 then O else Z) = O ∧
          (if Aperture.PRA.F (G k) <ₚ Aperture.PRA.F x then O else Z) = O then O else Z) = O then O else Z)
      O = O ↔ _
    by_cases h1 : k = pairN O Z
    · rw [ite_eq_left h1, condO]; exact ⟨fun _ => .inl h1, fun _ => rfl⟩
    · rw [ite_eq_right h1, condZ]; simp only [ite_one_iff]
      exact ⟨fun h => .inr h, fun h => h.resolve_left h1⟩
  have hPre : ∀ x : M, at2 Pre Z x = O := fun _ => by unfold at2 Pre; rw [incE, Equations.zero]; rfl
  have hPost : ∀ x y : M, at3 Post Z x y = O := fun _ _ => by unfold at3 Post; rw [incE, Equations.zero]; rfl
  have hhh : ∀ a b : M, at1 (left (.proj 0)) (pairN a b) = a := fun a b => by
    unfold at1; rw [leftE, Equations.proj]; exact fstPair a b
  have hres := close_rec_M treeCheckEntry treeCheckTurn 2 (left (.proj 0)) Pre Post WaitOk Z
    (fun x _ => by
      let tw := Aperture.PRA.F x; let Fw := G x
      have hx : x = pairN tw Fw := (StockPairRaw.pair_eta x).symm
      rw [hx, treeCheckTurn_eval]
      by_cases c0 : fieldM tw 0 = lit 0
      · rw [ite_eq_left c0]; exact .inl ⟨_, rfl, hPost _ _⟩
      rw [ite_eq_right c0]
      have hnz : tw ≠ Z := fun ez => c0 (by rw [ez, fieldM_Z, lit_zero])
      by_cases c1 : fieldM tw 0 = lit 1
      · rw [ite_eq_left c1]; exact .inl ⟨_, rfl, hPost _ _⟩
      rw [ite_eq_right c1]
      by_cases c2 : fieldM tw 0 = lit 2
      · rw [ite_eq_left c2]; exact .inl ⟨_, rfl, hPost _ _⟩
      rw [ite_eq_right c2]
      by_cases c3 : fieldM tw 0 = lit 3
      · rw [ite_eq_left c3]; exact .inl ⟨_, rfl, hPost _ _⟩
      rw [ite_eq_right c3]
      by_cases c4 : fieldM tw 0 = lit 4
      · rw [ite_eq_left c4]
        by_cases hm : memM (sPosM (eNegM (fieldM tw 1))) Fw = Z
        · rw [hm, condZ]; exact .inl ⟨Z, rfl, hPost _ _⟩
        · rw [condNZ hm]
          exact .inr ⟨by decide, _, _, rfl, by rw [hhh, hhh]; exact fieldM_lt_any hnz 2,
            hPre _, (hW ..).mpr (.inl rfl)⟩
      rw [ite_eq_right c4]
      by_cases c5 : fieldM tw 0 = lit 5
      · rw [ite_eq_left c5]
        by_cases hm : memM (sNegM (eNegM (fieldM tw 1))) Fw = Z
        · rw [hm, condZ]; exact .inl ⟨Z, rfl, hPost _ _⟩
        · rw [condNZ hm]
          exact .inr ⟨by decide, _, _, rfl, by rw [hhh, hhh]; exact fieldM_lt_any hnz 2,
            hPre _, (hW ..).mpr (.inl rfl)⟩
      rw [ite_eq_right c5]
      by_cases c6 : fieldM tw 0 = lit 6
      · rw [ite_eq_left c6]
        by_cases hm : memM (sPosM (eConjM (fieldM tw 1) (fieldM tw 2))) Fw = Z
        · rw [hm, condZ]; exact .inl ⟨Z, rfl, hPost _ _⟩
        · rw [condNZ hm]
          exact .inr ⟨by decide, _, _, rfl, by rw [hhh, hhh]; exact fieldM_lt_any hnz 3,
            hPre _, (hW ..).mpr (.inl rfl)⟩
      rw [ite_eq_right c6]
      by_cases c7 : fieldM tw 0 = lit 7
      · rw [ite_eq_left c7]
        by_cases hm : memM (sNegM (eConjM (fieldM tw 1) (fieldM tw 2))) Fw = Z
        · rw [hm, condZ]; exact .inl ⟨Z, rfl, hPost _ _⟩
        · rw [condNZ hm]
          refine .inr ⟨by decide, _, _, rfl, by rw [hhh, hhh]; exact fieldM_lt_any hnz 3,
            hPre _, (hW ..).mpr (.inr ⟨lit_one, fstPair _ _, ?_⟩)⟩
          rw [sndPair, fstPair, fstPair]; exact fieldM_lt_any hnz 4
      rw [ite_eq_right c7]
      by_cases c8 : fieldM tw 0 = lit 8
      · rw [ite_eq_left c8]
        by_cases hm : (if memM (sPosM (eAllM (fieldM tw 1) (fieldM tw 2))) Fw = O ∧
            at2 termOkPR (fieldM tw 1) (fieldM tw 3) = O then (O : M) else Z) = Z
        · rw [hm, condZ]; exact .inl ⟨Z, rfl, hPost _ _⟩
        · rw [condNZ hm]
          exact .inr ⟨by decide, _, _, rfl, by rw [hhh, hhh]; exact fieldM_lt_any hnz 4,
            hPre _, (hW ..).mpr (.inl rfl)⟩
      rw [ite_eq_right c8]
      by_cases c9 : fieldM tw 0 = lit 9
      · rw [ite_eq_left c9]
        by_cases hm : (if memM (sNegM (eAllM (fieldM tw 1) (fieldM tw 2))) Fw = O ∧
            at2 freshOkPR (pairN (fieldM tw 1) (fieldM tw 3)) (pairN (fieldM tw 2) Fw) = O then (O : M) else Z) = Z
        · rw [hm, condZ]; exact .inl ⟨Z, rfl, hPost _ _⟩
        · rw [condNZ hm]
          exact .inr ⟨by decide, _, _, rfl, by rw [hhh, hhh]; exact fieldM_lt_any hnz 4,
            hPre _, (hW ..).mpr (.inl rfl)⟩
      rw [ite_eq_right c9]
      by_cases c10 : fieldM tw 0 = lit 10
      · rw [ite_eq_left c10]
        by_cases hm : memM (sPosM (eApM (eAbsM (fieldM tw 1) (fieldM tw 2)) (fieldM tw 3))) Fw = Z
        · rw [hm, condZ]; exact .inl ⟨Z, rfl, hPost _ _⟩
        · rw [condNZ hm]
          exact .inr ⟨by decide, _, _, rfl, by rw [hhh, hhh]; exact fieldM_lt_any hnz 4,
            hPre _, (hW ..).mpr (.inl rfl)⟩
      rw [ite_eq_right c10]
      by_cases c11 : fieldM tw 0 = lit 11
      · rw [ite_eq_left c11]
        by_cases hm : memM (sNegM (eApM (eAbsM (fieldM tw 1) (fieldM tw 2)) (fieldM tw 3))) Fw = Z
        · rw [hm, condZ]; exact .inl ⟨Z, rfl, hPost _ _⟩
        · rw [condNZ hm]
          exact .inr ⟨by decide, _, _, rfl, by rw [hhh, hhh]; exact fieldM_lt_any hnz 4,
            hPre _, (hW ..).mpr (.inl rfl)⟩
      rw [ite_eq_right c11]
      exact .inl ⟨Z, rfl, hPost _ _⟩)
    (fun x rem k aux expCh xCh y hw _ => by
      rcases (hW ..).mp hw with rfl | ⟨rfl, hk2, hlt⟩
      · exact .inl ⟨y, treeCheckTurn_ret1 y, hPost _ _⟩
      · have hk : k = pairN (lit 2) (pairN (Aperture.PRA.F (G k)) (G (G k))) := by
          rw [StockPairRaw.pair_eta (G k), ← hk2, StockPairRaw.pair_eta]
        rw [hk, treeCheckTurn_afterLeft]
        by_cases hy : y = O
        · rw [ite_eq_left hy]
          refine .inr ⟨oneNeZero, _, _, rfl, ?_, hPre _, (hW ..).mpr (.inl rfl)⟩
          have hx1 : at1 (left (.proj 0)) x = Aperture.PRA.F x := by
            unfold at1; rw [leftE, Equations.proj]; rfl
          rw [hhh, hx1]; exact hlt
        · rw [ite_eq_right hy]; exact .inl ⟨Z, rfl, hPost _ _⟩)
    (pairN t F) (hPre _)
  exact hres.1

/-! ### Complete 12-lemma checked `Tree` constructor library (exact `↔` on every constructor!) -/

def trBotM : M := node0M 0
def trClashM (x y : M) : M := node2M 1 x y
def trClashEM (d : M) : M := node1M 2 d
def trImpossibleM (x d : M) : M := node2M 3 x d
def trNotTM (a p : M) : M := node2M 4 a p
def trNotFM (a p : M) : M := node2M 5 a p
def trAndTM (a b p : M) : M := node3M 6 a b p
def trAndFM (a b p q : M) : M := node4M 7 a b p q
def trAllTM (s a t p : M) : M := node4M 8 s a t p
def trFreshM (s a n p : M) : M := node4M 9 s a n p
def trBetaTM (s a t p : M) : M := node4M 10 s a t p
def trBetaFM (s a t p : M) : M := node4M 11 s a t p

/-- Exact one-step unfolding of `treeCheckM t F` for arbitrary `(t, F) : M × M`. -/
theorem treeCheckM_rec (t F : M) :
    let tag := fieldM t 0
    let f1 := fieldM t 1; let f2 := fieldM t 2; let f3 := fieldM t 3; let f4 := fieldM t 4
    let eLine := lineEndsM f1
    let eImp := lineEndsM f2
    treeCheckM t F =
      if tag = lit 0 then memM (sPosM eBotM) F
      else if tag = lit 1 then
        if memM (sPosM (eApM f1 f2)) F = O ∧ memM (sNegM (eApM f1 f2)) F = O then O else Z
      else if tag = lit 2 then
        if lineCheckM f1 F = O ∧ memM (sNegM (eEqM (Aperture.PRA.F eLine) (G eLine))) F = O then O else Z
      else if tag = lit 3 then
        if lineCheckM f2 F = O ∧ (if eImp = pairN (eSuccM f1) eZeroM then (O : M) else Z) = O then O else Z
      else if tag = lit 4 then
        if memM (sPosM (eNegM f1)) F = Z then Z else treeCheckM f2 (consN (sNegM f1) F)
      else if tag = lit 5 then
        if memM (sNegM (eNegM f1)) F = Z then Z else treeCheckM f2 (consN (sPosM f1) F)
      else if tag = lit 6 then
        if memM (sPosM (eConjM f1 f2)) F = Z then Z
        else treeCheckM f3 (consN (sPosM f1) (consN (sPosM f2) F))
      else if tag = lit 7 then
        if memM (sNegM (eConjM f1 f2)) F = Z then Z
        else if treeCheckM f3 (consN (sNegM f1) F) = O then treeCheckM f4 (consN (sNegM f2) F) else Z
      else if tag = lit 8 then
        if (if memM (sPosM (eAllM f1 f2)) F = O ∧ at2 termOkPR f1 f3 = O then (O : M) else Z) = Z then Z
        else treeCheckM f4 (consN (sPosM (plugM f3 Z f2)) F)
      else if tag = lit 9 then
        if (if memM (sNegM (eAllM f1 f2)) F = O ∧ at2 freshOkPR (pairN f1 f3) (pairN f2 F) = O then (O : M) else Z) = Z then Z
        else treeCheckM f4 (consN (sNegM (plugM (ePM f1 f3) Z f2)) F)
      else if tag = lit 10 then
        if memM (sPosM (eApM (eAbsM f1 f2) f3)) F = Z then Z
        else treeCheckM f4 (consN (sPosM (plugM f3 Z f2)) F)
      else if tag = lit 11 then
        if memM (sNegM (eApM (eAbsM f1 f2) f3)) F = Z then Z
        else treeCheckM f4 (consN (sNegM (plugM f3 Z f2)) F)
      else Z := by
  intro tag f1 f2 f3 f4 eLine eImp
  rw [treeCheckM_eq_closeVal]
  have hhh : ∀ a b : M, at1 (left (.proj 0)) (pairN a b) = a := fun a b => by
    unfold at1; rw [leftE, Equations.proj]; exact fstPair a b
  have hret : ∀ y : M, at1 treeCheckTurn (pairN (at1 treeCheckEntry (pairN t F)) Z) = doneM y →
      closeVal treeCheckEntry treeCheckTurn 2 (left (.proj 0)) (pairN t F) = y := fun y hy =>
    (clause_unfold_M (b := 2) (h := left (.proj 0)) (Nat.zero_le 2) (.ret hy)).2
  have hsub1 : ∀ {ch F' : M}, ch <ₚ t →
      at1 treeCheckTurn (pairN (at1 treeCheckEntry (pairN t F)) Z) = callM (pairN ch F') (pairN O Z) →
      closeVal treeCheckEntry treeCheckTurn 2 (left (.proj 0)) (pairN t F) = treeCheckM ch F' := by
    intro ch F' hlt hc
    have hloc : LocalM treeCheckTurn
        (fun a ans => at1 (left (.proj 0)) a <ₚ at1 (left (.proj 0)) (pairN t F) ∧
          Terminates treeCheckEntry treeCheckTurn 2 (left (.proj 0)) a ∧
          closeVal treeCheckEntry treeCheckTurn 2 (left (.proj 0)) a = ans)
        (pairN (at1 treeCheckEntry (pairN t F)) Z) (treeCheckM ch F') 1 :=
      .sub hc ⟨by rw [hhh, hhh]; exact hlt, treeCheck_terminates ch F', (treeCheckM_eq_closeVal ch F').symm⟩
        (.ret (treeCheckTurn_ret1 _))
    exact (clause_unfold_M (b := 2) (h := left (.proj 0)) (by decide) hloc).2
  have hev := treeCheckTurn_eval t F
  dsimp only at hev
  by_cases c0 : tag = lit 0
  · rw [ite_eq_left c0] at hev ⊢; exact hret _ hev
  rw [ite_eq_right c0] at hev ⊢
  have hnz : t ≠ Z := fun ez => c0 (by dsimp only [tag]; rw [ez, fieldM_Z, lit_zero])
  by_cases c1 : tag = lit 1
  · rw [ite_eq_left c1] at hev ⊢; exact hret _ hev
  rw [ite_eq_right c1] at hev ⊢
  by_cases c2 : tag = lit 2
  · rw [ite_eq_left c2] at hev ⊢; exact hret _ hev
  rw [ite_eq_right c2] at hev ⊢
  by_cases c3 : tag = lit 3
  · rw [ite_eq_left c3] at hev ⊢; exact hret _ hev
  rw [ite_eq_right c3] at hev ⊢
  by_cases c4 : tag = lit 4
  · rw [ite_eq_left c4] at hev ⊢
    by_cases hm : memM (sPosM (eNegM f1)) F = Z
    · rw [hm, condZ] at hev; rw [ite_eq_left hm]; exact hret Z hev
    · rw [condNZ hm] at hev; rw [ite_eq_right hm]; exact hsub1 (fieldM_lt_any hnz 2) hev
  rw [ite_eq_right c4] at hev ⊢
  by_cases c5 : tag = lit 5
  · rw [ite_eq_left c5] at hev ⊢
    by_cases hm : memM (sNegM (eNegM f1)) F = Z
    · rw [hm, condZ] at hev; rw [ite_eq_left hm]; exact hret Z hev
    · rw [condNZ hm] at hev; rw [ite_eq_right hm]; exact hsub1 (fieldM_lt_any hnz 2) hev
  rw [ite_eq_right c5] at hev ⊢
  by_cases c6 : tag = lit 6
  · rw [ite_eq_left c6] at hev ⊢
    by_cases hm : memM (sPosM (eConjM f1 f2)) F = Z
    · rw [hm, condZ] at hev; rw [ite_eq_left hm]; exact hret Z hev
    · rw [condNZ hm] at hev; rw [ite_eq_right hm]; exact hsub1 (fieldM_lt_any hnz 3) hev
  rw [ite_eq_right c6] at hev ⊢
  by_cases c7 : tag = lit 7
  · rw [ite_eq_left c7] at hev ⊢
    by_cases hm : memM (sNegM (eConjM f1 f2)) F = Z
    · rw [hm, condZ] at hev; rw [ite_eq_left hm]; exact hret Z hev
    · rw [condNZ hm] at hev; rw [ite_eq_right hm]
      by_cases hL : treeCheckM f3 (consN (sNegM f1) F) = O
      · rw [ite_eq_left hL]
        have hloc : LocalM treeCheckTurn
            (fun a ans => at1 (left (.proj 0)) a <ₚ at1 (left (.proj 0)) (pairN t F) ∧
              Terminates treeCheckEntry treeCheckTurn 2 (left (.proj 0)) a ∧
              closeVal treeCheckEntry treeCheckTurn 2 (left (.proj 0)) a = ans)
            (pairN (at1 treeCheckEntry (pairN t F)) Z) (treeCheckM f4 (consN (sNegM f2) F)) 2 :=
          .sub hev
            ⟨by rw [hhh, hhh]; exact fieldM_lt_any hnz 3, treeCheck_terminates _ _,
              (treeCheckM_eq_closeVal _ _).symm⟩
            (.sub (by rw [treeCheckTurn_afterLeft, ite_eq_left hL])
              ⟨by rw [hhh, hhh]; exact fieldM_lt_any hnz 4, treeCheck_terminates _ _,
                (treeCheckM_eq_closeVal _ _).symm⟩
              (.ret (treeCheckTurn_ret1 _)))
        exact (clause_unfold_M (b := 2) (h := left (.proj 0)) (Nat.le_refl 2) hloc).2
      · rw [ite_eq_right hL]
        have hloc : LocalM treeCheckTurn
            (fun a ans => at1 (left (.proj 0)) a <ₚ at1 (left (.proj 0)) (pairN t F) ∧
              Terminates treeCheckEntry treeCheckTurn 2 (left (.proj 0)) a ∧
              closeVal treeCheckEntry treeCheckTurn 2 (left (.proj 0)) a = ans)
            (pairN (at1 treeCheckEntry (pairN t F)) Z) Z 1 :=
          .sub hev
            ⟨by rw [hhh, hhh]; exact fieldM_lt_any hnz 3, treeCheck_terminates _ _,
              (treeCheckM_eq_closeVal _ _).symm⟩
            (.ret (by rw [treeCheckTurn_afterLeft, ite_eq_right hL]))
        exact (clause_unfold_M (b := 2) (h := left (.proj 0)) (by decide) hloc).2
  rw [ite_eq_right c7] at hev ⊢
  by_cases c8 : tag = lit 8
  · rw [ite_eq_left c8] at hev ⊢
    by_cases hm : (if memM (sPosM (eAllM f1 f2)) F = O ∧ at2 termOkPR f1 f3 = O then (O : M) else Z) = Z
    · rw [hm, condZ] at hev; rw [ite_eq_left hm]; exact hret Z hev
    · rw [condNZ hm] at hev; rw [ite_eq_right hm]; exact hsub1 (fieldM_lt_any hnz 4) hev
  rw [ite_eq_right c8] at hev ⊢
  by_cases c9 : tag = lit 9
  · rw [ite_eq_left c9] at hev ⊢
    by_cases hm : (if memM (sNegM (eAllM f1 f2)) F = O ∧ at2 freshOkPR (pairN f1 f3) (pairN f2 F) = O then (O : M) else Z) = Z
    · rw [hm, condZ] at hev; rw [ite_eq_left hm]; exact hret Z hev
    · rw [condNZ hm] at hev; rw [ite_eq_right hm]; exact hsub1 (fieldM_lt_any hnz 4) hev
  rw [ite_eq_right c9] at hev ⊢
  by_cases c10 : tag = lit 10
  · rw [ite_eq_left c10] at hev ⊢
    by_cases hm : memM (sPosM (eApM (eAbsM f1 f2) f3)) F = Z
    · rw [hm, condZ] at hev; rw [ite_eq_left hm]; exact hret Z hev
    · rw [condNZ hm] at hev; rw [ite_eq_right hm]; exact hsub1 (fieldM_lt_any hnz 4) hev
  rw [ite_eq_right c10] at hev ⊢
  by_cases c11 : tag = lit 11
  · rw [ite_eq_left c11] at hev ⊢
    by_cases hm : memM (sNegM (eApM (eAbsM f1 f2) f3)) F = Z
    · rw [hm, condZ] at hev; rw [ite_eq_left hm]; exact hret Z hev
    · rw [condNZ hm] at hev; rw [ite_eq_right hm]; exact hsub1 (fieldM_lt_any hnz 4) hev
  rw [ite_eq_right c11] at hev ⊢
  exact hret Z hev

private theorem memM_ne_zero_of_eq_one {m F : M} (h : memM m F = O) : memM m F ≠ Z := by
  rw [h]; exact oneNeZero

/-! #### Checked `Tree` constructor library (all 12 constructors, ready for D1 / D2 / D3!) -/

theorem treeCheck_bot {F : M} (hm : memM (sPosM eBotM) F = O) :
    treeCheckM trBotM F = O := by
  rw [treeCheckM_rec, trBotM, fieldM_node0_0]; peel_tag; exact hm

theorem treeCheck_clash {x y F : M}
    (hp : memM (sPosM (eApM x y)) F = O) (hn : memM (sNegM (eApM x y)) F = O) :
    treeCheckM (trClashM x y) F = O := by
  rw [treeCheckM_rec, trClashM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
  exact ite_one_iff.mpr ⟨hp, hn⟩

theorem treeCheck_clashE {d F : M}
    (hd : lineCheckM d F = O)
    (hn : memM (sNegM (eEqM (Aperture.PRA.F (lineEndsM d)) (G (lineEndsM d)))) F = O) :
    treeCheckM (trClashEM d) F = O := by
  rw [treeCheckM_rec, trClashEM, fieldM_node1_0, fieldM_node1_1]; peel_tag
  exact ite_one_iff.mpr ⟨hd, hn⟩

theorem treeCheck_impossible {x d F : M}
    (hd : lineCheckM d F = O) (he : lineEndsM d = pairN (eSuccM x) eZeroM) :
    treeCheckM (trImpossibleM x d) F = O := by
  rw [treeCheckM_rec, trImpossibleM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
  exact ite_one_iff.mpr ⟨hd, ite_eq_left he⟩

theorem treeCheck_notT {a p F : M}
    (hm : memM (sPosM (eNegM a)) F = O) (hp : treeCheckM p (consN (sNegM a) F) = O) :
    treeCheckM (trNotTM a p) F = O := by
  rw [treeCheckM_rec, trNotTM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
  rw [ite_eq_right (memM_ne_zero_of_eq_one hm)]; exact hp

theorem treeCheck_notF {a p F : M}
    (hm : memM (sNegM (eNegM a)) F = O) (hp : treeCheckM p (consN (sPosM a) F) = O) :
    treeCheckM (trNotFM a p) F = O := by
  rw [treeCheckM_rec, trNotFM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
  rw [ite_eq_right (memM_ne_zero_of_eq_one hm)]; exact hp

theorem treeCheck_andT {a b p F : M}
    (hm : memM (sPosM (eConjM a b)) F = O)
    (hp : treeCheckM p (consN (sPosM a) (consN (sPosM b) F)) = O) :
    treeCheckM (trAndTM a b p) F = O := by
  rw [treeCheckM_rec, trAndTM, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]; peel_tag
  rw [ite_eq_right (memM_ne_zero_of_eq_one hm)]; exact hp

theorem treeCheck_andF {a b p q F : M}
    (hm : memM (sNegM (eConjM a b)) F = O)
    (hp : treeCheckM p (consN (sNegM a) F) = O)
    (hq : treeCheckM q (consN (sNegM b) F) = O) :
    treeCheckM (trAndFM a b p q) F = O := by
  rw [treeCheckM_rec, trAndFM, fieldM_node4_0, fieldM_node4_1, fieldM_node4_2, fieldM_node4_3, fieldM_node4_4]
  peel_tag
  rw [ite_eq_right (memM_ne_zero_of_eq_one hm), ite_eq_left hp]; exact hq

theorem treeCheck_allT {s a t p F : M}
    (hm : memM (sPosM (eAllM s a)) F = O)
    (ht : wfEM t = O ∧ closedEM t Z = O)
    (hp : treeCheckM p (consN (sPosM (plugM t Z a)) F) = O) :
    treeCheckM (trAllTM s a t p) F = O := by
  rw [treeCheckM_rec, trAllTM, fieldM_node4_0, fieldM_node4_1, fieldM_node4_2, fieldM_node4_3, fieldM_node4_4]
  peel_tag
  have hc : (if memM (sPosM (eAllM s a)) F = O ∧ at2 termOkPR s t = O then (O : M) else Z) = O :=
    ite_one_iff.mpr ⟨hm, (termOkM_iff s t).mpr ht⟩
  rw [hc, ite_eq_right oneNeZero]; exact hp

theorem treeCheck_fresh {s a n p F : M}
    (hm : memM (sNegM (eAllM s a)) F = O)
    (ha : roofM a ≤ₚ n) (hF : brRoofM F ≤ₚ n)
    (hp : treeCheckM p (consN (sNegM (plugM (ePM s n) Z a)) F) = O) :
    treeCheckM (trFreshM s a n p) F = O := by
  rw [treeCheckM_rec, trFreshM, fieldM_node4_0, fieldM_node4_1, fieldM_node4_2, fieldM_node4_3, fieldM_node4_4]
  peel_tag
  have hc : (if memM (sNegM (eAllM s a)) F = O ∧ at2 freshOkPR (pairN s n) (pairN a F) = O then (O : M) else Z) = O :=
    ite_one_iff.mpr ⟨hm, (freshOkM_iff s n a F).mpr ⟨ha, hF⟩⟩
  rw [hc, ite_eq_right oneNeZero]; exact hp

theorem treeCheck_betaT {s a t p F : M}
    (hm : memM (sPosM (eApM (eAbsM s a) t)) F = O)
    (hp : treeCheckM p (consN (sPosM (plugM t Z a)) F) = O) :
    treeCheckM (trBetaTM s a t p) F = O := by
  rw [treeCheckM_rec, trBetaTM, fieldM_node4_0, fieldM_node4_1, fieldM_node4_2, fieldM_node4_3, fieldM_node4_4]
  peel_tag
  rw [ite_eq_right (memM_ne_zero_of_eq_one hm)]; exact hp

theorem treeCheck_betaF {s a t p F : M}
    (hm : memM (sNegM (eApM (eAbsM s a) t)) F = O)
    (hp : treeCheckM p (consN (sNegM (plugM t Z a)) F) = O) :
    treeCheckM (trBetaFM s a t p) F = O := by
  rw [treeCheckM_rec, trBetaFM, fieldM_node4_0, fieldM_node4_1, fieldM_node4_2, fieldM_node4_3, fieldM_node4_4]
  peel_tag
  rw [ite_eq_right (memM_ne_zero_of_eq_one hm)]; exact hp

/-! #### Checked `Line` constructor library (remaining 6 constructors complementing `Strip`) -/

def lnIHypM (x y i : M) : M := node3M 0 x y i

theorem lineCheck_hyp {x y F : M} (hm : memM (sPosM (eEqM x y)) F = O) :
    lineCheckM (lnHypM x y) F = O ∧ lineEndsM (lnHypM x y) = pairN x y := by
  refine ⟨?_, ?_⟩
  · rw [lineCheckM_rec, lnHypM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; exact hm
  · rw [lineEndsM_rec, lnHypM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag

theorem lineCheck_refl (x F : M) :
    lineCheckM (lnReflM x) F = O ∧ lineEndsM (lnReflM x) = pairN x x := by
  refine ⟨?_, ?_⟩
  · rw [lineCheckM_rec, lnReflM, fieldM_node1_0]; peel_tag
  · rw [lineEndsM_rec, lnReflM, fieldM_node1_0, fieldM_node1_1]; peel_tag

theorem lineCheck_addZ (a F : M) :
    lineCheckM (lnAddZM a) F = O ∧ lineEndsM (lnAddZM a) = pairN (eAddM a eZeroM) a := by
  refine ⟨?_, ?_⟩
  · rw [lineCheckM_rec, lnAddZM, fieldM_node1_0]; peel_tag
  · rw [lineEndsM_rec, lnAddZM, fieldM_node1_0, fieldM_node1_1]; peel_tag

theorem lineCheck_addS (a b F : M) :
    lineCheckM (lnAddSM a b) F = O ∧
    lineEndsM (lnAddSM a b) = pairN (eAddM a (eSuccM b)) (eSuccM (eAddM a b)) := by
  refine ⟨?_, ?_⟩
  · rw [lineCheckM_rec, lnAddSM, fieldM_node2_0]; peel_tag
  · rw [lineEndsM_rec, lnAddSM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag

theorem lineCheck_mulZ (a F : M) :
    lineCheckM (lnMulZM a) F = O ∧ lineEndsM (lnMulZM a) = pairN (eMulM a eZeroM) eZeroM := by
  refine ⟨?_, ?_⟩
  · rw [lineCheckM_rec, lnMulZM, fieldM_node1_0]; peel_tag
  · rw [lineEndsM_rec, lnMulZM, fieldM_node1_0, fieldM_node1_1]; peel_tag

theorem lineCheck_mulS (a b F : M) :
    lineCheckM (lnMulSM a b) F = O ∧
    lineEndsM (lnMulSM a b) = pairN (eMulM a (eSuccM b)) (eAddM (eMulM a b) a) := by
  refine ⟨?_, ?_⟩
  · rw [lineCheckM_rec, lnMulSM, fieldM_node2_0]; peel_tag
  · rw [lineEndsM_rec, lnMulSM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag

/-! ### Exact frozen arbitrary-model contracts for providers `make0..make5` -/

/-- Exact coded request `pairN scope (pairN ctx target)` matching `Rep.request` (`StockSponsorCompScope`). -/
def reqM (scope ctx target : M) : M := pairN scope (pairN ctx target)

/-- Exact obligation for provider `i` (`make0..make5`): on the ACTUAL PR output of `makeI.out.pr`
for any (possibly nonstandard) model element `req` and rule word `r`, the emitted `Tree` word
satisfies `treeCheckM (at1 makeI.out.pr (pairN req r)) target = O`. -/
def ProviderSound (M : Type) [Ops M] [Model M]
    (pr : PR 1) (Pre : M → M → M → M → Prop) : Prop :=
  ∀ scope ctx target rule : M,
    Pre scope ctx target rule →
    treeCheckM (at1 pr (pairN (reqM scope ctx target) rule)) target = O

#print axioms plugM_rec
#print axioms closedEM_rec
#print axioms closedEM_mono
#print axioms wfEM_rec
#print axioms plugM_of_closed_wf
#print axioms paintEM_plug
#print axioms paintEM_extend_fresh
#print axioms paintBrM_extend_fresh
#print axioms closedRenM_compRenM
#print axioms paintEM_compRenM
#print axioms paintBrM_compRenM
#print axioms iLineSlotsM_paintLineM
#print axioms iLineCheckM_paintLineM
#print axioms treeCheck_terminates
#print axioms treeCheckM_rec
#print axioms treeCheck_andF
#print axioms treeCheck_fresh

end StockSponsor.PRA
