import StockSponsorPRACellsLaws

/-!
**Search terms** · arbitrary PRA model | explicit-slot ILine | pLt | iLineSlotsPR |
iLineCheckPR | iLineSlotsM_rec | iLineCheckM_rec | specialization-invariant line slots

Additive explicit-slot indexed line (`ILine`) PR predicates and unfolding laws over
`StockSponsorPRACellsLaws`, preserving `StockSponsorPRACells` and `StockSponsorPRAPendingLineTables`
(`legacyPrice`, `legacyCheck`) unchanged.

Tag-0 hypothesis nodes carry their compile-time occurrence slot `i` explicitly in field 3
(`node3M 0 x y i`), so `iLineSlotsPR` does not depend on the runtime branch `F` and remains
invariant under eigen-parameter specialization even when distinct hypotheses collide.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA
open Aperture.Bridge (PR)
open Aperture.Code (one two inc chooseZero sub pair)
open Aperture.PRA
open Aperture.PRA.StockWordFields (push_model)
open Aperture.PRA.StockRawAppend (app appPR app_exact value_model)
open StockIndexedUnifiedPRScaffold (valuePR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRTable (priorPR tablePR appendPR)
open StockIndexedUnifiedPRTableAt (tableAt appendAt)
open StockIndexedUnifiedPRArithmetic (field matchTag)

attribute [local instance] Classical.propDecidable

variable {M : Type} [Ops M] [Model M]

def pLt {k : Nat} (a b : PR k) : PR k :=
  chooseZero (sub (inc a) b) (inc .zero) .zero

theorem pLtE {k : Nat} (a b : PR k) (args : Fin k → M) :
    eval (pLt a b) args = if eval a args <ₚ eval b args then O else Z := by
  unfold pLt; rw [chooseE, subE, incE]
  by_cases h : eval a args <ₚ eval b args
  · rw [h, condZ, ite_eq_left h, incE, Equations.zero]; rfl
  · rw [condNZ h, ite_eq_right h, Equations.zero]

/-- Explicit-slot indexed line (`ILine`) slot extraction: tag 0 (`node3M 0 x y i`) carries its
compile-time occurrence slot `i` in field 3, so `iLineSlotsPR` does NOT depend on `F` and is
preserved identically under runtime eigen-parameter specialization even when distinct hypotheses collide. -/
def iLineSlotsStepPR : PR 2 :=
  let d := PR.proj 0
  let t := PR.proj 1
  let f1 := field d 1
  let f2 := field d 2
  let s1 := priorPR d f1 t
  let s2 := priorPR d f2 t
  matchTag d 0 (pushPR (field d 3) .zero)
    (matchTag d 2 s1
    (matchTag d 3 (two appPR s1 s2)
    (matchTag d 4 s1
    (matchTag d 5 (two appPR s1 s2)
    (matchTag d 6 (two appPR s1 s2)
    (matchTag d 7 (priorPR d (field d 3) t) .zero))))))

def iLineSlotsPR : PR 1 := appendPR iLineSlotsStepPR
def iLineSlotsM (d : M) : M := at1 iLineSlotsPR d

/-- Explicit-slot indexed line check `at2 iLineCheckPR d F = O`: tag 0 checks
`field d 3 < lenPR F` and `valAt (field d 3) F = sPos (eEq (field d 1) (field d 2))`. -/
def iLineCheckStepPR : PR 3 :=
  let d := PR.proj 0
  let t := PR.proj 1
  let F := PR.proj 2
  let f1 := field d 1
  let f2 := field d 2
  let f3 := field d 3
  let c1 := priorPR d f1 t
  let c2 := priorPR d f2 t
  let c3 := priorPR d f3 t
  let e1 := one lineEndsPR f1
  let e2 := one lineEndsPR f2
  let e3 := one lineEndsPR f3
  matchTag d 0 (pAnd (pLt f3 (one lenPR F)) (pEq (valuePR f3 F) (pNode1 17 (pNode2 8 f1 f2))))
    (matchTag d 1 (inc .zero)
    (matchTag d 2 c1
    (matchTag d 3 (pAnd c1 (pAnd c2 (pEq (one Aperture.Code.second e1) (one Aperture.Code.first e2))))
    (matchTag d 4 c1
    (matchTag d 5 (pAnd c1 c2)
    (matchTag d 6 (pAnd c1 c2)
    (matchTag d 7 (pAnd c3 (pEq e3 (pair (pNode1 3 f1) (pNode1 3 f2))))
    (matchTag d 8 (inc .zero)
    (matchTag d 9 (inc .zero)
    (matchTag d 10 (inc .zero)
    (matchTag d 11 (inc .zero) .zero)))))))))))

def iLineCheckPR : PR 2 := appendAt iLineCheckStepPR
def iLineCheckM (d F : M) : M := at2 iLineCheckPR d F

theorem iLineSlotsM_unfold (d : M) :
    let tb := at1 (tablePR iLineSlotsStepPR) d
    let s1 := valAtM (d ⊖ₚ S (fieldM d 1)) tb
    let s2 := valAtM (d ⊖ₚ S (fieldM d 2)) tb
    let s3 := valAtM (d ⊖ₚ S (fieldM d 3)) tb
    let t := fieldM d 0
    iLineSlotsM d =
      if t = lit 0 then consN (fieldM d 3) Z
      else if t = lit 2 then s1
      else if t = lit 3 then app s1 s2
      else if t = lit 4 then s1
      else if t = lit 5 then app s1 s2
      else if t = lit 6 then app s1 s2
      else if t = lit 7 then s3
      else Z := by
  intro tb s1 s2 s3 t
  rw [iLineSlotsM, iLineSlotsPR, appendPR_eq]
  change at2 iLineSlotsStepPR d tb = _
  unfold at2 iLineSlotsStepPR
  have hp0 : push d (push tb Fin.elim0) 0 = d := rfl
  have hp1 : push d (push tb Fin.elim0) 1 = tb := rfl
  simp only [pMatchIte, push_model, twoE, priorE, fieldE, Equations.proj,
    Equations.zero, hp0, hp1, app_exact]
  rfl

theorem iLineCheckM_unfold (d F : M) :
    let tb := at2 (tableAt iLineCheckStepPR) d F
    let f1 := fieldM d 1
    let f2 := fieldM d 2
    let f3 := fieldM d 3
    let c1 := valAtM (d ⊖ₚ S f1) tb
    let c2 := valAtM (d ⊖ₚ S f2) tb
    let c3 := valAtM (d ⊖ₚ S f3) tb
    let t := fieldM d 0
    iLineCheckM d F =
      if t = lit 0 then
        if (if f3 <ₚ at1 lenPR F then (O : M) else Z) = O ∧
            (if valAtM f3 F = sPosM (eEqM f1 f2) then (O : M) else Z) = O
        then O else Z
      else if t = lit 1 then O
      else if t = lit 2 then c1
      else if t = lit 3 then
        if c1 = O ∧
            (if c2 = O ∧
              (if G (lineEndsM f1) = Aperture.PRA.F (lineEndsM f2) then (O : M) else Z) = O
            then (O : M) else Z) = O
        then O else Z
      else if t = lit 4 then c1
      else if t = lit 5 then
        if c1 = O ∧ c2 = O then O else Z
      else if t = lit 6 then
        if c1 = O ∧ c2 = O then O else Z
      else if t = lit 7 then
        if c3 = O ∧
            (if lineEndsM f3 = pairN (eSuccM f1) (eSuccM f2) then (O : M) else Z) = O
        then O else Z
      else if t = lit 8 then O
      else if t = lit 9 then O
      else if t = lit 10 then O
      else if t = lit 11 then O
      else Z := by
  intro tb f1 f2 f3 c1 c2 c3 t
  rw [iLineCheckM, iLineCheckPR, appendAt_eq]
  change at3 iLineCheckStepPR d tb F = _
  unfold at3 iLineCheckStepPR
  have hp0 : push d (push tb (push F Fin.elim0)) 0 = d := rfl
  have hp1 : push d (push tb (push F Fin.elim0)) 1 = tb := rfl
  have hp2 : push d (push tb (push F Fin.elim0)) 2 = F := rfl
  simp only [pMatchIte, pAndE, pLtE, pEqE, pNode1E, pNode2E, pairE, value_model, oneE,
    priorE, fieldE, incE, Equations.proj, Equations.zero, hp0, hp1, hp2, fE, gE]
  rfl

theorem iLineSlotsM_rec (d : M) :
    let t := fieldM d 0
    let f1 := fieldM d 1
    let f2 := fieldM d 2
    let f3 := fieldM d 3
    iLineSlotsM d =
      if t = lit 0 then consN f3 Z
      else if t = lit 2 then iLineSlotsM f1
      else if t = lit 3 then app (iLineSlotsM f1) (iLineSlotsM f2)
      else if t = lit 4 then iLineSlotsM f1
      else if t = lit 5 then app (iLineSlotsM f1) (iLineSlotsM f2)
      else if t = lit 6 then app (iLineSlotsM f1) (iLineSlotsM f2)
      else if t = lit 7 then iLineSlotsM f3
      else Z := by
  intro t f1 f2 f3
  rw [iLineSlotsM_unfold]
  by_cases h0 : t = lit 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    have hnz : d ≠ Z := nz_of_field0_ne_zero (by rwa [lit_zero] at h0)
    rw [priorM_tableM iLineSlotsStepPR (fieldM_lt_any hnz 1),
      priorM_tableM iLineSlotsStepPR (fieldM_lt_any hnz 2),
      priorM_tableM iLineSlotsStepPR (fieldM_lt_any hnz 3)]
    rfl

theorem iLineCheckM_rec (d F : M) :
    let t := fieldM d 0
    let f1 := fieldM d 1
    let f2 := fieldM d 2
    let f3 := fieldM d 3
    iLineCheckM d F =
      if t = lit 0 then
        if (if f3 <ₚ at1 lenPR F then (O : M) else Z) = O ∧
            (if valAtM f3 F = sPosM (eEqM f1 f2) then (O : M) else Z) = O
        then O else Z
      else if t = lit 1 then O
      else if t = lit 2 then iLineCheckM f1 F
      else if t = lit 3 then
        if iLineCheckM f1 F = O ∧
            (if iLineCheckM f2 F = O ∧
              (if G (lineEndsM f1) = Aperture.PRA.F (lineEndsM f2) then (O : M) else Z) = O
            then (O : M) else Z) = O
        then O else Z
      else if t = lit 4 then iLineCheckM f1 F
      else if t = lit 5 then
        if iLineCheckM f1 F = O ∧ iLineCheckM f2 F = O then O else Z
      else if t = lit 6 then
        if iLineCheckM f1 F = O ∧ iLineCheckM f2 F = O then O else Z
      else if t = lit 7 then
        if iLineCheckM f3 F = O ∧
            (if lineEndsM f3 = pairN (eSuccM f1) (eSuccM f2) then (O : M) else Z) = O
        then O else Z
      else if t = lit 8 then O
      else if t = lit 9 then O
      else if t = lit 10 then O
      else if t = lit 11 then O
      else Z := by
  intro t f1 f2 f3
  rw [iLineCheckM_unfold]
  by_cases h0 : t = lit 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    have hnz : d ≠ Z := nz_of_field0_ne_zero (by rwa [lit_zero] at h0)
    rw [priorM_tableAtM iLineCheckStepPR F (fieldM_lt_any hnz 1),
      priorM_tableAtM iLineCheckStepPR F (fieldM_lt_any hnz 2),
      priorM_tableAtM iLineCheckStepPR F (fieldM_lt_any hnz 3)]
    rfl

#print axioms pLtE
#print axioms iLineSlotsM_rec
#print axioms iLineCheckM_rec

end StockSponsor.PRA
