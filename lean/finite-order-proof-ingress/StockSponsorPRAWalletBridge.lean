import StockSponsorPRAResidual
import StockPRAWallet

/-!
**Search terms** · object-PRA wallet bridge | StockWallet integration |
non-exhaustion to descent | certifiedPR | lessPR | provesPR | five local rules

Integrates the generic arbitrary-PRA-model non-exhaustion theorem
`Aperture.PRA.StockWallet.no_exhaustion` with the exact object-PRA comparator
reduction `StockSponsor.PRA.exact_residual_M`.

For any coded Stock wallet `WalletSpec`, this module derives the literal
target object-PRA formula
`provesPR(p) = 1 → lessPR(certifiedPR(p, n+1), certifiedPR(p, n)) = 1`
(and the full two-index order embedding) relative to exactly the five
quantifier-free local wallet rules, and provides plain-PRA discharge interfaces
(`byProofs`, `byModels`, `byStepLaw`).

The remaining open mathematical obligation is instantiating `WalletSpec` and
proving its five local laws uniformly in every PRA model for the genuine
source-derived original Stock run.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA
open Aperture.Bridge (PR)
open Aperture.PRA
open Aperture.PRA.Object (Tm Fm Theory Derives plain Satisfies complete discharge)
open StockSponsorOriginalRawProof (provesPR)
open StockSponsor.Number (nextPR withdrawPR closedPR)
open StockSponsorSeedDomain (lessPR certifiedPR)

section BridgeLemmas
variable {M : Type} [Ops M] [Model M]

theorem run_eq_iterM (step : PR 1) (n s : M) :
    run step n s = iterM step n s := by
  refine Model.induction (fun t => run step t s = iterM step t s)
    (by unfold run iterM; pra_matrix) ?_ ?_ n
  · rw [runZ, iterM_Z]
  · intro t ih
    rw [runS, ih, iterM_S]

theorem withdrawM_eq_strip (n b : M) :
    withdrawM n b = StockPaidStrip.withdraw nextPR n b := by
  rw [withdrawM_eq_iter, StockPaidStrip.withdraw, run_eq_iterM]
  rfl

end BridgeLemmas

/-- A PR-coded wallet state machine paired with the exact Stock unit step `nextPR`. -/
structure WalletSpec where
  init : PR 1
  ok : PR 1
  charge : PR 1
  next : PR 1
  debt : PR 1
  price : PR 1

def WalletSpec.abi (w : WalletSpec) : StockWallet.ABI :=
  { ok := w.ok
    charge := w.charge
    next := w.next
    debt := w.debt
    price := w.price
    unit := nextPR }

/-- The five local arbitrary-PRA-model laws required of a coded Stock wallet. -/
structure WalletSpec.Local (M : Type) [Ops M] [Model M] (w : WalletSpec) : Prop where
  initOk : ∀ p : M, at1 provesPR p = O → at1 w.ok (at1 w.init p) = O
  initPrice : ∀ p : M, at1 provesPR p = O → at1 w.price (at1 w.init p) = at1 closedPR p
  stepOk : ∀ c : M, at1 w.ok c = O → at1 w.ok (at1 w.next c) = O
  stepWithdraw : ∀ c : M, at1 w.ok c = O →
    withdrawM (at1 w.charge c) (at1 w.price c) = S (at1 w.price (at1 w.next c))
  quietDebt : ∀ c : M, at1 w.ok c = O → at1 w.charge c = Z →
    at1 w.debt (at1 w.next c) <ₚ at1 w.debt c

namespace WalletSpec
variable {M : Type} [Ops M] [Model M]

theorem Local.toStepLaw {w : WalletSpec} (h : w.Local M) :
    StockWallet.StepLaw (M := M) w.abi where
  quiet :=
    { preserve := fun c ok _ => h.stepOk c ok
      decrease := fun c ok hz => h.quietDebt c ok hz
      equalPrice := fun c ok hz => by
        have hw := h.stepWithdraw c ok
        change at1 w.charge c = Z at hz
        rw [hz, withdrawM_Z] at hw
        exact (Equations.inj _ _ hw).symm }
  paid := fun c ok _ =>
    ⟨h.stepOk c ok, by
      change StockPaidStrip.withdraw nextPR (at1 w.charge c) (at1 w.price c) =
        S (at1 w.price (at1 w.next c))
      rw [← withdrawM_eq_strip]
      exact h.stepWithdraw c ok⟩

theorem no_exhaustion_of_stepLaw (w : WalletSpec)
    (initOk : ∀ p : M, at1 provesPR p = O → at1 w.ok (at1 w.init p) = O)
    (initPrice : ∀ p : M, at1 provesPR p = O → at1 w.price (at1 w.init p) = at1 closedPR p)
    (law : StockWallet.StepLaw (M := M) w.abi)
    (p n : M) (ok : at1 provesPR p = O) :
    withdrawM n (at1 closedPR p) ≠ Z := by
  rw [← initPrice p ok, withdrawM_eq_strip]
  exact StockWallet.no_exhaustion w.abi law (at1 w.init p) (initOk p ok) n

theorem Local.no_exhaustion {w : WalletSpec} (h : w.Local M) (p n : M)
    (ok : at1 provesPR p = O) :
    withdrawM n (at1 closedPR p) ≠ Z :=
  no_exhaustion_of_stepLaw w h.initOk h.initPrice h.toStepLaw p n ok

theorem Local.descent_M {w : WalletSpec} (h : w.Local M) (p n : M)
    (ok : at1 provesPR p = O) :
    at2 lessPR (at2 certifiedPR p (S n)) (at2 certifiedPR p n) = O :=
  (exact_residual_M p n ok).mpr (h.no_exhaustion p (S n) ok)

theorem Local.order_M {w : WalletSpec} (h : w.Local M) (p i j : M)
    (ok : at1 provesPR p = O) :
    at2 lessPR (at2 certifiedPR p j) (at2 certifiedPR p i) = O ↔ i <ₚ j := by
  rw [exact_order_M p i j ok]
  exact ⟨fun r => r.1, fun hlt => ⟨hlt, h.no_exhaustion p j ok⟩⟩

end WalletSpec

namespace Object
open WalletSpec

/-- Full two-index reverse order embedding in object PRA:
    `provesPR(p) = 1 → (lessPR(certifiedPR(p, j), certifiedPR(p, i)) = 1 ↔ i < j)`
    with `p = var 0`, `j = var 1`, `i = var 2`. -/
def orderEmbedMatrix : Fm :=
  let j := Tm.var 1
  let i := Tm.var 2
  let ltIJ := Fm.eq (.two (Aperture.Code.sub (.proj 0) (.proj 1)) i.succ j) .zero
  let lessJI := yes (.two lessPR (markTm j) (markTm i))
  Fm.imp acceptedFm (iffFm lessJI ltIJ)

section Rules
variable (w : WalletSpec)

def okState : Fm := yes (.one w.ok (.var 0))

/-- `provesPR(p) = 1 → ok(init(p)) = 1`. -/
def initOkRule : Fm :=
  Fm.imp acceptedFm (yes (.one w.ok (.one w.init (.var 0))))

/-- `provesPR(p) = 1 → price(init(p)) = closedPR(p)`. -/
def initPriceRule : Fm :=
  Fm.imp acceptedFm (Fm.eq (.one w.price (.one w.init (.var 0))) (.one closedPR (.var 0)))

/-- `ok(c) = 1 → ok(next(c)) = 1`. -/
def stepOkRule : Fm :=
  Fm.imp (okState w) (yes (.one w.ok (.one w.next (.var 0))))

/-- `ok(c) = 1 → withdrawPR(charge(c), price(c)) = price(next(c)) + 1`. -/
def stepWithdrawRule : Fm :=
  Fm.imp (okState w)
    (Fm.eq (.two withdrawPR (.one w.charge (.var 0)) (.one w.price (.var 0)))
      (.succ (.one w.price (.one w.next (.var 0)))))

/-- `ok(c) = 1 → charge(c) = 0 → debt(next(c)) < debt(c)`. -/
def quietDebtRule : Fm :=
  Fm.imp (okState w)
    (Fm.imp (Fm.eq (.one w.charge (.var 0)) .zero)
      (Fm.eq (.two (Aperture.Code.sub (.proj 0) (.proj 1))
        (.succ (.one w.debt (.one w.next (.var 0)))) (.one w.debt (.var 0))) .zero))

def walletRules : Theory :=
  fun a => a ∈ [initOkRule w, initPriceRule w, stepOkRule w, stepWithdrawRule w, quietDebtRule w]

section Interpretation
variable {M : Type} [Ops M] [Model M]

omit [Model M] in
theorem readInitOk (ν : Nat → M) :
    (initOkRule w).holds ν ↔
      (at1 provesPR (ν 0) = O → at1 w.ok (at1 w.init (ν 0)) = O) := by
  simp only [initOkRule, Fm.holds, readAccepted, readYes, Tm.valOne, Tm.val]

omit [Model M] in
theorem readInitPrice (ν : Nat → M) :
    (initPriceRule w).holds ν ↔
      (at1 provesPR (ν 0) = O → at1 w.price (at1 w.init (ν 0)) = at1 closedPR (ν 0)) := by
  simp only [initPriceRule, Fm.holds, readAccepted, Tm.valOne, Tm.val]

omit [Model M] in
theorem readStepOk (ν : Nat → M) :
    (stepOkRule w).holds ν ↔
      (at1 w.ok (ν 0) = O → at1 w.ok (at1 w.next (ν 0)) = O) := by
  simp only [stepOkRule, okState, Fm.holds, readYes, Tm.valOne, Tm.val]

omit [Model M] in
theorem readStepWithdraw (ν : Nat → M) :
    (stepWithdrawRule w).holds ν ↔
      (at1 w.ok (ν 0) = O →
        withdrawM (at1 w.charge (ν 0)) (at1 w.price (ν 0)) = S (at1 w.price (at1 w.next (ν 0)))) := by
  simp only [stepWithdrawRule, okState, Fm.holds, readYes, Tm.valTwo, Tm.valOne, Tm.valSucc, Tm.val]
  rfl

theorem readQuietDebt (ν : Nat → M) :
    (quietDebtRule w).holds ν ↔
      (at1 w.ok (ν 0) = O → at1 w.charge (ν 0) = Z →
        at1 w.debt (at1 w.next (ν 0)) <ₚ at1 w.debt (ν 0)) := by
  simp only [quietDebtRule, okState, Fm.holds, readYes, Tm.valTwo, Tm.valOne, Tm.valSucc,
    Tm.valZero, Tm.val]
  have hsub : at2 (Aperture.Code.sub (.proj 0) (.proj 1))
      (S (at1 w.debt (at1 w.next (ν 0)))) (at1 w.debt (ν 0)) =
      S (at1 w.debt (at1 w.next (ν 0))) ⊖ₚ at1 w.debt (ν 0) := by
    unfold at2
    rw [subE, Equations.proj, Equations.proj]; rfl
  rw [hsub]
  rfl

theorem readWalletRules : Satisfies M (walletRules w) ↔ w.Local M := by
  constructor
  · intro sat
    exact
      { initOk := fun p => (readInitOk w (fun _ => p)).mp (sat _ (by simp [walletRules]) _)
        initPrice := fun p => (readInitPrice w (fun _ => p)).mp (sat _ (by simp [walletRules]) _)
        stepOk := fun c => (readStepOk w (fun _ => c)).mp (sat _ (by simp [walletRules]) _)
        stepWithdraw := fun c => (readStepWithdraw w (fun _ => c)).mp (sat _ (by simp [walletRules]) _)
        quietDebt := fun c => (readQuietDebt w (fun _ => c)).mp (sat _ (by simp [walletRules]) _) }
  · intro loc f hf ν
    simp only [walletRules, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (readInitOk w ν).mpr (loc.initOk (ν 0))
    · exact (readInitPrice w ν).mpr (loc.initPrice (ν 0))
    · exact (readStepOk w ν).mpr (loc.stepOk (ν 0))
    · exact (readStepWithdraw w ν).mpr (loc.stepWithdraw (ν 0))
    · exact (readQuietDebt w ν).mpr (loc.quietDebt (ν 0))

end Interpretation

/-- Object-PRA derivation of non-exhaustion relative to the five local wallet rules. -/
theorem nonExhaustion_derivation : Derives (walletRules w) [] nonExhaustionMatrix := by
  apply complete
  intro M _ _ sat ν _
  rw [readNonExhaustion]
  exact ((readWalletRules w).mp sat).no_exhaustion (ν 0) (S (ν 1))

/-- Object-PRA derivation of the literal target descent formula relative to the five local rules. -/
theorem descent_derivation : Derives (walletRules w) [] targetMatrix := by
  apply complete
  intro M _ _ sat ν _
  rw [readTarget]
  exact ((readWalletRules w).mp sat).descent_M (ν 0) (ν 1)

/-- Object-PRA derivation of the full two-index order embedding relative to the five local rules. -/
theorem order_derivation : Derives (walletRules w) [] orderEmbedMatrix := by
  apply complete
  intro M _ _ sat ν _
  simp only [orderEmbedMatrix, Fm.holds, readAccepted, readIff, readYes,
    Tm.valTwo, Tm.valSucc, Tm.valZero, Tm.val, markTm]
  have hsub : at2 (Aperture.Code.sub (.proj 0) (.proj 1)) (S (ν 2)) (ν 1) = S (ν 2) ⊖ₚ ν 1 := by
    unfold at2
    rw [subE, Equations.proj, Equations.proj]; rfl
  rw [hsub]
  exact ((readWalletRules w).mp sat).order_M (ν 0) (ν 2) (ν 1)

/-- Discharge the five local rules by pure plain-PRA proofs to obtain
    `Derives plain [] targetMatrix`. -/
theorem descent_byProofs
    (hInitOk : Derives plain [] (initOkRule w))
    (hInitPrice : Derives plain [] (initPriceRule w))
    (hStepOk : Derives plain [] (stepOkRule w))
    (hStepWithdraw : Derives plain [] (stepWithdrawRule w))
    (hQuietDebt : Derives plain [] (quietDebtRule w)) :
    Derives plain [] targetMatrix := by
  refine discharge ?_ (descent_derivation w)
  intro a ha
  simp only [walletRules, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact hInitOk
  · exact hInitPrice
  · exact hStepOk
  · exact hStepWithdraw
  · exact hQuietDebt

/-- Discharge the five local rules by universal arbitrary-PRA-model proofs
    to obtain `Derives plain [] targetMatrix`. -/
theorem descent_byModels
    (h : ∀ (M : Type) [Ops M] [Model M], w.Local M) :
    Derives plain [] targetMatrix :=
  target_of_all_live_models (fun M _ _ p n ok => (h M).no_exhaustion p n ok)

/-- Discharge the five local rules by universal arbitrary-PRA-model proofs
    to obtain `Derives plain [] orderEmbedMatrix`. -/
theorem order_byModels
    (h : ∀ (M : Type) [Ops M] [Model M], w.Local M) :
    Derives plain [] orderEmbedMatrix := by
  apply complete
  intro M _ _ _ ν _
  simp only [orderEmbedMatrix, Fm.holds, readAccepted, readIff, readYes,
    Tm.valTwo, Tm.valSucc, Tm.valZero, Tm.val, markTm]
  have hsub : at2 (Aperture.Code.sub (.proj 0) (.proj 1)) (S (ν 2)) (ν 1) = S (ν 2) ⊖ₚ ν 1 := by
    unfold at2
    rw [subE, Equations.proj, Equations.proj]; rfl
  rw [hsub]
  exact (h M).order_M (ν 0) (ν 2) (ν 1)

/-- Direct discharge from `StockWallet.StepLaw` plus initialization laws in every PRA model. -/
theorem descent_byStepLaw
    (initOk : ∀ (M : Type) [Ops M] [Model M] (p : M),
      at1 provesPR p = O → at1 w.ok (at1 w.init p) = O)
    (initPrice : ∀ (M : Type) [Ops M] [Model M] (p : M),
      at1 provesPR p = O → at1 w.price (at1 w.init p) = at1 closedPR p)
    (law : ∀ (M : Type) [Ops M] [Model M], StockWallet.StepLaw (M := M) w.abi) :
    Derives plain [] targetMatrix :=
  target_of_all_live_models (fun M _ _ p n ok =>
    no_exhaustion_of_stepLaw w (initOk M) (initPrice M) (law M) p n ok)

end Rules

#print axioms run_eq_iterM
#print axioms withdrawM_eq_strip
#print axioms nonExhaustion_derivation
#print axioms descent_derivation
#print axioms order_derivation
#print axioms descent_byProofs
#print axioms descent_byModels
#print axioms order_byModels
#print axioms descent_byStepLaw

end Object
end StockSponsor.PRA
