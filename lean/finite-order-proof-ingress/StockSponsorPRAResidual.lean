import StockSponsorPRAWithdraw
import PRALogic.Completeness

/-!
**Search terms** · object-PRA residual | seed-indexed comparator |
certifiedPR | lessPR | provesPR | non-exhaustion discharge | Zω

Exact arbitrary-PRA-model and object-PRA (`Aperture.PRA.Object.Derives plain []`)
reduction of the new seed-indexed descent inequality
`lessPR(certifiedPR(p, n+1), certifiedPR(p, n)) = 1`
(under `provesPR(p) = 1`) to non-exhaustion of the closed numerical wallet
`withdrawPR(n+1, closedPR(p)) ≠ 0`.

Variable convention follows the library (`PortStatements.lean`):
variable 0 is the raw proof code `p`, variable 1 is the stage index `n`
(and variable 2 is a second index `i` for the order-embedding equivalence).
The proof-first argument order of `certifiedPR` and `FomegaPR` is preserved.
No well-foundedness assumption is used.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA
open Aperture.Bridge (PR)
open Aperture.Code (one two inc chooseZero eqIf pair first second)
open Aperture.PRA
open Aperture.PRA.Object (Tm Fm Derives plain complete discharge sound)
open StockSponsorSourceWordCheck (parsePR)
open StockSponsorOriginalRawProof (admitPR goalPR provesPR)
open StockSponsor.Number (FomegaPR closedPR checkPR withdrawPR)
open StockSponsorSeedDomain (seedPR domainPR lessPR certifiedPR)

section ArbitraryModel
variable {M : Type} [Ops M] [Model M]

theorem goalPR_ne_zero (p : M) : at1 goalPR p ≠ Z := by
  unfold at1 goalPR
  rw [incE]
  exact Equations.nz _

theorem provesPR_iff (p : M) :
    at1 provesPR p = O ↔ at1 (parsePR .proof) p = O ∧ at1 admitPR p = at1 goalPR p := by
  unfold at1 provesPR
  constructor
  · intro h
    by_cases hp : at1 (parsePR .proof) p = O
    · rw [eqIfSame] at h
      · by_cases ha : at1 admitPR p = at1 goalPR p
        · exact ⟨hp, ha⟩
        · rw [eqIfDiff] at h
          · rw [Equations.zero] at h
            exact False.elim (zeroNeOne h)
          · exact ha
      · rw [constE]; exact hp
    · rw [eqIfDiff] at h
      · rw [Equations.zero] at h
        exact False.elim (zeroNeOne h)
      · rw [constE]; exact hp
  · rintro ⟨hp, ha⟩
    rw [eqIfSame, eqIfSame, constE]
    · rfl
    · exact ha
    · rw [constE]; exact hp

theorem provesPR_admit_ne_zero {p : M} (ok : at1 provesPR p = O) :
    at1 admitPR p ≠ Z := by
  rw [((provesPR_iff p).mp ok).2]
  exact goalPR_ne_zero p

theorem domainPR_iff (p w : M) :
    at2 domainPR p w = O ↔
      at1 (parsePR .proof) p = O ∧ at1 admitPR p ≠ Z ∧
        (w = at1 seedPR p ∨ at2 checkPR w (at1 seedPR p) = O) := by
  unfold at2 domainPR
  constructor
  · intro h
    by_cases hp : at1 (parsePR .proof) p = O
    · rw [eqIfSame] at h
      · rw [chooseE, oneE, Equations.proj] at h
        change Aperture.PRA.cond (at1 admitPR p) _ _ = O at h
        by_cases ha : at1 admitPR p = Z
        · rw [ha, condZ, Equations.zero] at h
          exact False.elim (zeroNeOne h)
        · rw [condNZ ha] at h
          by_cases hs : w = at1 seedPR p
          · exact ⟨hp, ha, .inl hs⟩
          · rw [eqIfDiff] at h
            · rw [twoE, Equations.proj, oneE, Equations.proj] at h
              exact ⟨hp, ha, .inr h⟩
            · rw [Equations.proj, oneE, Equations.proj]; exact hs
      · rw [oneE, Equations.proj, incE, Equations.zero]; exact hp
    · rw [eqIfDiff] at h
      · rw [Equations.zero] at h
        exact False.elim (zeroNeOne h)
      · rw [oneE, Equations.proj, incE, Equations.zero]; exact hp
  · rintro ⟨hp, ha, hw⟩
    rw [eqIfSame]
    · rw [chooseE, oneE, Equations.proj]
      change Aperture.PRA.cond (at1 admitPR p) _ _ = O
      rw [condNZ ha]
      by_cases hs : w = at1 seedPR p
      · rw [eqIfSame]
        · rw [incE, Equations.zero]; rfl
        · rw [Equations.proj, oneE, Equations.proj]; exact hs
      · rw [eqIfDiff]
        · rw [twoE, Equations.proj, oneE, Equations.proj]
          exact hw.resolve_left hs
        · rw [Equations.proj, oneE, Equations.proj]; exact hs
    · rw [oneE, Equations.proj, incE, Equations.zero]; exact hp

theorem certifiedPR_eval (p n : M) :
    at2 certifiedPR p n = pairN p (at2 FomegaPR p n) := by
  unfold at2 certifiedPR
  rw [pairE, Equations.proj]; rfl

theorem lessPR_iff (v w : M) :
    at2 lessPR v w = O ↔
      F v = F w ∧
        at2 domainPR (F v) (G v) = O ∧
        at2 domainPR (F w) (G w) = O ∧
        at2 checkPR (G v) (G w) = O := by
  unfold at2 lessPR
  constructor
  · intro h
    by_cases hpq : F v = F w
    · rw [eqIfSame] at h
      · by_cases hda : at2 domainPR (F v) (G v) = O
        · rw [eqIfSame] at h
          · by_cases hdb : at2 domainPR (F w) (G w) = O
            · rw [eqIfSame] at h
              · rw [twoE, oneE, oneE, Equations.proj, Equations.proj] at h
                exact ⟨hpq, hda, hdb, h⟩
              · rw [twoE, oneE, oneE, Equations.proj, incE, Equations.zero]
                exact hdb
            · rw [eqIfDiff, Equations.zero] at h
              · exact False.elim (zeroNeOne h)
              · rw [twoE, oneE, oneE, Equations.proj, incE, Equations.zero]
                exact hdb
          · rw [twoE, oneE, oneE, Equations.proj, incE, Equations.zero]
            exact hda
        · rw [eqIfDiff, Equations.zero] at h
          · exact False.elim (zeroNeOne h)
          · rw [twoE, oneE, oneE, Equations.proj, incE, Equations.zero]
            exact hda
      · rw [oneE, oneE, Equations.proj, Equations.proj]; exact hpq
    · rw [eqIfDiff, Equations.zero] at h
      · exact False.elim (zeroNeOne h)
      · rw [oneE, oneE, Equations.proj, Equations.proj]; exact hpq
  · rintro ⟨hpq, hda, hdb, hchk⟩
    rw [eqIfSame]
    · rw [eqIfSame]
      · rw [eqIfSame]
        · rw [twoE, oneE, oneE, Equations.proj, Equations.proj]
          exact hchk
        · rw [twoE, oneE, oneE, Equations.proj, incE, Equations.zero]
          exact hdb
      · rw [twoE, oneE, oneE, Equations.proj, incE, Equations.zero]
        exact hda
    · rw [oneE, oneE, Equations.proj, Equations.proj]; exact hpq

theorem domain_seed {p : M} (ok : at1 provesPR p = O) :
    at2 domainPR p (at1 seedPR p) = O :=
  (domainPR_iff p (at1 seedPR p)).mpr
    ⟨((provesPR_iff p).mp ok).1, provesPR_admit_ne_zero ok, .inl rfl⟩

theorem domain_live {p n : M} (ok : at1 provesPR p = O)
    (h : withdrawM n (at1 closedPR p) ≠ Z) :
    at2 domainPR p (at2 FomegaPR p n) = O := by
  refine (domainPR_iff p (at2 FomegaPR p n)).mpr
    ⟨((provesPR_iff p).mp ok).1, provesPR_admit_ne_zero ok, ?_⟩
  rcases casesZS n with rfl | ⟨m, rfl⟩
  · exact .inl (seedPR_eval p).symm
  · exact .inr ((checkPR_Fomega_seed p m).mpr h)

/-- Exact arbitrary-PRA-model order characterization on the certified sequence. -/
theorem exact_order_M (p i j : M) (ok : at1 provesPR p = O) :
    at2 lessPR (at2 certifiedPR p j) (at2 certifiedPR p i) = O ↔
      i <ₚ j ∧ withdrawM j (at1 closedPR p) ≠ Z := by
  rw [certifiedPR_eval, certifiedPR_eval, lessPR_iff, fstPair, fstPair, sndPair, sndPair,
    checkPR_Fomega_order]
  constructor
  · intro h
    exact h.2.2.2
  · rintro ⟨hlt, hlive⟩
    have hi : withdrawM i (at1 closedPR p) ≠ Z :=
      withdrawM_live_le (leTrans (leStep i) hlt) hlive
    exact ⟨rfl, domain_live ok hlive, domain_live ok hi, hlt, hlive⟩

/-- Exact arbitrary-PRA-model residual reduction of the certified descent step
    to non-exhaustion of the closed numerical wallet. -/
theorem exact_residual_M (p n : M) (ok : at1 provesPR p = O) :
    at2 lessPR (at2 certifiedPR p (S n)) (at2 certifiedPR p n) = O ↔
      withdrawM (S n) (at1 closedPR p) ≠ Z := by
  rw [exact_order_M p n (S n) ok]
  exact ⟨fun h => h.2, fun h => ⟨leR (S n), h⟩⟩

end ArbitraryModel

namespace Object

def yes (t : Tm) : Fm := Fm.eq t (.succ .zero)

def iffFm (a b : Fm) : Fm := Fm.conj (Fm.imp a b) (Fm.imp b a)

/-- `provesPR(p) = 1`, with variable 0 denoting the raw proof code `p`. -/
def acceptedFm : Fm := yes (.one provesPR (.var 0))

/-- `certifiedPR(p, t)`, with variable 0 denoting `p` (proof-first order). -/
def markTm (t : Tm) : Tm := .two certifiedPR (.var 0) t

/-- `lessPR(certifiedPR(p, n+1), certifiedPR(p, n)) = 1` with `p = var 0`, `n = var 1`. -/
def stepLessFm : Fm :=
  yes (.two lessPR (markTm (.succ (.var 1))) (markTm (.var 1)))

/-- `withdrawPR(n+1, closedPR(p)) ≠ 0` with `p = var 0`, `n = var 1`. -/
def liveNextFm : Fm :=
  Fm.neg (Fm.eq (.two withdrawPR (.succ (.var 1)) (.one closedPR (.var 0))) .zero)

/-- Literal target formula:
    `provesPR(p) = 1 → lessPR(certifiedPR(p, n+1), certifiedPR(p, n)) = 1`. -/
def targetMatrix : Fm := Fm.imp acceptedFm stepLessFm

/-- Non-exhaustion formula:
    `provesPR(p) = 1 → withdrawPR(n+1, closedPR(p)) ≠ 0`. -/
def nonExhaustionMatrix : Fm := Fm.imp acceptedFm liveNextFm

/-- Exact residual equivalence formula:
    `provesPR(p) = 1 → (lessPR(certifiedPR(p, n+1), certifiedPR(p, n)) = 1 ↔ withdrawPR(n+1, closedPR(p)) ≠ 0)`. -/
def residualMatrix : Fm := Fm.imp acceptedFm (iffFm stepLessFm liveNextFm)

/-- Seed domain membership formula:
    `provesPR(p) = 1 → domainPR(p, seedPR(p)) = 1`. -/
def seedDomainMatrix : Fm :=
  Fm.imp acceptedFm (yes (.two domainPR (.var 0) (.one seedPR (.var 0))))

/-- Order-embedding residual formula with `p = var 0`, `j = var 1`, `i = var 2`:
    `provesPR(p) = 1 → (lessPR(certifiedPR(p, j), certifiedPR(p, i)) = 1 ↔ (i < j ∧ withdrawPR(j, closedPR(p)) ≠ 0))`. -/
def orderResidualMatrix : Fm :=
  let j := Tm.var 1
  let i := Tm.var 2
  let ltIJ := Fm.eq (.two (Aperture.Code.sub (.proj 0) (.proj 1)) i.succ j) .zero
  let lessJI := yes (.two lessPR (markTm j) (markTm i))
  let liveJ := Fm.neg (Fm.eq (.two withdrawPR j (.one closedPR (.var 0))) .zero)
  Fm.imp acceptedFm (iffFm lessJI (Fm.conj ltIJ liveJ))

section Semantics
variable {M : Type} [Ops M]

theorem readYes (ν : Nat → M) (t : Tm) : (yes t).holds ν ↔ t.val ν = O := by
  rw [yes, Fm.holds, Tm.valSucc, Tm.valZero]; rfl

theorem readIff (ν : Nat → M) (a b : Fm) :
    (iffFm a b).holds ν ↔ (a.holds ν ↔ b.holds ν) := by
  rw [iffFm, Fm.holdsConj, Fm.holds, Fm.holds]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

theorem readAccepted (ν : Nat → M) : acceptedFm.holds ν ↔ at1 provesPR (ν 0) = O := by
  rw [acceptedFm, readYes, Tm.valOne, Tm.val]

theorem readStepLess (ν : Nat → M) :
    stepLessFm.holds ν ↔
      at2 lessPR (at2 certifiedPR (ν 0) (S (ν 1))) (at2 certifiedPR (ν 0) (ν 1)) = O := by
  rw [stepLessFm, readYes, Tm.valTwo, markTm, markTm, Tm.valTwo, Tm.valTwo, Tm.valSucc, Tm.val, Tm.val]

theorem readLiveNext (ν : Nat → M) :
    liveNextFm.holds ν ↔ withdrawM (S (ν 1)) (at1 closedPR (ν 0)) ≠ Z := by
  rw [liveNextFm, Fm.holdsNeg, Fm.holds, Tm.valTwo, Tm.valSucc, Tm.valOne, Tm.valZero, Tm.val, Tm.val]
  rfl

theorem readTarget (ν : Nat → M) :
    targetMatrix.holds ν ↔
      (at1 provesPR (ν 0) = O →
        at2 lessPR (at2 certifiedPR (ν 0) (S (ν 1))) (at2 certifiedPR (ν 0) (ν 1)) = O) := by
  rw [targetMatrix, Fm.holds, readAccepted, readStepLess]

theorem readNonExhaustion (ν : Nat → M) :
    nonExhaustionMatrix.holds ν ↔
      (at1 provesPR (ν 0) = O → withdrawM (S (ν 1)) (at1 closedPR (ν 0)) ≠ Z) := by
  rw [nonExhaustionMatrix, Fm.holds, readAccepted, readLiveNext]

theorem readResidual (ν : Nat → M) :
    residualMatrix.holds ν ↔
      (at1 provesPR (ν 0) = O →
        (at2 lessPR (at2 certifiedPR (ν 0) (S (ν 1))) (at2 certifiedPR (ν 0) (ν 1)) = O ↔
          withdrawM (S (ν 1)) (at1 closedPR (ν 0)) ≠ Z)) := by
  rw [residualMatrix, Fm.holds, readAccepted, readIff, readStepLess, readLiveNext]

end Semantics

/-- Unconditional object-PRA derivation of the exact residual equivalence. -/
theorem residual_derives : Derives plain [] residualMatrix := by
  apply complete
  intro M _ _ _ ν _
  rw [readResidual]
  exact exact_residual_M (ν 0) (ν 1)

/-- Unconditional object-PRA derivation of seed domain membership. -/
theorem seedDomain_derives : Derives plain [] seedDomainMatrix := by
  apply complete
  intro M _ _ _ ν _
  rw [seedDomainMatrix, Fm.holds, readAccepted, readYes, Tm.valTwo, Tm.valOne, Tm.val]
  exact domain_seed

/-- Unconditional object-PRA derivation of the full two-index order residual. -/
theorem orderResidual_derives : Derives plain [] orderResidualMatrix := by
  apply complete
  intro M _ _ _ ν _
  simp only [orderResidualMatrix, Fm.holds, readAccepted, readIff, readYes, Fm.holdsConj,
    Fm.holdsNeg, Tm.valTwo, Tm.valOne, Tm.valSucc, Tm.valZero, Tm.val, markTm]
  have hsub : at2 (Aperture.Code.sub (.proj 0) (.proj 1)) (S (ν 2)) (ν 1) = S (ν 2) ⊖ₚ ν 1 := by
    unfold at2
    rw [subE, Equations.proj, Equations.proj]; rfl
  rw [hsub]
  exact exact_order_M (ν 0) (ν 2) (ν 1)

/-- Relative object-PRA derivation of the literal target descent formula
    from the single non-exhaustion axiom schema. -/
theorem target_from_nonExhaustion_theory :
    Derives (fun a => a = nonExhaustionMatrix) [] targetMatrix := by
  apply complete
  intro M _ _ sat ν _
  rw [readTarget]
  intro ok
  have live : withdrawM (S (ν 1)) (at1 closedPR (ν 0)) ≠ Z :=
    (readNonExhaustion ν).mp (sat nonExhaustionMatrix rfl ν) ok
  exact (exact_residual_M (ν 0) (ν 1) ok).mpr live

/-- Discharge the non-exhaustion axiom with an actual plain object-PRA derivation. -/
theorem target_of_nonExhaustion_derives (h : Derives plain [] nonExhaustionMatrix) :
    Derives plain [] targetMatrix := by
  refine discharge ?_ target_from_nonExhaustion_theory
  intro a ha
  subst a
  exact h

/-- Discharge via arbitrary-PRA-model non-exhaustion (at successor index `S n`). -/
theorem target_of_models
    (h : ∀ (M : Type) [Ops M] [Model M] (p n : M),
      at1 provesPR p = O → withdrawM (S n) (at1 closedPR p) ≠ Z) :
    Derives plain [] targetMatrix := by
  apply complete
  intro M _ _ _ ν _
  rw [readTarget]
  intro ok
  exact (exact_residual_M (ν 0) (ν 1) ok).mpr (h M (ν 0) (ν 1) ok)

/-- Convenience discharge via arbitrary-PRA-model non-exhaustion at every index `n`. -/
theorem target_of_all_live_models
    (h : ∀ (M : Type) [Ops M] [Model M] (p n : M),
      at1 provesPR p = O → withdrawM n (at1 closedPR p) ≠ Z) :
    Derives plain [] targetMatrix :=
  target_of_models (fun M _ _ p n ok => h M p (S n) ok)

#print axioms residual_derives
#print axioms seedDomain_derives
#print axioms orderResidual_derives
#print axioms target_from_nonExhaustion_theory
#print axioms target_of_nonExhaustion_derives
#print axioms target_of_models
#print axioms target_of_all_live_models

end Object
end StockSponsor.PRA
