import NativeHRootStock
import NativeRawForwardBridge

/-! Actual PR order for *all* source steps, including private silent
ones. Use the numerical source receipt as both the selector and the
receipt itself, so the least-receipt convention retains every edge. -/
namespace NativeQuery.RawSourceOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Code Aperture.Formula Aperture.MarkerAddress
open Aperture.MarkerAddress.Model
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.PRA
open NativeLongAsk.FinitePlan.Numeric
noncomputable section
open scoped Classical

def rawMacro : PR 3 :=
  let z : PR 3 := .proj 2
  eqIf (.proj 1) z
    (eqIf (one (syntaxFlagPR .source) z) (numeralPR 1)
      (eqIf (one sourceRelPR z) (numeralPR 1)
        (eqIf (one leftPR z) (.proj 0) (inc (one leftPR (one rightPR z))) .zero) .zero) .zero) .zero

def sourceI : Interface := ⟨rawMacro,.proj 0⟩

theorem macroModel {X : Type} [Ops X] [Model X] (q i z : X) :
    at3 rawMacro q i z =
      if i = z ∧ at1 (syntaxFlagPR .source) z = O ∧ at1 sourceRelPR z = O ∧ l z = q
      then Aperture.PRA.S (l (r z)) else Z := by
  classical
  unfold rawMacro
  conv =>
    lhs
    unfold at3
    simp only [eqIfModel,oneE,numeralModel,Equations.proj,Aperture.PRA.push,Fin.cases_zero,
      incE,Equations.zero]
  change (if i = z then
    if at1 (syntaxFlagPR .source) z = O then
      if at1 sourceRelPR z = O then
        if l z = q then Aperture.PRA.S (l (r z)) else Z
      else Z
    else Z
  else Z) = _
  by_cases h1 : i = z <;> by_cases h2 : at1 (syntaxFlagPR .source) z = O <;>
    by_cases h3 : at1 sourceRelPR z = O <;> by_cases h4 : l z = q <;>
      simp [h1,h2,h3,h4]

variable {B : Base}

theorem sourceStatus (q i z : Q B) :
    Aperture.PRA.at3 (statusPR sourceI) q i z =
      if i = z ∧ Aperture.PRA.at1 (syntaxFlagPR .source) z = O ∧
          Aperture.PRA.at1 sourceRelPR z = O ∧ l z = q then Aperture.PRA.S (l (r z))
      else Z := by
  classical
  change Aperture.PRA.at3 (three rawMacro (.proj 0) (one (.proj 0) (.proj 1)) (.proj 2)) q i z = _
  unfold at3
  rw [threeModel,oneE,Equations.proj,Equations.proj,Equations.proj]
  change Aperture.PRA.at3 rawMacro q (at1 (.proj 0) i) z = _
  unfold at1
  rw [Equations.proj]
  exact macroModel q i z

theorem acceptedSuccessor (k rr : Q B)
    (h : receiptEval sourceI k rr ≠ Z) :
    CanonicalSourceEdge (P k) (P (receiptEval sourceI k rr)) := by
  have e := receiptEval_eq_status _ _ _ h
  rw [sourceStatus] at e
  split at e
  next hgood =>
    refine ⟨G rr,hgood.2.1,hgood.2.2.1,hgood.2.2.2,?_⟩
    rw [e,predS]
  next _ => exact False.elim (h e)

/-- A hypothetical pruning set of actual numerical source histories
projects directly to a pruning set of actual source terms. -/
theorem sourcePrune (q A : Nat) (hA : MarkerPrune (B:=B) sourceI q A) :
    ∃ T : Nat, CanonicalSourcePrune (B:=B) q T := by
  obtain ⟨T,hT⟩ := (quietBadWitness (B:=B) sourceI q A).comprehension B.enough
  have conv (t : Q B) : setMem B T t ↔ QuietBad sourceI q A t := by
    unfold setMem; simpa only [lit_raw] using hT (raw t)
  refine ⟨T,(conv _).mpr ⟨Z,hA.1,?_⟩,?_⟩
  · unfold quietAt
    rw [ckEmpty,predS]
  · rintro _ ht
    obtain ⟨p,hp,rfl⟩ := (conv _).mp ht
    obtain ⟨hv,rr,hr,hn⟩ := hA.2 p hp
    refine ⟨quietAt sourceI q (snoc p rr),?_,(conv _).mpr ⟨snoc p rr,hn,rfl⟩⟩
    unfold quietAt
    rw [ckAppend _ _ _ _ hv]
    exact acceptedSuccessor _ _ hr

theorem allSourceStock {k : Nat} (hk : 2 ≤ k) (t : NativeLongAsk.Term)
    (a : NativeLongAsk.Ty) (ht : RawTypedFwd k (fun _ => 0) [] t a)
    (hs : tmScoped 0 0 t) :
    ∃ p : Pf, infer (Ctx.empty k) p =
      some ⟨[],[WO (formula (beforeCodePR sourceI (HistoricalCodec.tCode t)))]⟩ := by
  apply (iffStock _ hk).mpr
  intro M
  let B : Base := ⟨k,hk,M⟩
  obtain ⟨A,_,hA⟩ := rawRootAt B t a ht
  obtain ⟨C,hC⟩ := hRootRelated B t A hA hs
  rw [HistoricalCodec.tmCodeExact] at hC
  apply internalKB (B:=B)
  rintro ⟨D,hD⟩
  exact ccompNoPrune _ _ hC (sourcePrune _ _ hD)

#print axioms macroModel
#print axioms sourcePrune
#print axioms allSourceStock
end
end NativeQuery.RawSourceOrder
