import RawSourceOrder
import GradedClocks.Internal.ApertureTierProofBudget

/-! The direct all-source-step order gives genuine host accessibility
once the historical numerical receipt checker is complete for Selected.
The hypothesis is exactly that remaining compiler theorem; it is not
an assumption of accessibility or a rank. -/
namespace NativeQuery.RawSourceAccessibility
open NativeLongAsk.FinitePlan.Numeric
open Z3Source Aperture.Bridge Aperture.Code Aperture.Formula
open Aperture.MarkerAddress Aperture.Tier.Source
open NativeQuery.RawSourceOrder
open NativeLongAsk (Selected)
noncomputable section

def StepRel (u t : NativeLongAsk.Term) := ∃ o, Selected t o u

def ReceiptComplete : Prop :=
  ∀ {t o u}, Selected t o u → ∃ c : Nat,
    unary (syntaxFlagPR .source) c = 1 ∧ unary sourceRelPR c = 1 ∧
    unary leftPR c = HistoricalCodec.tCode t ∧
    unary leftPR (unary rightPR c) = HistoricalCodec.tCode u

theorem rawStatusNat (q i c : Nat) :
    status sourceI q i c =
      if i = c ∧ unary (syntaxFlagPR .source) c = 1 ∧
        unary sourceRelPR c = 1 ∧ unary leftPR c = q then
        unary leftPR (unary rightPR c) + 1 else 0 := by
  unfold status sourceI
  change Aperture.PRA.at3 rawMacro q i c = _
  have e := macroModel q i c
  change Aperture.PRA.at3 rawMacro q i c = _ at e
  rw [e]
  by_cases h : i = c ∧ unary (syntaxFlagPR .source) c = 1 ∧
      unary sourceRelPR c = 1 ∧ unary leftPR c = q
  · exact (ite_eq_left (show i = c ∧ Aperture.PRA.at1 (syntaxFlagPR .source) c = Aperture.PRA.O ∧
       Aperture.PRA.at1 sourceRelPR c = Aperture.PRA.O ∧ l c = q from h)).trans (ite_eq_left h).symm
  · exact (ite_eq_right (show ¬(i = c ∧ Aperture.PRA.at1 (syntaxFlagPR .source) c = Aperture.PRA.O ∧
       Aperture.PRA.at1 sourceRelPR c = Aperture.PRA.O ∧ l c = q) from h)).trans (ite_eq_right h).symm

theorem rawReceipt (complete : ReceiptComplete) {t o u}
    (h : Selected t o u) :
    ∃ c, accepts sourceI (HistoricalCodec.tCode t) (c,c) = true ∧
      status sourceI (HistoricalCodec.tCode t) c c - 1 = HistoricalCodec.tCode u := by
  obtain ⟨c,hcanon,hcheck,hbefore,hafter⟩ := complete h
  have e : status sourceI (HistoricalCodec.tCode t) c c = HistoricalCodec.tCode u + 1 := by
    rw [rawStatusNat]
    simp [hcanon,hcheck,hbefore,hafter]
  refine ⟨c,?_,by rw [e]; omega⟩
  unfold accepts
  rw [e]
  apply List.all_eq_true.mpr
  intro j hj
  have hj' : j < c := List.mem_range.mp hj
  rw [rawStatusNat]
  simp [show c ≠ j by omega]

theorem accFromOrder (root : NativeLongAsk.Term)
    (W : WellFounded (fun y x => test (beforeCodePR sourceI (HistoricalCodec.tCode root)) y x = 1))
    (complete : ReceiptComplete) :
    ∀ (p : Path) (t : NativeLongAsk.Term),
      check sourceI (HistoricalCodec.tCode root) p = some (HistoricalCodec.tCode t) → Acc StepRel t := by
  have hW := InvImage.wf encodePath W
  intro p
  induction p using hW.induction with
  | h p ih =>
    intro t ht
    constructor
    rintro u ⟨o,hu⟩
    obtain ⟨c,hc,he⟩ := rawReceipt complete hu
    have down := literalNumericStep sourceI _ _ p (c,c) ht hc
    apply ih (p ++ [(c,c)]) down u
    rw [check_append,ht]
    simp [check,hc,he]

theorem typedRootAcc (complete : ReceiptComplete) {k : Nat} (hk : 2 ≤ k)
    (t : NativeLongAsk.Term) (a : NativeLongAsk.Ty)
    (ht : RawTypedFwd k (fun _ => 0) [] t a) (hs : tmScoped 0 0 t) :
    Acc StepRel t := by
  obtain ⟨p,hp⟩ := allSourceStock hk t a ht hs
  let i : Target.Input k := ⟨_,p,hp⟩
  exact accFromOrder t (Target.wellFounded i) complete [] t rfl

#print axioms rawReceipt
#print axioms accFromOrder
#print axioms typedRootAcc
end
end NativeQuery.RawSourceAccessibility
