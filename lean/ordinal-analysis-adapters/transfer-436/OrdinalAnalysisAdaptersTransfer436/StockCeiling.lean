import OrdinalAnalysisAdaptersTransfer436.ReaderFragment
import StockCeilingObstruction

/-!
# Stock order types at a fixed sort ceiling

Search terms · Stock WO | cofinal attainment | strict nonattainment |
certified numerical orders | finite grades

The measured value is the order type of the certified numerical relation.
Only fixed-sort source triples with the additional conditions in
`Aperture.Levels.Present` receive a value. In particular, the Stock checker
alone does not guarantee that its comparison is a strict linear order.
The ambient order includes the ceiling. Strictness uses successor closure,
independently of any machine rank or physical placement.
-/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysisAdapters.StockCeiling
open Aperture.Levels NativeLongAsk.HistoricalQuietGraph
open OrdinalAnalysis OrdinalAnalysis.Operational StockReader

variable {k : Nat}

abbrev Value (k : Nat) := (Order.succ (gradeNorm k)).ToType

def top (k : Nat) : Value k :=
  Ordinal.ToType.mk ⟨gradeNorm k, Order.lt_succ (gradeNorm k)⟩

def input (i : Present k) : Source := (k, i.code, i.proof)

theorem accepted (i : Present k) : goal.source (input i) := i.checked

open FiniteOrderAnalysis.HenkinOrderClosure in
/-- A checked comparison exists at every allowed ceiling. Padding the empty
cut in the accepted zero-comparison example gives the natural order. -/
theorem inhabited (hk : 2 ≤ k) : ∃ i : Present k, ∀ x y, presentRelation i x y ↔ x < y := by
  obtain ⟨p, hp⟩ := cutStock hk Example.code .zero
    ⟨Example.proof, Z3Source.Support.liftCheck Example.checked hk⟩
  let E : Aperture.Descent.Order :=
    ⟨(· < ·), inferInstance, Nat.lt_irrefl, Nat.lt_trans, fun x y => by
      rcases Nat.lt_trichotomy x y with h|h|h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
    , Nat.lt_wfRel.wf⟩
  let i : Aperture.Tier.Source.Target.Input k := ⟨paddedCut Example.code .zero, p, hp⟩
  have h : Represents i.code E := by
    intro x y
    dsimp only [i]
    rw [paddedCutExact]
    rfl
  exact ⟨present i E h, character h⟩

theorem input_injective : Function.Injective (input (k := k)) := by
  rintro ⟨⟨c,p,_⟩,_,_,_,_⟩ ⟨⟨c',p',_⟩,_,_,_,_⟩ e
  simp only [input, Prod.mk.injEq] at e
  obtain ⟨_,rfl,rfl⟩ := e
  rfl

/-- The source proof and the PR comparison belong to a single triple.
`Present` supplies the checked Stock WO judgment, binary test and full
strict linear order laws on all naturals. -/
def target (k : Nat) : CalibrationTarget (S := sig) (Value k) where
  lt := (· < ·)
  ceiling := top k
  attainedBy a s := ∃ i : Present k, input i = s ∧
    (Ordinal.ToType.mk.symm a).val = Ordinal.type (presentRelation i)

/-- The checker really accepts some triples that cannot receive a value.
The relation constantly returning zero is well founded but not linear. -/
theorem unranked (hk : 2 ≤ k) :
    goal.source (k, Example.code, Example.proof) ∧
    ¬ ∃ a, (target k).attainedBy a (k, Example.code, Example.proof) := by
  refine ⟨Z3Source.Support.liftCheck Example.checked hk, ?_⟩
  rintro ⟨a, i, e, _⟩
  have code : i.code = Example.code := congrArg (fun s : Source => s.2.1) e
  have h := i.linear 0 1
  rw [code] at h
  exact (by decide : ¬ (0 = (1 : Nat) ∨ Aperture.Bridge.test Example.code 0 1 = 1 ∨
    Aperture.Bridge.test Example.code 1 0 = 1)) h

theorem exactValue (i : Present k) (a : Value k) :
    (target k).attainedBy a (input i) ↔
      (Ordinal.ToType.mk.symm a).val = Ordinal.type (presentRelation i) := by
  constructor
  · rintro ⟨j, h, e⟩
    exact input_injective h ▸ e
  · exact fun h => ⟨i, rfl, h⟩

theorem functional {a b : Value k} {s : Source}
    (ha : (target k).attainedBy a s) (hb : (target k).attainedBy b s) : a = b := by
  obtain ⟨i, rfl, hi⟩ := ha
  exact Ordinal.ToType.mk.symm.injective (Subtype.ext (hi.trans ((exactValue i b).mp hb).symm))

theorem total (i : Present k) : ∃! a, (target k).attainedBy a (input i) := by
  have h : Ordinal.type (presentRelation i) ≤ gradeNorm k :=
    Ordinal.le_iSup (fun j : Present k => Ordinal.type (presentRelation j)) i
  let a : Value k := Ordinal.ToType.mk ⟨Ordinal.type (presentRelation i), Order.lt_succ_iff.mpr h⟩
  have ha : (target k).attainedBy a (input i) :=
    ⟨i, rfl, by simp [a]⟩
  exact ⟨a, ha, fun _ hb => functional hb ha⟩

/-- Every attained order type is infinite, even though the comparison
interval contains all finite ordinals when k ≥ 2. -/
theorem infinite {a : Value k} {s : Source} (ha : (target k).attainedBy a s) :
    Ordinal.omega0 ≤ (Ordinal.ToType.mk.symm a).val := by
  obtain ⟨i, rfl, hi⟩ := ha
  rw [hi]
  apply le_trans _ (Cardinal.ord_card_le (Ordinal.type (presentRelation i)))
  apply Cardinal.omega0_le_ord.mpr
  rw [Ordinal.card_type, Cardinal.mk_nat]

theorem below_iff (a : Value k) :
    (target k).lt a (target k).ceiling ↔ (Ordinal.ToType.mk.symm a).val < gradeNorm k := by
  change a < top k ↔ _
  rw [← Ordinal.ToType.mk.symm.lt_iff_lt]
  change (Ordinal.ToType.mk.symm a).val < (Ordinal.ToType.mk.symm (top k)).val ↔ _
  simp [top]

theorem strict (hk : 2 ≤ k) : Capability.Calibration.NoLargerAttainment goal (target k) := by
  intro a s _
  rintro ⟨i, rfl, he⟩
  exact (below_iff a).mpr (he.trans_lt (stockCeilingStrict hk i))

theorem cofinal : Capability.Calibration.CofinalAttainment goal (target k) := by
  intro a ha
  have h := (below_iff a).mp ha
  obtain ⟨i, hi⟩ : ∃ i : Present k, (Ordinal.ToType.mk.symm a).val <
      Ordinal.type (presentRelation i) := by
    by_contra! bad
    exact h.not_ge (Ordinal.iSup_le bad)
  obtain ⟨b,hb,_⟩ := total i
  refine ⟨b, input i, accepted i, hb, Or.inr ?_⟩
  apply Ordinal.ToType.mk.symm.lt_iff_lt.mp
  change (Ordinal.ToType.mk.symm a).val < (Ordinal.ToType.mk.symm b).val
  exact hi.trans_eq ((exactValue i b).mp hb).symm

/-- Cofinality here provably misses a point below the ceiling. The carrier
of every certified relation is all of Nat, so zero cannot occur. -/
theorem missesZero (hk : 2 ≤ k) :
    ∃ a, (Ordinal.ToType.mk.symm a).val = 0 ∧
      (target k).lt a (target k).ceiling ∧ ∀ s, ¬ (target k).attainedBy a s := by
  obtain ⟨i, _⟩ := inhabited hk
  obtain ⟨b, hb, _⟩ := total i
  have pos : 0 < gradeNorm k := (Ordinal.omega0_pos.trans_le (infinite hb)).trans
    ((below_iff b).mp (strict hk b _ (accepted i) hb))
  let a : Value k := Ordinal.ToType.mk ⟨0, Order.lt_succ_iff.mpr pos.le⟩
  have hz : (Ordinal.ToType.mk.symm a).val = 0 := by simp [a]
  refine ⟨a, hz, (below_iff a).mpr (hz.trans_lt pos), ?_⟩
  exact fun _ h => Ordinal.omega0_pos.not_ge ((infinite h).trans_eq hz)

end OrdinalAnalysisAdapters.StockCeiling
end
