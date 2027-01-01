import OrdinalAnalysisAdaptersTransfer436.PositionTransport
import FiniteOrderCollapsing.ClockNativeCuts

/-!
# Finite grade blocks in the physical history order
Search terms · leading selector | grade cutoff | diagonal marker | ordinal positions

The cut through grade n contains exactly the legal nonempty histories
whose first digit is at most n. The singleton [n] is its greatest history.
Use the successor of that history's ordinal position as the cut norm.
The marker result concerns only the diagonal image, excluding the root.
-/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysis.HistoryStages
open OrdinalAnalysisAdapters436.ClockTransfer
open OrdinalAnalysisAdapters436.VerifiedClocks
open Positions

def lastWord (n : Nat) : words.Carrier := ⟨[n],by exact ⟨by simp, rfl⟩⟩

variable {N : OrdinalNotation.{0}} [w : WellOrderedNotation N]
  (e : RelIso words.lt N.order.lt)

local instance : IsWellOrder N.order.Carrier N.order.lt := Positions.wo w

def through (n : Nat) (a : N.Code) : Prop :=
  ∃ h : N.order.legal a, (e.symm ⟨a,h⟩).val.headD 0 ≤ n

def norm (n : Nat) : Ordinal := Order.succ (position N (e (lastWord n)))

theorem exact (n : Nat) (a : N.order.Carrier) :
    through e n a.val ↔ position N a < norm e n := by
  have first : through e n a.val ↔ (e.symm a).val.headD 0 ≤ n :=
    ⟨fun ⟨_,h⟩ => h, fun h => ⟨a.property,h⟩⟩
  rw [first,norm,Order.lt_succ_iff]
  change _ ↔ Ordinal.typein N.order.lt a ≤ Ordinal.typein N.order.lt _
  rw [Ordinal.typein_le_typein, ← e.apply_symm_apply a, e.map_rel_iff, e.symm_apply_apply]
  generalize e.symm a = b
  obtain ⟨_ | ⟨i,t⟩,h⟩ := b
  · exact False.elim (h.1 rfl)
  change i ≤ n ↔ ¬ Aperture.KB.before [n] (i::t) = true
  simp [Aperture.KB.before]

theorem growth : Capability.Calibration.StrictNormGrowth Nat.lt (· < ·) (norm e) := by
  constructor
  intro i j h
  apply Order.succ_lt_succ
  apply (Ordinal.typein_lt_typein N.order.lt).mpr
  apply e.map_rel_iff.mpr
  change Aperture.KB.before [i] [j] = true
  simpa [Aperture.KB.before] using (show i < j from h)

theorem exhaustion : Capability.Notation.InitialSegmentExhaustion N.order (through e) where
  subset _ _ h := h.choose
  nested _ _ h _ hx := ⟨hx.choose,Nat.le_trans hx.choose_spec h⟩
  initial n a b ha hb h := by
    apply (exact e n ⟨a,ha⟩).mpr
    exact lt_trans ((Ordinal.typein_lt_typein N.order.lt (a := ⟨a,ha⟩) (b := ⟨b,hb.choose⟩)).mpr h)
      ((exact e n ⟨b,hb.choose⟩).mp hb)
  exhaustive a ha := ⟨_,ha,le_rfl⟩

omit w in
theorem proper (n : Nat) :
    through e (n+1) (e (lastWord (n+1))).val ∧ ¬ through e n (e (lastWord (n+1))).val := by
  have first : (e.symm (e (lastWord (n+1)))).val.headD 0 = n+1 := by
    rw [e.symm_apply_apply]; rfl
  refine ⟨⟨(e _).property,first.le⟩,?_⟩
  rintro ⟨_,h⟩
  exact Nat.not_succ_le_self n (first.ge.trans h)

def history : RelIso words.lt historyNotation.order.lt := toRel iso
def marker : RelIso words.lt diagonal.order.lt := history.trans (toRel diagonalIso)

theorem historyCuts :
    Capability.Notation.InitialSegmentExhaustion historyNotation.order (through history) :=
  exhaustion history

theorem markerCuts :
    Capability.Notation.InitialSegmentExhaustion diagonal.order (through marker) :=
  exhaustion marker

theorem historyGrowth : Capability.Calibration.StrictNormGrowth Nat.lt (· < ·) (norm history) :=
  growth history

theorem markerGrowth : Capability.Calibration.StrictNormGrowth Nat.lt (· < ·) (norm marker) :=
  growth marker

theorem sameNorm (n : Nat) : norm history n = norm marker n := by
  exact congrArg Order.succ (le_antisymm (equivalence .marker (history (lastWord n))).1
    (equivalence .marker (history (lastWord n))).2)

end OrdinalAnalysis.HistoryStages
end

/-!
## Width cutoffs in the collapse operator
Search terms · decorated-history sum | fixed grade | final separator | proper initial segment

Here the grade and input order stay fixed. The comparison is between
different sums of width blocks. A greatest element of a single fixed
history order gives no obstruction to adding the next block.
-/
namespace OrdinalAnalysis.HistoryStages.Width
open FiniteTrace.ClockNative

variable (g : Nat) (A : RelationalOrder.{0})

abbrev blocks (n : Nat) := (fixedCutoff g n).obj A

/-- The independent singleton at the end of the width-n block. -/
def separator (n : Nat) : (blocks g A n).Carrier :=
  ⟨⟨true⟩, ⟨⟨⟨n,Nat.lt_succ_self n⟩⟩, ⟨⟨true⟩,⟨()⟩⟩⟩⟩

def inclusion {n m : Nat} (h : n ≤ m) :
    InitialSeg (blocks g A n).lt (blocks g A m).lt :=
  let e := (fixedToFixed g n m h).component A
  ⟨⟨⟨e.embed,fun {_ _} => e.injective _ _⟩,e.exact _ _⟩,fixedToFixedInitial g n m h A⟩

theorem earlier {n m : Nat} (h : n < m) (x : (blocks g A n).Carrier) :
    (blocks g A m).lt (inclusion g A h.le x) (separator g A m) := by
  rcases x with ⟨⟨b⟩,x⟩
  cases b with
  | false => exact .left _ _ ⟨rfl,rfl⟩
  | true =>
    rcases x with ⟨i,x⟩
    exact .right _ (.left _ _ (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.down.isLt) h))

theorem proper {n m : Nat} (h : n < m) :
    ¬ Function.Surjective (inclusion g A h.le) := by
  intro surj
  obtain ⟨x,hx⟩ := surj (separator g A m)
  have step := earlier g A h x
  rw [hx] at step
  exact (blocks g A m).irrefl _ step

variable (hA : WellFounded A.lt)

include hA in
theorem ordered (n : Nat) :
    IsWellOrder (blocks g A n).Carrier (blocks g A n).lt where
  wf := (fixedCutoffDilator g n).preserves.wf A hA
  trichotomous a b l r := by
    rcases (blocks g A n).total a b with e|h|h
    · exact e
    · exact (l h).elim
    · exact (r h).elim

noncomputable def norm (h : WellFounded A.lt) (n : Nat) : Ordinal :=
  @Ordinal.type _ (blocks g A n).lt (ordered g A h n)

theorem growth : Capability.Calibration.StrictNormGrowth Nat.lt (· < ·) (norm g A hA) := by
  constructor
  intro n m h
  let := ordered g A hA n
  let := ordered g A hA m
  exact ((inclusion g A (Nat.le_of_lt h)).toPrincipalSeg (proper g A h)).ordinal_type_lt

theorem emptyGrowth : Capability.Calibration.StrictNormGrowth Nat.lt (· < ·)
    (norm g (RelationalOrder.finite 0) (finite_wf 0)) :=
  growth g _ _

end OrdinalAnalysis.HistoryStages.Width
