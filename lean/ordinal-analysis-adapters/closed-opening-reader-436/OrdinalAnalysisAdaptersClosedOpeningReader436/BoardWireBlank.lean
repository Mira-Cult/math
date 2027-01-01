import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardWirePair
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

theorem fitsMono (A : Form) {a b : Nat} (h : A.fits a) (le : a≤b) : A.fits b := by
  induction A with
  | out | closed | fold => exact h
  | slot i => exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h : i<a) le)
  | arr a b ia ib =>
    obtain ⟨ha,hb⟩:=(Bool.and_eq_true _ _).mp h
    exact (Bool.and_eq_true _ _).mpr ⟨ia ha,ib hb⟩

theorem gapAgeMap (z i : Nat) :
    (gap z).get false 0 i=some (if i<z then i else i+1) := by
  induction z generalizing i with
  | zero => simp [gap,Link.get]
  | succ z ih =>
    cases i with
    | zero => simp [gap,Link.get]
    | succ i =>
      simp [gap,Link.get,ih,Nat.succ_lt_succ_iff]
      split <;> rfl

theorem ageMatchOfMap {l : Link} {i j : Nat}
    (h : l.get false 0 i=some j) : AgeMatch l false i j := by
  constructor
  · intro k hk
    have h' := (linkInverse l false 0 i j).mp h
    have hk' := (linkInverse l false 0 k j).mp hk
    rw [h'] at hk'
    exact (Option.some.inj hk').symm
  · intro k hk
    have h' := (linkInverse l true 0 k i).mp hk
    change l.get false 0 i=some k at h'
    rw [h] at h'
    exact (Option.some.inj h').symm

theorem gapGround (z r : Nat) (h : z≤r) : AgeMatch (gap z) false r (r+1) :=
  ageMatchOfMap (by simpa [Nat.not_lt.mpr h] using gapAgeMap z r)

theorem gapSlot (z i : Nat) (h : i<z) : AgeMatch (gap z) false i i :=
  ageMatchOfMap (by simpa [h] using gapAgeMap z i)

theorem extendBankEq {z : Nat} {Q R : SlotBank} (h : ∀ i,i<z → Q i=R i) (T : Cell→Value→Prop) :
    ∀ i,i<z+1→extendSlots T Q i=extendSlots T R i := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact h i (by omega)

theorem blankPadInput (A : Form) (dir : Bool) :
    inputPadRaw (blankShape A) dir=padRaw A := by cases dir <;> simp [inputPadRaw,oldPadBlank]
theorem blankPadOutput (A : Form) (dir : Bool) :
    outputPadRaw (blankShape A) dir=padRaw A := by cases dir <;> simp [outputPadRaw,oldPadBlank]

/-- Actual blank stencil, forward (deleting the gap) and reverse
(inserting the gap). Under every binder, the gap increases and the
new age-zero payload relation is shared. -/
theorem blankWireBoth (m d : Nat) (op : ParameterFreeReaders.Op) (A : Form)
    (z r : Nat) (Q R : SlotBank) (hz : z≤r) (ha : A.fits z)
    (eq : ∀ i,i<z→Q i=R i) (hq : ∀ i,Stable (Q i)) (hr : ∀ i,Stable (R i))
    (h : Nat) (hw : A.blankTree.height≤h) :
    (∀ x v e,Related m d op A (r+1) Q x v →
      LocalSim m d op (Related m d op A r R) (.run x [.wire ⟨h,A.blankTree,hw⟩ z false])
        (wireConfigDir (blankShape A) false v e)) ∧
    (∀ x v e,Related m d op A r R x v →
      LocalSim m d op (Related m d op A (r+1) Q) (.run x [.wire ⟨h,A.blankTree,hw⟩ z true])
        (wireConfigDir (blankShape A) true v e)) := by
  induction A generalizing z r Q R h with
  | out =>
    refine ⟨fun x v e hv=>?_,fun x v e hv=>?_⟩
    · exact wireBlankCore (m:=m) (d:=d) (op:=op) (relatedStable m d op .out r R hr) .out x v e h z false
        (relatedGroundGuard (gapGround z r hz).flip hv)
    · exact wireBlankCore (m:=m) (d:=d) (op:=op) (relatedStable m d op .out (r+1) Q hq) .out x v e h z true
        (relatedGroundGuard (gapGround z r hz) hv)
  | slot i =>
    have hi : i<z := of_decide_eq_true ha
    refine ⟨fun x v e hv=>?_,fun x v e hv=>?_⟩
    · exact wireBlankCore (m:=m) (d:=d) (op:=op) (relatedStable m d op (.slot i) r R hr) (.slot i) x v e h z false
        (relatedSlotGuard (gapSlot z i hi).flip (eq i hi) hv)
    · exact wireBlankCore (m:=m) (d:=d) (op:=op) (relatedStable m d op (.slot i) (r+1) Q hq) (.slot i) x v e h z true
        (relatedSlotGuard (gapSlot z i hi) (eq i hi).symm hv)
  | arr a b ia ib =>
    obtain ⟨h₁,h₂⟩:=(Bool.and_eq_true _ _).mp ha
    have hu : a.blankTree.height≤h-1 := by
      simp [Form.blankTree,Raw.Wire.height] at hw
      omega
    have hv : b.blankTree.height≤h-1 := by
      simp [Form.blankTree,Raw.Wire.height] at hw
      omega
    let u : Raw.Stencil 0 := ⟨h-1,a.blankTree,hu⟩
    let t : Raw.Stencil 0 := ⟨h-1,b.blankTree,hv⟩
    have hu' := ia z r Q R hz h₁ eq hq hr (h-1) hu
    have hv' := ib z r Q R hz h₂ eq hq hr (h-1) hv
    refine ⟨fun x v e rel=>?_,fun x v e rel=>?_⟩
    · exact wireArrowCore (blankShape a) (blankShape b) false z (r+1) r z z Q R hq hr ha ha
        (blankPadInput (.arr a b) false) (blankPadOutput (.arr a b) false) _ u t rfl hu'.2 hv'.1 x v e rel
    · exact wireArrowCore (blankShape a) (blankShape b) true z r (r+1) z z R Q hr hq ha ha
        (blankPadInput (.arr a b) true) (blankPadOutput (.arr a b) true) _ u t rfl hu'.1 hv'.2 x v e rel
  | closed b ih =>
    have hu : b.blankTree.height≤h-1 := by simp [Form.blankTree,Raw.Wire.height] at hw; omega
    let u : Raw.Stencil 0 := ⟨h-1,b.blankTree,hu⟩
    have bodyFits : b.fits (z+1) := fitsMono b (show b.fits 1 from ha) (by omega)
    refine ⟨fun x v e rel=>?_,fun x v e rel=>?_⟩
    · exact wirePairCore (blankShape b) (.closed (blankShape b)) false z (r+1) r z z Q R hq hr ha ha
        (fun _ _ _ _=>Iff.rfl) rfl _ u rfl
        (fun T hT=> (ih (z+1) (r+1) (extendSlots T Q) (extendSlots T R) (by omega)
          bodyFits (extendBankEq eq T) (stableExtend hT hq) (stableExtend hT hr) (h-1) hu).1) x v e rel
    · exact wirePairCore (blankShape b) (.closed (blankShape b)) true z r (r+1) z z R Q hr hq ha ha
        (fun _ _ _ _=>Iff.rfl) rfl _ u rfl
        (fun T hT=> (ih (z+1) (r+1) (extendSlots T Q) (extendSlots T R) (by omega)
          bodyFits (extendBankEq eq T) (stableExtend hT hq) (stableExtend hT hr) (h-1) hu).2) x v e rel
  | fold b ih =>
    have hu : b.blankTree.height≤h-1 := by simp [Form.blankTree,Raw.Wire.height] at hw; omega
    let u : Raw.Stencil 0 := ⟨h-1,b.blankTree,hu⟩
    have bodyFits : b.fits (z+1) := fitsMono b ((Bool.and_eq_true _ _).mp ha).1 (by omega)
    refine ⟨fun x v e rel=>?_,fun x v e rel=>?_⟩
    · exact wirePairCore (blankShape b) (.fold (blankShape b)) false z (r+1) r z z Q R hq hr ha ha
        (fun _ _ _ _=>Iff.rfl) rfl _ u rfl
        (fun T hT=> (ih (z+1) (r+1) (extendSlots T Q) (extendSlots T R) (by omega)
          bodyFits (extendBankEq eq T) (stableExtend hT hq) (stableExtend hT hr) (h-1) hu).1) x v e rel
    · exact wirePairCore (blankShape b) (.fold (blankShape b)) true z r (r+1) z z R Q hr hq ha ha
        (fun _ _ _ _=>Iff.rfl) rfl _ u rfl
        (fun T hT=> (ih (z+1) (r+1) (extendSlots T Q) (extendSlots T R) (by omega)
          bodyFits (extendBankEq eq T) (stableExtend hT hq) (stableExtend hT hr) (h-1) hu).2) x v e rel

#print axioms blankWireBoth
end Aperture.Graded.Port.DirectReader
