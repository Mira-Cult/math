import OriginalSeedRecoder.Transport.ZeroLabels
import OriginalSeedRecoder.Arithmetic.PRAMove

/-! Context transport over the literal PR encoding of a list. Equality
of a width and all visible slots suffices, even at nonstandard widths. -/
namespace Aperture.PRA.Rows
open Bridge Code Finite
variable {M : Type} [Ops M] [Model M]

theorem sameRows {x y : M} (h : width x = width y)
    (e : ∀ i, i <ₚ width x → slot i x = slot i y) : x = y := by
  have aux : ∀ i, drop (width x ⊖ₚ i) x = drop (width x ⊖ₚ i) y := by
    refine Model.induction _ (by unfold drop run subM; pra_matrix) ?_ ?_
    · rw [subZ,widthEnd,h,widthEnd]
    · intro i ih
      rw [subS]
      by_cases z : width x ⊖ₚ i = Z
      · rw [z,predZ];rw [z] at ih;exact ih
      · let j := P (width x ⊖ₚ i)
        have a : j <ₚ width x := by
          have q := leParts (width x ⊖ₚ i) i
          rw [addBack _ _ z] at q
          unfold LTh j;rw [pos z];exact q
        have b := a
        rw [h] at b
        have xl := cons_decode (bounds.mp (show inBounds j x from a))
        have yl := cons_decode (bounds.mp (show inBounds j y from b))
        have htail : tail (drop j x) = tail (drop j y) := by
          rw [←dropS,←dropS,show S j = _ from pos z,ih]
        have hhead : head (drop j x) = head (drop j y) := e j a
        rw [hhead,htail] at xl
        exact xl.symm.trans yl
  simpa only [subSelf,dropZ] using aux (width x)

theorem mapCons (f : PR 2) (d x g : M) :
    at2 (Pool.mapped f) d (consN x g) =
    consN (at2 f d x) (at2 (Pool.mapped f) d g) := by
  apply sameRows
  · rw [Pool.mappedWidth,widthCons,widthCons,Pool.mappedWidth]
  · intro i h
    rw [Pool.mappedWidth] at h
    rw [Pool.mappedSlot _ _ h]
    rw [widthCons] at h
    rcases casesZS i with z|⟨j,z⟩
    · rw [z,slotZ,slotZ]
    · rw [z] at h
      rw [z,slotS,slotS,Pool.mappedSlot _ _ (lePred h)]

theorem mapNil (f : PR 2) (d : M) : at2 (Pool.mapped f) d Z = Z := by
  apply sameRows
  · rw [Pool.mappedWidth]
  · intro i h;rw [Pool.mappedWidth,widthNil] at h;exact False.elim (noSuccZ _ h)

theorem mapAt {i g x : M} (f : PR 2) (d : M) (h : At i g x) :
    At i (at2 (Pool.mapped f) d g) (at2 f d x) := by
  refine ⟨?_,?_⟩
  · rw [inBounds,Pool.mappedWidth]; exact h.1
  · rw [Pool.mappedSlot _ _ h.1,h.2]

end Aperture.PRA.Rows

namespace Aperture.PRA.Finite.Expr
open Bridge Code Rows
variable {M : Type} [Ops M] [Model M]

def plugRow : PR 2 := two (machine.action machine.plugVar).term (.proj 1) (.proj 0)
def shiftRow : PR 2 := two (machine.action raiseVar).term (.proj 1) (pair .zero (.proj 0))

theorem plugRowE (i a x : M) : at2 plugRow (pairN i a) x = machine.plug x i a := by
  unfold at2 plugRow;rw [twoE,Equations.proj,Equations.proj];rfl
theorem shiftRowE (b x : M) : at2 shiftRow b x = machine.shift x Z b := by
  unfold at2 shiftRow;rw [twoE,pairE,Equations.zero,Equations.proj,Equations.proj];rfl

def slots (g i a : M) := at2 (Pool.mapped plugRow) (pairN i a) g
def weak (g : M) := at2 (Pool.mapped shiftRow) O g
def Neat (g : M) := at2 (Pool.mapped shiftRow) Z g = g

theorem slotsLength (g i a : M) : width (slots g i a) = width g := Pool.mappedWidth ..
theorem weakLength (g : M) : width (weak g) = width g := Pool.mappedWidth ..
theorem slotsCons (t g i a : M) :
    slots (consN t g) i a = consN (machine.plug t i a) (slots g i a) := by
  unfold slots;rw [mapCons,plugRowE]
theorem weakCons (t g : M) : weak (consN t g) = consN (wk t) (weak g) := by
  unfold weak;rw [mapCons,shiftRowE];rfl
theorem slotsNil (i a : M) : slots Z i a = Z := mapNil ..
theorem weakNil : weak (Z:M) = Z := mapNil ..

theorem slotPlug {g j : M} (h : j <ₚ width g) (i a : M) :
    slot j (slots g i a) = machine.plug (slot j g) i a := by
  rw [slots,Pool.mappedSlot _ _ h,plugRowE]
theorem slotWeak {g j : M} (h : j <ₚ width g) : slot j (weak g) = wk (slot j g) := by
  rw [weak,Pool.mappedSlot _ _ h,shiftRowE];rfl

theorem inSlots {j g x : M} (h : At j g x) (i a : M) :
    At j (slots g i a) (machine.plug x i a) := by
  simpa only [slots,plugRowE] using mapAt plugRow (pairN i a) h

theorem inWeak {j g x : M} (h : At j g x) : At j (weak g) (wk x) := by
  have e := mapAt shiftRow O h
  rw [shiftRowE] at e;exact e

theorem neatIff {g : M} : Neat g ↔ ∀ j, j <ₚ width g → machine.normal (slot j g) := by
  constructor
  · intro h j u
    have q := Pool.mappedSlot shiftRow Z u
    rw [show at2 (Pool.mapped shiftRow) Z g = g from h,shiftRowE] at q;exact q.symm
  · intro h
    apply sameRows (Pool.mappedWidth ..)
    intro j u;rw [Pool.mappedWidth] at u
    rw [Pool.mappedSlot _ _ u,shiftRowE];exact h _ u

theorem neatSlots (g i a : M) : Neat (slots g i a) := by
  apply neatIff.mpr;intro j h
  rw [slotsLength] at h
  rw [slotPlug h];exact machine.normalPlug ..

theorem slotsWeak (g i a : M) : slots (weak g) (S i) a = weak (slots g i a) := by
  apply sameRows
  · rw [slotsLength,weakLength,weakLength,slotsLength]
  · intro j h;rw [slotsLength] at h
    have e := h;rw [weakLength] at e
    have q : j <ₚ width (slots g i a) := by rw [slotsLength];exact e
    rw [slotPlug h,slotWeak e,plugWk,slotWeak q,slotPlug e]

theorem openWeak {g : M} (h : Neat g) (a : M) : slots (weak g) Z a = g := by
  apply sameRows
  · rw [slotsLength,weakLength]
  · intro j b;rw [slotsLength] at b
    have e := b;rw [weakLength] at e
    rw [slotPlug b,slotWeak e]
    exact openedWk _ _ (neatIff.mp h _ e)

#print axioms slotsWeak
end Aperture.PRA.Finite.Expr
