import OrdinalAnalysisAdaptersPAClockReflection436.ModelModular
/-! The explicit inverse between two beta moduli in every QF PRA model.
This avoids an unformalized Euclidean algorithm or abstract CRT
principle. All witness arithmetic is positive. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.Packed
open Aperture.PRA Aperture.Bridge Aperture.Code
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

local instance : Std.Associative (fun a b : M=>a⊕ₚb) := ⟨addAssoc⟩
local instance : Std.Commutative (fun a b : M=>a⊕ₚb) := ⟨addComm⟩
local instance : Std.Associative (timesM : M→M→M) := ⟨mulMAssoc⟩
local instance : Std.Commutative (timesM : M→M→M) := ⟨mulMComm⟩

def indexMod (a c : M) := O⊕ₚtimesM a c
def inverseValue (a b c e : M) := O⊕ₚtimesM (timesM b c) (timesM (timesM a e) b)

theorem indexModSucc (a c : M) : indexMod a c=S (timesM a c) := by
  unfold indexMod
  rw [show (O : M)=S Z from rfl,addSucc,addZero]

theorem indexModNZ (a c : M) : indexMod a c≠Z := by
  rw [indexModSucc]
  exact Equations.nz _

theorem inverseAlgebra (a b c d e : M) (diff:b=a⊕ₚd) (multiple:c=timesM d e) :
    timesM (indexMod a c) (inverseValue a b c e)⊕ₚ
      timesM (timesM (timesM a a) e) (indexMod b c)=
    O⊕ₚtimesM (timesM (timesM (timesM a e) b) (indexMod a c)) (indexMod b c) := by
  let A:=timesM (timesM a e) b
  let Q:=timesM (timesM a a) e
  let m:=indexMod a c
  let m':=indexMod b c
  let I:=inverseValue a b c e
  have Aeq : A=timesM a c⊕ₚQ := by
    unfold A Q
    rw [diff,mulMAddRight,multiple]
    ac_rfl
  have mA : timesM m A=timesM a c⊕ₚtimesM m' Q := by
    unfold m indexMod
    rw [mulMAddLeft,mulMOneLeft]
    have e0 : timesM (timesM a c) A=timesM (timesM b c) Q := by
      unfold A Q
      ac_rfl
    rw [e0,Aeq]
    unfold m' indexMod
    rw [mulMAddLeft,mulMOneLeft]
    ac_rfl
  have plusA : timesM m I⊕ₚtimesM m A=m⊕ₚtimesM m' (timesM m A) := by
    unfold I inverseValue
    rw [mulMAddRight,mulMOneRight]
    unfold m' indexMod
    rw [mulMAddLeft,mulMOneLeft]
    have e1 : timesM m (timesM (timesM b c) A)=timesM (timesM b c) (timesM m A) := by ac_rfl
    rw [e1]
    ac_rfl
  have eq1 : (timesM m I⊕ₚtimesM Q m')⊕ₚtimesM a c=
      timesM m I⊕ₚ(timesM a c⊕ₚtimesM m' Q) := by ac_rfl
  have eq2 : m⊕ₚtimesM m' (timesM m A)=
      (O⊕ₚtimesM (timesM A m) m')⊕ₚtimesM a c := by
    unfold m indexMod
    have e2 : timesM m' (timesM (O⊕ₚtimesM a c) A)=timesM (timesM A (O⊕ₚtimesM a c)) m' := by
      ac_rfl
    rw [e2]
    ac_rfl
  have eM:=congrArg (fun x=>timesM m I⊕ₚx) mA
  have ee:=eq1.trans (eM.symm.trans (plusA.trans eq2))
  have e3:=congrArg (fun x=>x⊖ₚtimesM a c) ee
  simpa only [cancelRight] using e3

theorem inverseCongruence (a b c d e : M) (diff:b=a⊕ₚd) (multiple:c=timesM d e) :
    ModEq (indexMod b c) (timesM (indexMod a c) (inverseValue a b c e)) O :=
  modEqSigned (indexModNZ _ _) (inverseAlgebra a b c d e diff multiple)

#print axioms inverseCongruence
end Aperture.PRA.Packed
