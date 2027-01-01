import OrdinalAnalysisAdaptersPAClockReflection436.ModelModular
/-! Constructive positive CRT promotion law on actual QF PRA remainders. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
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

def promoteM (b P J r m0 : M) :=
  b⊕ₚtimesM (timesM P J) (r⊕ₚtimesM m0 b)

theorem promoteNew (b P J r m0 : M) (h:ModEq (S m0) (timesM P J) O) :
    ModEq (S m0) (promoteM b P J r m0) r := by
  have nz : S m0≠Z:=Equations.nz _
  let delta:=r⊕ₚtimesM m0 b
  have h2 := modEqAddBoth nz (show ModEq (S m0) b b from rfl)
    (modEqMulRight nz h delta)
  rw [mulMOneLeft] at h2
  have eq : b⊕ₚdelta=r⊕ₚtimesM b (S m0) := by
    unfold delta
    rw [timesMSuccRight,mulMComm b m0]
    ac_rfl
  rw [eq] at h2
  unfold ModEq at h2 ⊢
  rw [remAddMultiple _ _ _ nz] at h2
  exact h2

theorem promoteOld (b P J r m0 m : M) (nz:m≠Z) (h:remM P m=Z) :
    ModEq m (promoteM b P J r m0) b := by
  have e:=quotientDivides _ _ h
  unfold promoteM ModEq
  let delta:=r⊕ₚtimesM m0 b
  have eq : timesM (timesM P J) delta=timesM (timesM (timesM (quotM P m) J) delta) m :=
    by
      conv => lhs;rw [←e]
      ac_rfl
  rw [show timesM (timesM P J) (r⊕ₚtimesM m0 b)=
    timesM (timesM (timesM (quotM P m) J) delta) m from eq]
  exact remAddMultiple _ _ _ nz

#print axioms promoteNew
#print axioms promoteOld
end Aperture.PRA.Packed
