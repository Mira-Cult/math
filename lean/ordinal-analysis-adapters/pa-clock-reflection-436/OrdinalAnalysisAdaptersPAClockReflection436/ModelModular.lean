import OrdinalAnalysisAdaptersPAClockReflection436.PRGraphCompleteSlot
/-! PR remainder congruence in arbitrary PRA models, using the existing
literal quotient/remainder computations. No gcd, CRT, induction on a
non-QF predicate, or standard-number assumption is imported. -/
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

def ModEq (m a b : M) : Prop := remM a m=remM b m

theorem remSmall' (a m : M) (h:a<ₚm) : remM a m=a := by
  have nz:m≠Z:=fun e=>noSuccZ _ (e ▸ h)
  apply remainderUnique a m Z a nz h
  rw [timesMZero,addZero]

theorem remAddMultiple (a m k : M) (nz:m≠Z) :
    remM (a⊕ₚtimesM k m) m=remM a m := by
  apply remainderUnique _ _ (quotM a m⊕ₚk) (remM a m) nz (remBound _ _ nz)
  rw [mulMAddLeft,addAssoc,addComm (timesM k m),←addAssoc,quotRem]

theorem remMulZero (a m : M) (nz:m≠Z) : remM (timesM a m) m=Z := by
  simpa only [addZero,remZero] using remAddMultiple Z m a nz

theorem quotientDivides (a m : M) (h:remM a m=Z) :
    timesM (quotM a m) m=a := by simpa only [h,addZ] using quotRem a m

theorem modEqSigned {m a b u v : M} (nz:m≠Z)
    (h:a⊕ₚtimesM u m=b⊕ₚtimesM v m) : ModEq m a b := by
  have e:=congrArg (fun x=>remM x m) h
  rwa [remAddMultiple _ _ _ nz,remAddMultiple _ _ _ nz] at e

theorem modEqDecompose (m a : M) (nz:m≠Z) :
    ModEq m a (remM a m) := by
  unfold ModEq
  rw [remSmall' _ _ (remBound _ _ nz)]

theorem modEqAddRight {m a b : M} (nz:m≠Z) (h:ModEq m a b) (c:M) :
    ModEq m (a⊕ₚc) (b⊕ₚc) := by
  let q:=quotM a m
  let q' :=quotM b m
  apply modEqSigned (u:=q') (v:=q) nz
  unfold ModEq at h
  have aEq:=quotRem a m
  have bEq:=quotRem b m
  calc
    (a⊕ₚc)⊕ₚtimesM q' m =
      ((timesM q m⊕ₚremM a m)⊕ₚc)⊕ₚtimesM q' m :=
        congrArg (fun x=>(x⊕ₚc)⊕ₚtimesM q' m) aEq.symm
    _ = (timesM q' m⊕ₚremM b m)⊕ₚ(c⊕ₚtimesM q m) := by
      rw [h]
      ac_rfl
    _ = (b⊕ₚc)⊕ₚtimesM q m := by rw [show timesM q' m⊕ₚremM b m=b from bEq,addAssoc]

theorem modEqMulRight {m a b : M} (nz:m≠Z) (h:ModEq m a b) (c:M) :
    ModEq m (timesM a c) (timesM b c) := by
  let q:=quotM a m
  let q':=quotM b m
  apply modEqSigned (u:=timesM q' c) (v:=timesM q c) nz
  unfold ModEq at h
  have aEq:=quotRem a m
  have bEq:=quotRem b m
  calc
    timesM a c⊕ₚtimesM (timesM q' c) m =
      timesM (timesM q m⊕ₚremM a m) c⊕ₚtimesM (timesM q' c) m :=
      congrArg (fun x=>timesM x c⊕ₚtimesM (timesM q' c) m) aEq.symm
    _ = timesM (timesM q' m⊕ₚremM b m) c⊕ₚtimesM (timesM q c) m := by
      rw [mulMAddLeft,mulMAddLeft,h]
      have ea : timesM (timesM q m) c=timesM (timesM q c) m := by ac_rfl
      have eb : timesM (timesM q' c) m=timesM (timesM q' m) c := by ac_rfl
      rw [ea,eb]
      ac_rfl
    _ = timesM b c⊕ₚtimesM (timesM q c) m := by rw [show timesM q' m⊕ₚremM b m=b from bEq]

theorem modEqAddBoth {m a b c d : M} (nz:m≠Z) (h:ModEq m a b) (k:ModEq m c d) :
    ModEq m (a⊕ₚc) (b⊕ₚd) := by
  have h1:=modEqAddRight nz h c
  have h2:=modEqAddRight nz k b
  unfold ModEq at *
  rw [addComm c b,addComm d b] at h2
  exact h1.trans h2

theorem modEqMulBoth {m a b c d : M} (nz:m≠Z) (h:ModEq m a b) (k:ModEq m c d) :
    ModEq m (timesM a c) (timesM b d) := by
  have h1:=modEqMulRight nz h c
  have h2:=modEqMulRight nz k b
  unfold ModEq at *
  rw [mulMComm c b,mulMComm d b] at h2
  exact h1.trans h2

#print axioms modEqAddBoth
#print axioms modEqMulBoth
end Aperture.PRA.Packed
