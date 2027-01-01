import PrimitiveDescent.Internal.DriverReady
set_option autoImplicit false
namespace StockDriverReady
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Graded
open Aperture.Graded.PrimitiveDescent
open Aperture.Code (unary loop)

/-- The actual stack register in the original accumulator. A zero
register is either blocked or an empty instruction stack. -/
def liveRegister (x : Nat) : Prop := (decode (decode (decode x).2).1).2 ≠ 0

theorem liveRegisterExact {g d : Nat} (b : Raw.Body g d) (q : Raw.Config g d) (w : Word) :
    liveRegister (Encoded.capture b q w) ↔ active q := by
  cases q with
  | blocked => simp [liveRegister,Encoded.capture,Encoded.project,Code.state,active,decoded,decode]
  | run x k =>
    cases k with
    | nil => simp [liveRegister,Encoded.capture,Encoded.project,Code.state,Code.stack,active,decoded,pack]
    | cons op k => simp [liveRegister,Encoded.capture,Encoded.project,Code.state,Code.stack,active,decoded,pack]

/-- The actual PR accumulator, not merely its host path projection,
has a nonempty stack at every stage of an all-ready run. -/
theorem liveAccumulator {g d : Nat} (b : Raw.Body g d) (n : Nat)
    (ready : Ready b start (n+1)) :
    liveRegister (loop (unary Encoded.next) n (unary Encoded.init (Encoded.seed b))) := by
  have h : Ready b start n := fun j hj => ready j (Nat.lt_succ_of_lt hj)
  rw [Encoded.initSpec,Encoded.many _ _ _ _ h,List.append_nil,liveRegisterExact]
  exact ready n (Nat.lt_succ_self _)

#print axioms liveRegisterExact
#print axioms liveAccumulator
end StockDriverReady
