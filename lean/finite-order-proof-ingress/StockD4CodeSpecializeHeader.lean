import StockD4CodeHeader
import StockSponsorPRAAnchoredFramePaint

/-! Exact header/Plan projection for a specialization constructor.
The scoped effective instruction emitter is deliberately a parameter. -/
set_option autoImplicit false
set_option warningAsError true

namespace Aperture.PRA.StockD4CodeHeader
open Bridge Code
open StockSponsor.PRA
open StockSponsor.PRA.Anchored (frameAtPR)
open StockIndexedUnifiedPRArithmetic (field)
open StockIndexedUnifiedPRPaint (pushPR)

variable {M : Type} [Ops M] [Model M]

/-- The old runtime supplies the packed scope pair ((sort,key),term).
Finite-words binding tag 22 and one-element Ren follow the same ABI. -/
def initialRenPR : PR 1 :=
  let v : PR 1 := .proj 0
  pushPR (pNode3 22 (one first (one first v)) (one second (one first v))
    (one second v)) .zero

theorem initialRen_eval (s n t : M) :
    at1 initialRenPR (pairN (pairN s n) t) = consN (node3M 22 s n t) Z := by
  unfold at1 initialRenPR
  simp only [StockWordFields.push_model,pNode3E,oneE,Equations.proj,fE,gE,Equations.zero]
  change consN (node3M 22 (Aperture.PRA.F (Aperture.PRA.F (pairN (pairN s n) t)))
    (G (Aperture.PRA.F (pairN (pairN s n) t))) (G (pairN (pairN s n) t))) Z = _
  simp only [fstPair,sndPair]

/-- Pass one actual captured old instruction word and its actual packed
Ren to the verified instruction renderer, when available. No hidden
instruction or new price is introduced by the header projection. -/
def specializePR (instructionPaint : PR 2) : PR 2 :=
  let c : PR 2 := .proj 0
  let rho := one initialRenPR (.proj 1)
  mkPR (two frameAtPR (field c 1) rho) (field c 2)
    (two instructionPaint c rho)

theorem specialize_eval (P : PR 2) (c v : M) :
    at2 (specializePR P) c v =
      mk (at2 frameAtPR (frame c) (at1 initialRenPR v)) (plan c)
        (at2 P c (at1 initialRenPR v)) := by
  unfold at2 specializePR
  simp only [packed,twoE,fieldE,oneE,Equations.proj] <;> rfl

theorem specialize_plan (P : PR 2) (c v : M) :
    at1 planPR (at2 (specializePR P) c v) = at1 planPR c := by
  rw [specialize_eval,plan_eval,plan_mk,plan_eval]

end Aperture.PRA.StockD4CodeHeader
#print axioms Aperture.PRA.StockD4CodeHeader.initialRen_eval
#print axioms Aperture.PRA.StockD4CodeHeader.specialize_plan
