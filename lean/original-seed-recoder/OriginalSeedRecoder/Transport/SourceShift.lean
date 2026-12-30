import OriginalSeedRecoder.Transport.SourcePacketCode
import OriginalSeedRecoder.Transport.OmegaScope
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss less lessE eqvE small large leOrLt)
variable {M : Type} [Ops M] [Model M]

namespace Binder

/-! Arbitrarily many ordinary binders only act by one arithmetic
shift. No external induction on the number of pending binders. -/

theorem compose (x k i : M) :
    machine.shift (machine.shift x Z k) Z i = machine.shift x Z (k ⊕ₚ i) :=
  machine.liftJoin x Z Z k i (leR _) (leZ _)

theorem wkShift (x k : M) :
    wk (machine.shift x Z k) = machine.shift x Z (S k) := by
  have h := compose x k O
  rw [show (O:M) = S Z from rfl,addS,addZ] at h;exact h

theorem chCompose (x k i : M) :
    changeAt (raising Z i) (changeAt (raising Z k) x) = changeAt (raising Z (k ⊕ₚ i)) x := by
  rw [changeShift,changeShift,changeShift,compose]

open View (wkScope chScope nsWidth xsWidth nsSlot xsSlot onPt point)

theorem scopeCompose (e k i : M) :
    chScope (raising Z i) (chScope (raising Z k) e) = chScope (raising Z (k ⊕ₚ i)) e := by
  simp only [chScope,fstPair,sndPair,Expr.pairEq]
  constructor
  · apply sameRows (by simp only [nsWidth])
    intro j h;rw [nsWidth,nsWidth] at h
    rw [nsSlot _ (by rw [nsWidth];exact h),nsSlot _ h,nsSlot _ h,chCompose]
  · apply sameRows (by simp only [xsWidth])
    intro j h;rw [xsWidth,xsWidth] at h
    rw [xsSlot _ (by rw [xsWidth];exact h),xsSlot _ h,xsSlot _ h]
    simp only [onPt,point,fstPair,sndPair,chCompose]

theorem wkScopeStep (e k : M) :
    wkScope (chScope (raising Z k) e) = chScope (raising Z (S k)) e := by
  rw [wkScope,scopeCompose,show (O:M) = S Z from rfl,addS,addZ]

theorem shiftVariable (i k : M) : machine.shift (variableN i) Z k = variableN (i ⊕ₚ k) := by
  rw [Printer.shiftVar,cutoff,large (leZ _)]

theorem freshShift (k : M) : machine.shift (variableN Z) Z k = variableN k := by
  rw [shiftVariable,addZero]

#print axioms wkShift
#print axioms wkScopeStep
end Binder
end Aperture.PRA.Finite.Expr.Plain
