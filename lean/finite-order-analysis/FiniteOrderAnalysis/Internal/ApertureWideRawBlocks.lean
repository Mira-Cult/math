import Lean.Meta.Tactic.Simp.RegisterCommand
import GradedClocks.Internal.AperturePrimitive
import GradedClocks.Internal.ApertureBatch
import GradedClocks.Internal.AperturePointers
import GradedClocks.Internal.AperturePR
import GradedClocks.Internal.ApertureBridge
import GradedClocks.Internal.ApertureKBAdapter
import GradedClocks.Internal.ApertureHistoryAdapter
import GradedClocks.Internal.ApertureCompare
import GradedClocks.Internal.ApertureRecognizer
import GradedClocks.Internal.ApertureNumeric
import GradedClocks.Internal.ApertureLinkCode
import GradedClocks.Internal.ApertureGradedRank
import GradedClocks.Internal.ApertureGradedLinkCode
import GradedClocks.Internal.ApertureGradedBoxCode
import GradedClocks.Internal.ApertureGradedStateCode
import GradedClocks.Internal.ApertureGradedFaces
import GradedClocks.Internal.ApertureGradedWireCode
import GradedClocks.Internal.ApertureGradedTransition
import GradedClocks.Internal.ApertureOrder
import GradedClocks.Internal.ApertureGradedRecognizer
import GradedClocks.Internal.ApertureWideMap
import GradedClocks.Internal.ApertureWideStep
import GradedClocks.Internal.ApertureWideKernel
import GradedClocks.Internal.ApertureWideProgram
import GradedClocks.Internal.ApertureWideDual
import GradedClocks.Internal.ApertureWideDualKernel
import GradedClocks.Internal.ApertureWideOmega
import GradedClocks.Internal.ApertureWideLiteral
import FiniteOrderAnalysis.Internal.ApertureWideRawAlias

/-! Send the global invalid prefix to a private grade-one row. A valid
grade g word uses grade g+2. The two shifts are syntactic, independent
of any ordinal rank, and keep the real width and every Ask digit. -/
namespace Aperture.Graded.Wide
open Aperture.KB hiding legal legalExact
open Aperture.Bridge Aperture.Batch

def targetRow (n : Nat) := pack [0,n]

theorem firstRow (n : Nat) : valid (board 1) [0,n] = true := by
  change valid (cap 1 0 true) [n] = true
  exact Code.legalExact 1 0 start (accessible (clockStops 1 0)) [n] |>.symm.trans rfl

theorem rowPriority (i j : Nat) (h : i < j) :
    test (program 1) (targetRow i) (targetRow j) = 1 := by
  rw [decides]
  apply ite_eq_left
  change earlier (board 1) (targetRow i) (targetRow j) = true
  simp [targetRow,earlier,unpack_pack,firstRow,before,h]

def promoteCode (g w : Nat) := pack (promote g (unpack w))

theorem promotePriority {g i j : Nat} (a : valid (board g) (unpack i) = true)
    (b : valid (board g) (unpack j) = true) (h : before (unpack i) (unpack j) = true) :
    test (program (g+2)) (promoteCode g i) (promoteCode g j) = 1 := by
  rw [decides]
  apply ite_eq_left
  change earlier (board (g+2)) (promoteCode g i) (promoteCode g j) = true
  simp [promoteCode,earlier,unpack_pack,validPromote,a,b,beforePromote g _ _ h]

noncomputable def fitting (n : Nat) := valid (board (decode n).1) (unpack (decode n).2)

def Dynamic.legalRun (n : Nat) := Aperture.Code.unary literalValid n == 1

def inject (n : Nat) :=
  if Dynamic.legalRun n then encode ((decode n).1+1) (promoteCode (decode n).1 (decode n).2)
  else encode 0 (targetRow n)

theorem injectEq (n : Nat) :
    inject n =
      if fitting n then encode ((decode n).1+1) (promoteCode (decode n).1 (decode n).2)
      else encode 0 (targetRow n) := by
  simp only [inject,Dynamic.legalRun,literalValidEq,unpack,valid,capOmega,fitting,board]
  split <;> simp_all

theorem orderedInject {y x : Nat} (h : literalOrder.lt y x) :
    test rootless (inject y) (inject x) = 1 := by
  change earlier (capOmega true) (y+1) (x+1) = true at h
  rw [earlier,unpack,unpack] at h
  change (if fitting y then
    fitting x && before ((decode y).1::unpack (decode y).2) ((decode x).1::unpack (decode x).2)
    else fitting x || decide (y+1 < x+1)) = true at h
  rw [rootlessSpec,injectEq,injectEq]
  cases hy : fitting y <;> cases hx : fitting x <;>
    simp only [hy,hx,decoded,Bool.false_eq_true,ite_false,ite_true,Bool.true_and,
      Bool.false_or,Bool.true_or,decide_eq_true_eq,Nat.succ_lt_succ_iff] at h ⊢
  · simpa using rowPriority y x h
  · simp
  · contradiction
  · simp [before] at h
    rcases h with e|⟨e,r⟩
    · simp [e]
    · unfold fitting at hy hx
      rw [e] at hy ⊢
      simpa using promotePriority hy hx r

#print axioms orderedInject
end Aperture.Graded.Wide
