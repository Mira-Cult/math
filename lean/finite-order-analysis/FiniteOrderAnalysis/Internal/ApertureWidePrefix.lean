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

/-! The selector preserves every old binary comparison at a fixed d,
including pairs of invalid histories (then ordinary numerical order).
This is an actual PR map on all codes, independent of the proof-to-play
choice functions. It says nothing about cross-width invalid priorities. -/
namespace Aperture.Graded.Wide
open Aperture.Bridge Aperture.Batch Aperture.KB

def row (d i : Nat) := encode d i + 1

def rowCode : PR 2 := Aperture.Code.inc (Aperture.Code.pair (.proj 0) (.proj 1))

theorem rowRun (d i : Nat) : test rowCode d i = row d i := by
  unfold test rowCode
  rw [Aperture.Code.runInc,Aperture.Code.runPair]
  rfl

theorem rowWord (d i : Nat) : unpack (row d i) = d :: unpack i := by
  rw [row,unpack,decoded]

theorem rowLt (d i j : Nat) : row d i < row d j ↔ i < j := by
  unfold row encode
  constructor
  · intro h
    apply Nat.lt_of_not_le
    intro u
    have b := Aperture.Code.triMono (d+j) (d+i) (by omega)
    omega
  · intro u
    have b := Aperture.Code.triMono (d+i) (d+j) (by omega)
    omega

theorem priority (g d i j : Nat) :
    earlier (board g) (row d i) (row d j) =
      earlier (Graded.cap g d true) i j := by
  simp only [earlier,rowWord,board,valid,before,rowLt]
  simp

theorem fixedSlice (g d i j : Nat) :
    test (program g) (test rowCode d i) (test rowCode d j) =
      test (Code.program g d) i j := by
  rw [rowRun,rowRun,decides,Code.decides]
  change (if earlier (board g) (row d i) (row d j) then 1 else 0 : Nat) =
    if earlier (Graded.cap g d true) i j then 1 else 0
  rw [priority]

#print axioms fixedSlice
end Aperture.Graded.Wide
