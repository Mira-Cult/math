import NativeQueryComputability.SourceEventComputable
import PrimitiveDescent.Internal.PRDescentKit

namespace NativeQuery.ComputableSourceWalk
open Aperture.ComputabilityBridge Aperture.Graded.PrimitiveDescent.Index
open Aperture.Batch (decoded encoded)
def rule (n : Nat) := (Aperture.Batch.decode n).1
def data (n : Nat) := (Aperture.Batch.decode (Aperture.Batch.decode n).2).1
def firstCode (n : Nat) := (Aperture.Batch.decode (Aperture.Batch.decode (Aperture.Batch.decode n).2).2).1
def secondCode (n : Nat) := (Aperture.Batch.decode (Aperture.Batch.decode (Aperture.Batch.decode n).2).2).2
def hasChild (n : Nat) : Bool := decide (3≤rule n ∧ rule n<24)
def isBinary (n : Nat) : Bool := decide (rule n=9 ∨ rule n=12 ∨ rule n=16 ∨ rule n=17)

theorem childBound (n : Nat) (h : hasChild n=true) : firstCode n<n ∧ secondCode n<n := by
  have h0:=FoldOps.pair_ge (Aperture.Batch.decode n).1 (Aperture.Batch.decode n).2
  have h1:=FoldOps.pair_ge (Aperture.Batch.decode (Aperture.Batch.decode n).2).1 (Aperture.Batch.decode (Aperture.Batch.decode n).2).2
  have h2:=FoldOps.pair_ge (firstCode n) (secondCode n)
  rw [encoded] at h0 h1
  unfold firstCode secondCode at h2 ⊢
  rw [encoded] at h2
  have ht : 3 ≤ (Aperture.Batch.decode n).1 := (of_decide_eq_true h).1
  omega

theorem rulePrim : Primrec rule := firstPrim
theorem dataPrim : Primrec data := firstPrim.comp secondPrim
theorem firstCodePrim : Primrec firstCode := firstPrim.comp (secondPrim.comp secondPrim)
theorem secondCodePrim : Primrec secondCode := secondPrim.comp (secondPrim.comp secondPrim)
theorem childPrim : Primrec hasChild :=
  ((Primrec.nat_le.comp (Primrec.const 3) rulePrim).and (Primrec.nat_lt.comp rulePrim (Primrec.const 24))).decide
theorem binaryPrim : Primrec isBinary :=
  (((Primrec.eq.comp rulePrim (Primrec.const 9)).or (Primrec.eq.comp rulePrim (Primrec.const 12))).or
    ((Primrec.eq.comp rulePrim (Primrec.const 16)).or (Primrec.eq.comp rulePrim (Primrec.const 17)))).decide.of_eq fun n=>by
      simp [isBinary,or_assoc]


end NativeQuery.ComputableSourceWalk
