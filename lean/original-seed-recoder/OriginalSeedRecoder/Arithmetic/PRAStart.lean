import OriginalSeedRecoder.Arithmetic.PRASelected

/-! Closed constants and the first transition from the exact numeric seed. -/
namespace Aperture.PRA
variable {M : Type} [Ops M] [Model M]

theorem litAdd (m n : Nat) : (lit (m+n) : M) = lit m ⊕ₚ lit n := by
  induction n with
  | zero => rw [Nat.add_zero,lit,addZ]
  | succ n ih => rw [Nat.add_succ,lit,ih,lit,addS]

theorem litTri (m : Nat) : (lit (Batch.tri m) : M) = tri (lit m) := by
  induction m with
  | zero => rw [Batch.tri,lit,triZ]
  | succ m ih => rw [Batch.tri,lit,litAdd,ih,lit,triS]

theorem litPair (m n : Nat) : (lit (Batch.encode m n) : M) = pairN (lit m) (lit n) := by
  rw [Batch.encode,litAdd,litTri,litAdd]; rfl

namespace Exec
open Graded

theorem frameLit (t x a : Nat) :
    (lit (Graded.Code.frame t x a) : M) = frame t (lit x) (lit a) := by
  rw [Graded.Code.frame,litPair,litPair];rfl

theorem dotEq : (dot : M) = frame 0 Z (consN Z (pairN Z (frame 1 Z))) := by
  rw [dot,Graded.Code.box,frameLit,Graded.Code.summary,lit,lit,litPair,litPair,frameLit];rfl

theorem shiftLit (n : Nat) :
    (lit (Graded.Code.link (.shift n)) : M) = shift (lit n) := by
  rw [Graded.Code.link,litPair,litPair];rfl

theorem protectEq (d x : M) : protect d x = guardBox d (shift Z) Z x := by
  rw [protect,shiftLit];rfl

theorem transferEq (d x : M) : Pool.transfer d x = guardBox d (shift O) Z x := by
  rw [Pool.transfer,shiftLit];rfl

theorem gapZ : gapAt (Z:M) = shift O := by rw [gapAt,runZ,shiftLit];rfl
theorem gapS (z : M) : gapAt (S z) = liftAt Z (gapAt z) := by
  rw [gapAt,runS];unfold at1;rw [liftAtE,constE,Equations.proj];rfl

theorem gapOne : (lit (Graded.Code.link (Graded.gap 1)) : M) = gapAt O := by
  rw [Graded.Code.link,litPair,litPair,O,gapS,gapZ,liftAt,shift,fstPair,sndPair,fstPair,sndPair]
  change pairN (S Z) (pairN (S Z) (S (lit (Batch.encode 0 0)))) = _
  rw [litPair]; rfl

theorem initialEq : (lit Graded.Code.initial : M) = pairN dot (put 0 Z Z) := by
  rw [Graded.Code.initial,Graded.start,Graded.Code.state,litPair]
  rw [Graded.Code.stackCons,lit,Graded.Code.instr,litPair,litPair];rfl

theorem startBefore (p : Joint) (x d g root : M) (seed : at1 p.build x = pairN d (pairN g root)) :
    p.start x = before d g root dot Z dot Z 0 Z Z Z (at1 p.rows x) := by
  rw [Joint.start,seed,initialEq]
  have u (s : M) : at1 PrimitiveDescent.Encoded.init s = pairN s (pairN (pairN dot (put 0 Z Z)) Z) := by
    unfold at1 PrimitiveDescent.Encoded.init
    simp only [pra_eval]
    rw [← initialEq];rfl
  rw [u];rfl

theorem firstTick (p : Joint) (x d g root q : M)
    (seed : at1 p.build x = pairN d (pairN g root)) (grade : F x = g) (height : F root = q) :
    p.tick Z x (p.start x) =
      before d g root dot (put 9 Z Z) dot (put 9 Z Z) 1
        (pairN root (launchPool d)) (pairN q (launchPool d)) (consN q Z)
        (at3 p.revise Z x (p.start x)) := by
  rw [startBefore _ _ _ _ _ seed]
  have width : F (at1 p.build x) = d := by rw [seed,fstPair]
  exact (launchBody (d:=d) g root dot Z dot Z Z Z height).run p Z x Z (at1 p.rows x) grade width

#print axioms firstTick
#print axioms dotEq
#print axioms gapOne
end Exec
end Aperture.PRA
