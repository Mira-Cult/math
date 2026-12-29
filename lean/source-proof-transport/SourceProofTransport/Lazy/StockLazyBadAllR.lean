import SourceProofTransport.Lazy.StockLazyReadyAllR

set_option warningAsError true

namespace StockLazyBadAllR
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockReadyAll (Value NHead NCore PCore)
open StockArithmeticTerminal (bad badRoof badNegative)
open StockReadyMath (rootBeta Zig)

theorem badRigid {a : E} (h : bad a = true) : rootBeta a = none := by
  cases a <;> try rfl
  case ap => simp [bad] at h

theorem noNeutralUnderCast {C : Frame} {s : Nat} {a b : E} {n : Nat} {r : Role}
    (z : Zig rootBeta b (.all s a) n) (h : Read C r (neg b))
    (old : badRoof (bracket C) = true) : False := by
  have good := badNegative old h.mem
  have rigid := StockReadyAll.rigidEq z (badRigid good) rfl
  rw [rigid] at good
  change false = true at good
  contradiction

inductive Chase (R : Root) (k : Nat) (C : Frame) (s : Nat) (a : E) where
  | request : StockLazyReadyAllR.Scoped R k C → Chase R k C s a
  | negOut {b : E} {n : Nat} :
      Zig rootBeta b (.all s a) n →
      (old : Value k C (pos (.neg b))) → Chase R k C s a

def requestOfCore {R : Root} {k : Nat} {C F : Frame} {s n : Nat} {a : E} {r : Role}
    (p : StockLazyQuantRun.Family R k s n a F r) (g : StockReadyAll.Env k C F) :
    NCore k C (.all s a) → StockLazyReadyAllR.Scoped R k C
  | .request _ ht q => StockLazyReadyAllR.specialize p g ht q

/-- Exhausts every actual signedView at an original AllR negative
receiver in a bad ambient state. Casts are interpreted by the public
view, not stripped by syntactic guesswork. A surviving negOut is a
real pending modal return, not a missing Fresh or invented neutral. -/
def chase {R : Root} {k : Nat} {C F : Frame} {s n : Nat} {a : E} {r : Role}
    (p : StockLazyQuantRun.Family R k s n a F r) (g : StockReadyAll.Env k C F)
    (q : Value k C (neg (.all s a))) (old : badRoof (bracket C) = true) : Chase R k C s a :=
  let d := StockReadyAll.signedView q
  match d.head with
  | .neutral h => False.elim (noNeutralUnderCast d.path h old)
  | .core n =>
    let z := StockReadyAll.reverseZig d.path
    let eq := StockReadyAll.rigidEq z rfl n.rigid
    .request (requestOfCore p g (eq.symm ▸ n))
  | .negOut w => .negOut d.path w

theorem requestOfCore_exact {R : Root} {k : Nat} {C F : Frame} {s n : Nat} {a : E} {r : Role}
    (p : StockLazyQuantRun.Family R k s n a F r) (g : StockReadyAll.Env k C F)
    (q : NCore k C (.all s a)) (o : StockLazyRun.Realization R k) :
    StockReadyAll.coreToCore (.family p.roof p.matrix (p.code.eager o) g) q =
      .go ((requestOfCore p g q).eager o) := by
  cases q
  rfl

/-- At the exact outstanding old negOut, v2 resumes the actual positive
old value and passes the original family under affirm plus its true
typed cast. It is not sound to drop this callback or guess a Fresh. -/
theorem negOut_exact {R : Root} {k : Nat} {C F : Frame} {s n : Nat} {a b : E} {r : Role} {m : Nat}
    (p : StockLazyQuantRun.Family R k s n a F r) (g : StockReadyAll.Env k C F)
    (z : Zig rootBeta b (.all s a) m) (w : Value k C (pos (.neg b))) (o : StockLazyRun.Realization R k) :
    StockReadyAll.heads (.core (.family p.roof p.matrix (p.code.eager o) g)) (.negOut w)
      (StockReadyAll.reverseZig z) =
    .go (.play w (.affirm (.castP (StockReadyAll.reverseZig z) (.family p.roof p.matrix (p.code.eager o) g)))
      (.nil (E.neg b))) := rfl


def Chase.eager {R : Root} {k : Nat} {C F : Frame} {s n : Nat} {a : E} {r : Role}
    (p : StockLazyQuantRun.Family R k s n a F r) (g : StockReadyAll.Env k C F)
    (o : StockLazyRun.Realization R k) : Chase R k C s a → StockReadyAll.Action k C
  | .request q => .go (q.eager o)
  | @Chase.negOut _ _ _ _ _ b _ z w =>
    .go (.play w (.affirm (.castP (StockReadyAll.reverseZig z)
        (.family p.roof p.matrix (p.code.eager o) g))) (.nil (E.neg b)))

theorem chase_actual {R : Root} {k : Nat} {C F : Frame} {s n : Nat} {a : E} {r : Role}
    (p : StockLazyQuantRun.Family R k s n a F r) (g : StockReadyAll.Env k C F)
    (q : Value k C (neg (.all s a))) (old : badRoof (bracket C) = true)
    (o : StockLazyRun.Realization R k) :
    Chase.eager p g o (chase p g q old) =
      StockReadyAll.step (.play (.family p.roof p.matrix (p.code.eager o) g)
        q (.nil (E.all s a))) := by
  let d := StockReadyAll.signedView q
  change Chase.eager p g o (chase p g q old) =
    StockReadyAll.heads (.core (.family p.roof p.matrix (p.code.eager o) g))
      d.head (StockReadyAll.reverseZig d.path)
  change Chase.eager p g o
    (match d.head with
      | .neutral h => False.elim (noNeutralUnderCast d.path h old)
      | .core n =>
        let z := StockReadyAll.reverseZig d.path
        let eq := StockReadyAll.rigidEq z rfl n.rigid
        .request (requestOfCore p g (eq.symm ▸ n))
      | .negOut w => .negOut d.path w) = _
  cases d.head with
  | neutral h => exact False.elim (noNeutralUnderCast d.path h old)
  | core n =>
    let z := StockReadyAll.reverseZig d.path
    let eq := StockReadyAll.rigidEq z rfl n.rigid
    exact (requestOfCore_exact p g (eq.symm ▸ n) o).symm
  | negOut w => exact (negOut_exact p g d.path w o).symm

theorem requestOfCore_origin {R : Root} {k : Nat} {C F : Frame} {s n : Nat} {a : E} {r : Role}
    (p : StockLazyQuantRun.Family R k s n a F r) (g : StockReadyAll.Env k C F)
    (q : NCore k C (.all s a)) :
    (requestOfCore p g q).code.source = p.code.source := by cases q; rfl


def onCaptured {R : Root} {k : Nat} {C F : Frame} {site : Site}
    (x : StockLazyReadyAllR.Captured R k C F site) (old : badRoof (bracket C) = true) :
    Chase R k C x.s x.a := chase x.family x.old (x.old.read x.selector) old

theorem actualOnCaptured {R : Root} {k : Nat} {C F : Frame} {site : Site}
    (x : StockLazyReadyAllR.Captured R k C F site) (old : badRoof (bracket C) = true)
    (o : StockLazyRun.Realization R k) :
    Chase.eager x.family x.old o (onCaptured x old) =
      StockReadyAll.step (.play (.family x.family.roof x.family.matrix
        (x.family.code.eager o) x.old) (x.old.read x.selector) (.nil (E.all x.s x.a))) :=
  chase_actual x.family x.old (x.old.read x.selector) old o

/-- Earliest unsupported deferred transition after a real negOut return:
the actual original receiver suspension stores a negative packet
containing the family. A positive-only loan cannot represent this
closure without prematurely materializing the family body. -/
theorem modalReceiverSuspend {R : Root} {k : Nat} {C F D : Frame} {s n : Nat}
    {a b : E} {r j : Role} {m : Nat}
    (p : StockLazyQuantRun.Family R k s n a F r) (g : StockReadyAll.Env k C F)
    (z : Zig rootBeta b (.all s a) m)
    (K : StockReadyAll.SourceTree k (⟨j,neg (.neg b)⟩::D)) (old : StockReadyAll.Env k C D)
    (o : StockLazyRun.Realization R k) :
    let q : Value k C (neg (.neg b)) :=
      .affirm (.castP (StockReadyAll.reverseZig z) (.family p.roof p.matrix (p.code.eager o) g))
    StockReadyAll.step (.play (.suspend K old) q (.nil (E.neg b))) =
      .go (.exec K (.cons (.castN (.nil (E.neg b)) q) old)) := rfl

#print axioms chase
#print axioms requestOfCore_exact
#print axioms negOut_exact
end StockLazyBadAllR
