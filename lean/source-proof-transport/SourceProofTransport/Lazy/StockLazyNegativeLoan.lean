import SourceProofTransport.Lazy.StockLazyBadAllR

set_option warningAsError true

namespace StockLazyNegativeLoan
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockReadyMath (Zig rootBeta)
open StockArithmeticTerminal (badRoof badPositive)
open StockReadyAll (Value Env SourceTree)

/-- Negative received slot, deliberately not a Ready Value: its affirmed
producer is the original unopened typed AllR family. Both casts are
literal old machine paths with their actual directions. -/
structure Loan (R : Root) (k : Nat) (C : Frame) (a : E) where
  originalFrame : Frame
  site : Site
  original : StockLazyReadyAllR.Captured R k C originalFrame site
  base : E
  outDegree : Nat
  out : Zig rootBeta base (.all original.s original.a) outDegree
  inDegree : Nat
  into : Zig rootBeta (.neg base) a inDegree

def Loan.eager {R : Root} {k : Nat} {C : Frame} {a : E}
    (x : Loan R k C a) (o : StockLazyRun.Realization R k) : Value k C (neg a) :=
  .castN x.into (.affirm (.castP (StockReadyAll.reverseZig x.out)
    (.family x.original.family.roof x.original.family.matrix
      (x.original.family.code.eager o) x.original.old)))

/-- A scoped consuming read sees an actual affirmed producer, not a
materialized replacement proof, and the original code/lens stays owned. -/
theorem Loan.returns {R : Root} {k : Nat} {C : Frame} {a : E}
    (x : Loan R k C a) (o : StockLazyRun.Realization R k) :
    StockReadyAll.signedView (x.eager o) =
      ⟨.neg x.base,x.inDegree,x.into,
        .core (.affirm (.castP (StockReadyAll.reverseZig x.out)
          (.family x.original.family.roof x.original.family.matrix
            (x.original.family.code.eager o) x.original.old)))⟩ := rfl

/-- Actual v2 receiver code and exact old ordered Ready Env, plus the
one newly introduced negative slot. No whole-family material input. -/
structure Entered (R : Root) (k : Nat) (C : Frame) where
  F : Frame
  a : E
  role : Role
  receive : SourceTree k (⟨role,neg a⟩::F)
  old : Env k C F
  packet : Loan R k C a

def Entered.realized {R : Root} {k : Nat} {C : Frame}
    (e : Entered R k C) (o : StockLazyRun.Realization R k) : Env k C (⟨e.role,neg e.a⟩::e.F) :=
  .cons (e.packet.eager o) e.old

def Entered.eager {R : Root} {k : Nat} {C : Frame}
    (e : Entered R k C) (o : StockLazyRun.Realization R k) : StockReadyAll.Cmd k C :=
  .exec e.receive (e.realized o)

theorem Entered.newRead {R : Root} {k : Nat} {C : Frame}
    (e : Entered R k C) (o : StockLazyRun.Realization R k) :
    (e.realized o).read (r:=e.role) (m:=neg e.a) ⟨0,rfl⟩ = e.packet.eager o := rfl

theorem Entered.oldRead {R : Root} {k : Nat} {C : Frame} {r : Role} {m : Signed}
    (e : Entered R k C) (o : StockLazyRun.Realization R k) (x : Read e.F r m) :
    (e.realized o).read (StockReadyMath.liftRead x ⟨e.role,neg e.a⟩) = e.old.read x :=
  Env.read_old e.old ⟨e.role,neg e.a⟩ (e.packet.eager o) x

def active {R : Root} {k : Nat} {C F : Frame} {site : Site} {b : E} {n : Nat}
    (x : StockLazyReadyAllR.Captured R k C F site) (z : Zig rootBeta b (.all x.s x.a) n)
    (w : Value k C (pos (.neg b))) (o : StockLazyRun.Realization R k) : StockReadyAll.Cmd k C :=
  .play w (.affirm (.castP (StockReadyAll.reverseZig z)
    (.family x.family.roof x.family.matrix (x.family.code.eager o) x.old))) (.nil (E.neg b))

abbrev Witness {R : Root} {k : Nat} {C F : Frame} {site : Site} {b : E} {n : Nat}
    (x : StockLazyReadyAllR.Captured R k C F site) (z : Zig rootBeta b (.all x.s x.a) n)
    (w : Value k C (pos (.neg b))) :=
  {e : Entered R k C // ∀ o : StockLazyRun.Realization R k,
    StockReadyAll.step (active x z w o) = .go (e.eager o)}

/-- After the actual NegOut Go, expose one more precise receiver Go
only if the actual positive signedView is a suspend. No caller shape
is inferred from syntax/type equality. The callback remains symbolic. -/
def enter {R : Root} {k : Nat} {C F : Frame} {site : Site} {b : E} {n : Nat}
    (x : StockLazyReadyAllR.Captured R k C F site) (z : Zig rootBeta b (.all x.s x.a) n)
    (w : Value k C (pos (.neg b))) : Option (Witness x z w) := by
  let d := StockReadyAll.signedView w
  exact match h : d.head with
  | .suspend K old => by
    let e : Entered R k C := ⟨_,d.base,_,K,old,
      ⟨F,site,x,b,n,z,_,StockReadyAll.reverseZig (StockReadyAll.appendZig
        (StockReadyAll.appendZig d.path (.nil (E.neg b))) (.nil (E.neg b)))⟩⟩
    refine some ⟨e,?_⟩
    intro o
    change StockReadyAll.heads d.head
      (.core (.affirm (.castP (StockReadyAll.reverseZig z)
        (.family x.family.roof x.family.matrix (x.family.code.eager o) x.old))))
      (StockReadyAll.appendZig (StockReadyAll.appendZig d.path (.nil (E.neg b))) (.nil (E.neg b))) = _
    rw [h]
    rfl
  | _ => none

/-- Count local edges, not ordinal/runtime supplier cost. Original NegOut
has paid its own event before enter; this constructor installs only the
single actual receiver Go and retires nothing in the old family. -/
def receiverDebt : Nat := 1

theorem receiverAmbient {R : Root} {k : Nat} {C F : Frame} {site : Site} {b : E} {n : Nat}
    {x : StockLazyReadyAllR.Captured R k C F site} {z : Zig rootBeta b (.all x.s x.a) n}
    {w : Value k C (pos (.neg b))} (p : Witness x z w) (old : badRoof (bracket C) = true) :
    ∀ o : StockLazyRun.Realization R k,
      StockReadyAll.step (active x z w o) = .go (p.1.eager o) ∧ badRoof (bracket C) = true :=
  fun o => ⟨p.2 o,old⟩


#print axioms Loan.returns
#print axioms enter
#print axioms receiverAmbient
end StockLazyNegativeLoan
