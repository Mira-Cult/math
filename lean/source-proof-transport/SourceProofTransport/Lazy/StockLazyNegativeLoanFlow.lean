import SourceProofTransport.Lazy.StockLazyNegativeLoan

set_option warningAsError true

namespace StockLazyNegativeLoan
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockReadyMath (Zig rootBeta)
open StockReadyAll (Value Env SourceTree)

/-- The other two positive old heads also route the same negative
symbolic packet, rather than prematurely forcing its family. -/
inductive Flow (R : Root) (k : Nat) (C : Frame) where
  | receive : Entered R k C → Flow R k C
  | negation {a : E} : Loan R k C a → Value k C (neg (.neg a)) → Flow R k C
  | witness {s : Nat} {a : E} (t : E) :
      t.kind k [] = some (.obj s) → Value k C (pos (.all s a)) →
      Loan R k C (E.plug t 0 a) → Flow R k C

def Flow.eager {R : Root} {k : Nat} {C : Frame} (o : StockLazyRun.Realization R k) :
    Flow R k C → StockReadyAll.Action k C
  | .receive r => .go (r.eager o)
  | @Flow.negation _ _ _ a t q => .go (.play (.deny (t.eager o)) q (.nil (E.neg a)))
  | @Flow.witness _ _ _ s a t ht p w =>
    .go (.play p (.request t (a:=a) ht (w.eager o)) (.nil (E.all s a)))

abbrev ExactFlow {R : Root} {k : Nat} {C F : Frame} {site : Site} {b : E} {n : Nat}
    (x : StockLazyReadyAllR.Captured R k C F site) (z : Zig rootBeta b (.all x.s x.a) n)
    (w : Value k C (pos (.neg b))) :=
  {e : Flow R k C // ∀ o : StockLazyRun.Realization R k,
    StockReadyAll.step (active x z w o) = e.eager o}

def packet {R : Root} {k : Nat} {C F : Frame} {site : Site} {b d : E} {n m : Nat}
    (x : StockLazyReadyAllR.Captured R k C F site) (z : Zig rootBeta b (.all x.s x.a) n)
    (path : Zig rootBeta d (.neg b) m) : Loan R k C d :=
  ⟨F,site,x,b,n,z,_,StockReadyAll.reverseZig (StockReadyAll.appendZig
    (StockReadyAll.appendZig path (.nil (E.neg b))) (.nil (E.neg b)))⟩


abbrev AtHead {R : Root} {k : Nat} {C F : Frame} {site : Site} {b d : E} {n m : Nat}
    (x : StockLazyReadyAllR.Captured R k C F site) (z : Zig rootBeta b (.all x.s x.a) n)
    (path : Zig rootBeta d (.neg b) m) (h : StockReadyAll.PHead k C d) :=
  {f : Flow R k C // ∀ o : StockLazyRun.Realization R k,
    StockReadyAll.heads h
      (.core (.affirm (.castP (StockReadyAll.reverseZig z)
        (.family x.family.roof x.family.matrix (x.family.code.eager o) x.old))))
      (StockReadyAll.appendZig (StockReadyAll.appendZig path (.nil (E.neg b))) (.nil (E.neg b))) = f.eager o}

def atHead {R : Root} {k : Nat} {C F : Frame} {site : Site} {b d : E} {n m : Nat}
    (x : StockLazyReadyAllR.Captured R k C F site) (z : Zig rootBeta b (.all x.s x.a) n)
    (path : Zig rootBeta d (.neg b) m) (h : StockReadyAll.PHead k C d) :
    Option (AtHead x z path h) := by
  cases h with
  | suspend K old => exact some ⟨.receive ⟨_,_,_,K,old,packet x z path⟩,fun _ => rfl⟩
  | posOut old => exact some ⟨.negation (packet x z path) old,fun _ => rfl⟩
  | specOut w typed q => exact some ⟨.witness w typed q (packet x z path),fun _ => rfl⟩
  | neutral _ | core _ => exact none

/-- Single actual callback edge; input head and casts come from one
signedView. A protected old owner can spend this edge once separately
from any later supplier call, regardless of symbolic output size. -/
def flow {R : Root} {k : Nat} {C F : Frame} {site : Site} {b : E} {n : Nat}
    (x : StockLazyReadyAllR.Captured R k C F site) (z : Zig rootBeta b (.all x.s x.a) n)
    (w : Value k C (pos (.neg b))) : Option (ExactFlow x z w) :=
  let d := StockReadyAll.signedView w
  (atHead x z d.path d.head).map fun q => ⟨q.1,fun o => q.2 o⟩

#print axioms flow
end StockLazyNegativeLoan
