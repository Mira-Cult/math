import SourceProofTransport.Lazy.StockLazyUnifiedGuardPublish
import SourceProofTransport.Source.StockSourceGuardWalkTotal
import SourceProofTransport.Lazy.StockLazyUnifiedSafe

set_option warningAsError true

namespace StockLazyUnifiedGuardPublish
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell (Env)
open StockLazyUnifiedCommand (Cmd)
open StockLazyUnifiedSafe
open StockLazyUnifiedFront (Code Guard Mount next)

theorem Guard.well {R : Root} {k : Nat} {F : Frame} (g : Guard R k F) :
    RichGentzen.well k (bracket F) = true := by
  have proved := StockSourceGuardTotal.actualApertureWell g.aperture
  simpa only [g.live] using proved

theorem ready {R : Root} {k : Nat} {F : Frame} (hk : 1 < k) (g : Guard R k F) :
    Nonempty (GuardBody g) := selectedBody g hk (Guard.well g)

def GuardBody.resume {R : Root} {k : Nat} {C F D : Frame} {g : Guard R k F}
    (b : GuardBody g) (m : Mount k F D) (e : Env (Code R k) k C D) :
    Cmd (Code R k) k C := .exec (m.install (.ready b.body)) e

theorem exactResume {R : Root} {k : Nat} {C F D : Frame} (hk : 1 < k)
    (x : Cmd (Code R k) k C) (sx : Strong x)
    {g : Guard R k F} {m : Mount k F D} {e : Env (Code R k) k C D}
    (actual : next hk x = .guard g m e) (body : GuardBody g) :
    Strong (body.resume m e) := by
  have h := enginePreserve hk x sx
  rw [actual] at h
  exact h

#print axioms ready
#print axioms exactResume
end StockLazyUnifiedGuardPublish
