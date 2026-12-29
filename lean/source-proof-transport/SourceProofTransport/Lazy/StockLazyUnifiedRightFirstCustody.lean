import SourceProofTransport.Lazy.StockLazyUnifiedScopedSourceCredit

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle View)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta)
open StockReadyAll (appendZig reverseZig)

/-- Real generalized handoff: this is precisely the negative cell read
and deframed at the actual case, with its entire beta witness. -/
def receivedNeg {R : Root} {k : Nat} {C : Frame} {a b : E} {p : Nat}
    (q : Cell (Code R k) k C (neg b)) (z : Zig rootBeta a b p) :
    Cell (Code R k) k C (neg a) :=
  let v := signedView q
  .castN (reverseZig (appendZig (appendZig (.nil a) z) (reverseZig v.path))) v.head.value

theorem actual_handed_closure {R : Root} {k : Nat} {C F : Frame} {a b : E} {l : Role} {n : Nat}
    (hk : 1 < k) (p : Code R k (⟨l,neg a⟩::F)) (g : Env (Code R k) k C F)
    (q : Cell (Code R k) k C (neg b)) (z : Zig rootBeta a b n) :
    next hk (.play (.clos p g) q z) =
      .act (.go (.exec p (.cons (receivedNeg q z) g))) := rfl

/-- Source-level Cut with the exact chosen shell, not an arbitrary
standalone later invocation. No left work is paid merely at launch. -/
theorem original_cut_custody {R : Root} {k : Nat} {C F : Frame}
    {a : E} {l r : Role} (hk : 1 < k) (p : Handle R k F)
    (L : View R k (⟨l,neg a⟩::F)) (T : View R k (⟨r,pos a⟩::F))
    (g : Env (Code R k) k C F) (hf : a.kind k [] = some .fm)
    (compiled : originalHead hk p = .rule (.cut a l r hf (.view L) (.view T))) :
    let actual : Cell (Code R k) k C (pos a) := .clos (.view L) g
    next hk (.exec (.authored p) g) = .act (.go (.exec (.view T) (.cons actual g))) ∧
    (∀ {b n} (q : Cell (Code R k) k C (neg b)) (z : Zig rootBeta a b n),
      next hk (.play actual q z) = .act (.go (.exec (.view L) (.cons (receivedNeg q z) g)))) ∧
    origin (.view L) = some (seedOf L.h) ∧ origin (.view T) = some (seedOf T.h) := by
  refine ⟨?_,actual_handed_closure hk (.view L) g,rfl,rfl⟩
  rw [next,show revealHead hk (.authored p) = originalHead hk p from rfl,compiled]
  rfl

#print axioms actual_handed_closure
#print axioms original_cut_custody
end StockLazyUnifiedFront.ScopeCredit

