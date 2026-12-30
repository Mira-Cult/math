import StockSponsorPRADelayedExtWire
import StockSponsorPRADelayedExtStencil

/-! Scope: first outer Fresh word, with formula/child payloads kept opaque.
There is no simplifier invocation on the full historical Ext expression. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.ExtHeadRun
open Aperture.PRA
open StockSponsor.Static (Rep)
open RichGentzen (E Br Tree)
open Z3Source (SortTy)
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {l : X → List (SortTy × E)} {t : X → SortTy}
variable {C : X → Br} {A : X → E} {P : X → Tree}

private theorem outer (elem : Rep u t) (roof : Rep u C) (a : Rep u A)
    (p : Rep u P) (z : M) :
    at1 (elem.sortSet.level.Tree_fresh a roof.RichGentzen_bound p).out.pr z =
      trFreshM (S (at1 elem.out.pr z)) (at1 a.out.pr z)
        (at1 roof.RichGentzen_bound.out.pr z) (at1 p.out.pr z) := by
  rw [ExtWire.fresh, ExtWire.level, ExtWire.sortSet]

set_option maxHeartbeats 18000 in
theorem compiledWord (scope : Rep u l) (elem : Rep u t) (roof : Rep u C) (z : M) :
    ∃ a p, at1 (StockSponsor.Static.Rep.Provider_ext scope elem roof).out.pr z =
      trFreshM (S (at1 elem.out.pr z)) a (at1 roof.RichGentzen_bound.out.pr z) p := by
  rw [← StockSponsor.Static.ExtStencil.samePR]
  unfold StockSponsor.Static.ExtStencil.emit
  exact ⟨_, _, outer elem roof _ _ z⟩

#print axioms compiledWord
end StockSponsor.PRA.Delayed.ExtHeadRun
