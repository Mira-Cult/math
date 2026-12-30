import StockPRAStackTermination
import StockSponsorWithdrawPR

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockFillFrozen
open Bridge Code
open StockWordFields (field_model push_model)
open StockStackScore (node2_model work)
open StockStackTick (tick_freeze)
open StockStackTermination (positive_singleton_exact)

variable {M : Type} [Ops M] [Model M]

def start (x g : M) : M := pairN (consN (work x g) Z) Z

theorem shape (x g : M) :
    at2 StockSponsor.Number.fillPR x g =
      head (G (run StockSponsor.Number.tick (x ⊕ₚ x) (start x g))) := by
  let a := push x (push g Fin.elim0)
  have p0 : a 0 = x := rfl
  have p1 : a 1 = g := rfl
  change eval StockSponsor.Number.fillPR a = _
  unfold StockSponsor.Number.fillPR start
  simp only [field_model,oneE,twoE,pairE,push_model,node2_model,addE,Equations.proj,
    Equations.zero,p0,p1]
  rfl

theorem frozen (x g : M) (nz : x ≠ Z) :
    at1 StockSponsor.Number.tick (run StockSponsor.Number.tick (x ⊕ₚ x) (start x g)) =
      run StockSponsor.Number.tick (x ⊕ₚ x) (start x g) :=
  tick_freeze _ (positive_singleton_exact x g nz)

theorem exact_at (x g n y : M) (h : run StockSponsor.Number.tick n (start x g) = pairN Z y)
    (le : n ≤ₚ x ⊕ₚ x) :
    at2 StockSponsor.Number.fillPR x g = head y := by
  have f : at1 StockSponsor.Number.tick (pairN Z y) = pairN Z y :=
    tick_freeze _ (fstPair _ _)
  rw [shape,pad h f le,sndPair]

#print axioms shape
#print axioms frozen
#print axioms exact_at
end Aperture.PRA.StockFillFrozen
