import SourceProofTransport.Sponsor.StockSponsorRoster
import StockPRAStockFields
import StockPRARawAppend

/-! Model equations for the historical source range/reverse on the
exact zero-, one-, and two-entry arrays used by a singleton Cut roof. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelStaticList2
open Bridge Code
open StockSponsor.Graph.Numeric (scan rev)
open StockSponsor.Static (down)
variable {M : Type} [Ops M] [Model M]

def twoSlots : M := consN Z (consN O Z)

theorem scan_idle (acc : M) : at1 scan (pairN Z acc) = pairN Z acc := by
  let v := push (pairN (Z : M) acc) Fin.elim0
  have v0 : v 0 = pairN Z acc := rfl
  change eval scan v = _
  unfold scan Code.left
  rw [chooseE,oneE,Equations.proj,fE,v0,fstPair,condZ]

theorem scan_step (a w acc : M) :
    at1 scan (pairN (consN a w) acc) = pairN w (consN a acc) := by
  let v := push (pairN (consN a w) acc) Fin.elim0
  have v0 : v 0 = pairN (consN a w) acc := rfl
  change eval scan v = _
  unfold scan Code.left Code.right
  simp only [chooseE,oneE,pairE,headE,tailE,incE,Equations.proj,v0,fE,gE,fstPair,sndPair,headCons,tailCons]
  rw [condNZ (show consN a w ≠ Z from Equations.nz _)]
  rfl

theorem rev_exact (w z : M) : at2 rev w z = G (run scan w (pairN w z)) := by
  let v := push w (push z Fin.elim0)
  have v0 : v 0 = w := rfl
  have v1 : v 1 = z := rfl
  change eval rev v = _
  unfold rev
  simp only [oneE,twoE,pairE,Equations.proj,v0,v1,gE]
  rfl

theorem rev_nil (z : M) : at2 rev Z z = z := by
  rw [rev_exact,runZ,sndPair]

theorem rev_two (a b z : M) : at2 rev (consN a (consN b Z)) z = consN b (consN a z) := by
  let w := consN a (consN b Z)
  let n : M := S (S Z)
  have arrives : run scan n (pairN w z) = pairN Z (consN b (consN a z)) := by
    unfold n w
    rw [runS,runS,runZ,scan_step,scan_step]
  have b0 : S Z ≤ₚ consN b Z := consGrows _ _
  have h : n ≤ₚ w := leTrans (leSucc b0) (consGrows _ _)
  rw [rev_exact,Aperture.PRA.pad arrives (scan_idle _) h,sndPair]

theorem down_zero : at1 down (Z : M) = Z := by
  unfold at1 down
  rw [Equations.recZ,Equations.zero]

theorem down_succ (w : M) : at1 down (S w) = consN w (at1 down w) := by
  unfold at1 down
  rw [Equations.recS,incE,pairE,Equations.proj,Equations.proj]
  rfl

theorem range_two : at2 rev (at1 down (S (S Z) : M)) Z = twoSlots := by
  rw [down_succ,down_succ,down_zero,rev_two]
  rfl

theorem range_zero : at2 rev (at1 down (Z : M)) Z = Z := by
  rw [down_zero,rev_nil]

#print axioms range_two
#print axioms range_zero
end Aperture.PRA.StockModelStaticList2
