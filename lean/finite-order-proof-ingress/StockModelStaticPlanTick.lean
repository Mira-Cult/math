import SourceProofTransport.Sponsor.StockSponsorStaticMachine
import StockSponsorPRACoding
import OriginalSeedRecoder.Arithmetic.PRALoop

/-! Arbitrary-model reflection of the actual historical static compiler
stack tick; distinct from the proof-running/charged Cut command. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelStaticPlanTick
open Bridge Code
open StockSponsor.Static (tick)
variable {M : Type} [Ops M] [Model M]

def launch (entry : PR 1) (x k : M) := pairN (consN (at1 entry x) k) Z

theorem unfold_tick (entry turn : PR 1) (w : M) :
    let k := F w
    let r := at1 turn (pairN (head k) (G w))
    at1 (tick entry turn) w =
      cond k w (cond (F r)
        (pairN (tail k) (G r))
        (launch entry (P (F r)) (consN (G r) (tail k)))) := by
  let v := push w Fin.elim0
  have v0 : v 0 = w := rfl
  have cv : eval (Aperture.Code.constant 0) v = Z := Equations.zero _
  change eval (tick entry turn) v = _
  unfold tick launch Code.left Code.right Code.consCode
  simp only [chooseE,oneE,incE,headE,tailE,pairE,Equations.proj,v0,fE,gE,predE,cv]
  rfl

theorem idle (entry turn : PR 1) (answer : M) :
    at1 (tick entry turn) (pairN Z answer) = pairN Z answer := by
  rw [unfold_tick,fstPair,condZ]

theorem returned (entry turn : PR 1) (pc k y answer : M)
    (h : at1 turn (pairN pc y) = pairN Z answer) :
    at1 (tick entry turn) (pairN (consN pc k) y) = pairN k answer := by
  rw [unfold_tick,fstPair,sndPair,condNZ (show consN pc k ≠ Z from Equations.nz _),headCons,tailCons,h,fstPair,sndPair,condZ]

theorem called (entry turn : PR 1) (pc k y x resumed : M)
    (h : at1 turn (pairN pc y) = pairN (S x) resumed) :
    at1 (tick entry turn) (pairN (consN pc k) y) = launch entry x (consN resumed k) := by
  rw [unfold_tick,fstPair,sndPair,condNZ (show consN pc k ≠ Z from Equations.nz _),headCons,tailCons,h,fstPair,sndPair,condS,predS]

theorem idle_until (entry turn : PR 1) (answer n : M) :
    run (tick entry turn) n (pairN Z answer) = pairN Z answer := by
  refine Model.induction (fun i => run (tick entry turn) i (pairN Z answer) = pairN Z answer) ?_ ?_ ?_ n
  · unfold run
    pra_matrix
  · rw [runZ]
  · intro i h
    rw [runS,h,idle]

#print axioms returned
#print axioms called
#print axioms idle_until
end Aperture.PRA.StockModelStaticPlanTick
