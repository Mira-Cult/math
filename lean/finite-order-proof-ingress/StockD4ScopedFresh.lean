import StockD4FrameSort
import StockD4Fresh

/-! Qualification of the actual family aperture before raw plugging.
A malformed source matrix cannot be laundered through canonicalizing
plug: the matrix is independently checked at context [sort] and the
unchanged ambient frame at empty de Bruijn context before specialization. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4ScopedFresh
open Bridge Code StockSponsor.PRA
open StockD4FrameSort (verifyKindAt frameOk)
open StockIndexedUnifiedPRTableAt (three)
open StockIndexedUnifiedPRPaint (pushPR)
open StockD4CodeHeader (and_eval)
variable {M : Type} [Ops M] [Model M]

def freshScoped : PR 2 :=
  let sn := PR.proj 0
  let aF := PR.proj 1
  pAnd StockD4Fresh.freshOk
    (pAnd (one frameOk (one second aF))
      (three verifyKindAt (pushPR (one first sn) .zero) (inc .zero) (one first aF)))

theorem exact (s n a F : M) :
    at2 freshScoped (pairN s n) (pairN a F) = O ↔
      at2 StockD4Fresh.freshOk (pairN s n) (pairN a F) = O ∧
      at1 frameOk F = O ∧ at3 verifyKindAt (consN s Z) O a = O := by
  let v := push (pairN s n) (push (pairN a F) Fin.elim0)
  have v0 : v 0 = pairN s n := rfl
  have v1 : v 1 = pairN a F := rfl
  change eval freshScoped v = O ↔ _
  unfold freshScoped
  simp only [and_eval,StockModelInferTableAt.at_three,StockSponsor.PRA.pushE,oneE,incE,Equations.zero,
    Equations.proj,v0,v1,fE,gE,fstPair,sndPair]
  rfl

#print axioms exact
end Aperture.PRA.StockD4ScopedFresh
