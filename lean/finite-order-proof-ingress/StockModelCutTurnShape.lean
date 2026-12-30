import StockModelCutFirstCall

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutTurnShape
open Bridge Code
open StockSponsor.Static (join)
open StockSponsor.Static.Rules (caseCut)
open StockModelStaticJoin (leftPC first_calls)

variable {M : Type} [Ops M] [Model M]

def ask : PR 1 :=
  chooseZero (Code.left (.proj 0)) (pair (constant 0) (Code.right (.proj 0)))
    (pair (Code.left (.proj 0)) (constant 0))
def pureSend : PR 1 := pair (constant 0) (Code.left (.proj 0))

set_option maxHeartbeats 2000000 in
theorem shape : ∃ l m r z : PR 1,
    caseCut.box.turn = join (join ask l pureSend) m (join (join ask r pureSend) z pureSend) := by
  exact ⟨_,_,_,_,rfl⟩

theorem ask_pends (x y : M) : at1 ask (pairN (S x) y) = pairN (S x) Z := by
  let v := push (pairN (S x) y) Fin.elim0
  have v0 : v 0 = pairN (S x) y := rfl
  have z0 : eval (Aperture.Code.constant 0) v = Z := Equations.zero _
  change eval ask v = _
  unfold ask Code.left Code.right
  simp only [chooseE,oneE,pairE,Equations.proj,v0,fE,gE,z0]
  change _ = _
  rw [fstPair,sndPair,condS]

theorem actual_first (A L R ctx roof : M) :
    let w := StockModelOriginalCutSelect.key A L R ctx roof
    let child := pairN L (pairN ctx roof)
    at1 caseCut.box.turn (pairN (at1 caseCut.box.entry w) Z) =
      pairN (S child) (leftPC w (leftPC w Z)) := by
  dsimp only
  obtain ⟨l,m,r,z,e⟩ := shape
  rw [StockModelCutFirstCall.entry,e]
  exact first_calls _ _ _ _ _ _ _ _ (first_calls _ _ _ _ _ _ _ _ (ask_pends _ _))

#print axioms shape
#print axioms actual_first
end Aperture.PRA.StockModelCutTurnShape
