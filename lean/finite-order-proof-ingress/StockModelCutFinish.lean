import StockModelCutSecondCall

/-! Exact retained second return and final binary Plan assembly input. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutFinish
open Bridge Code
open StockSponsor.Static (join Rep)
open StockSponsor.Static.Rules
open StockModelCutFirstCall (src argLeftRaw)
open StockModelCutSecondCall (argRightRaw responseRaw rightLaunchRaw mapped_return pure_return)
open StockModelCutTurnShape (ask pureSend)
open StockModelStaticJoin (rightPC leftPC first_done second_done)
variable {M : Type} [Ops M] [Model M]

def billRaw : PR 1 :=
  let t := At.scenePR (shape:=mkCut)
  let uses := Rep.item (A:=Return × Return) (At.word (shape:=mkCut))
  ((t.param (Return × Return)).Rules_cut uses.first uses.second).out.pr

def finishRaw : PR 1 := one billRaw
  (pair (pair (one (Code.right src) (Code.left src)) (Code.right src))
    (one (Code.left src) (Code.left src)))

set_option maxHeartbeats 2000000 in
theorem shape :
    caseCut.box.turn = join (join ask (responseRaw argLeftRaw) pureSend) rightLaunchRaw
      (join (join ask (responseRaw argRightRaw) pureSend) finishRaw pureSend) := rfl

private theorem comp1 (p x : PR 1) (w : M) : at1 (one p x) w = at1 p (at1 x w) := by
  unfold at1
  rw [oneE]
  rfl
private theorem pair1 (x y : PR 1) (w : M) :
    at1 (pair x y) w = pairN (at1 x w) (at1 y w) := by
  unfold at1
  rw [pairE]
private theorem proj1 (w : M) : at1 (.proj 0) w = w := by
  unfold at1
  rw [Equations.proj]
  rfl

theorem actual_last (w leftReply rightReply : M) :
    let doneL := at1 (responseRaw argLeftRaw) (pairN w leftReply)
    let doneR := at1 (responseRaw argRightRaw) (pairN w rightReply)
    at1 caseCut.box.turn
      (pairN (rightPC (leftPC (pairN w doneL) (leftPC w Z))) rightReply) =
      pairN Z (at1 billRaw (pairN (pairN doneL doneR) w)) := by
  let l := at1 (responseRaw argLeftRaw) (pairN w leftReply)
  let r := at1 (responseRaw argRightRaw) (pairN w rightReply)
  let payload := at1 finishRaw (pairN (pairN w l) r)
  let R0 := join ask (responseRaw argRightRaw) pureSend
  have e : at1 (join R0 finishRaw pureSend) (pairN (leftPC (pairN w l) (leftPC w Z)) rightReply) =
    at1 (join R0 finishRaw pureSend) (pairN (rightPC payload) Z) :=
    first_done _ _ _ _ _ _ _ (mapped_return _ _ _)
  have out : at1 (join R0 finishRaw pureSend) (pairN (rightPC payload) Z) = pairN Z payload :=
    second_done _ _ _ _ _ _ (pure_return _ _)
  have main : at1 caseCut.box.turn (pairN (rightPC (leftPC (pairN w l) (leftPC w Z))) rightReply) =
      pairN Z payload := by
    rw [shape]
    exact second_done _ _ _ _ _ _ (e.trans out)
  have emit : payload = at1 billRaw (pairN (pairN l r) w) := by
    unfold payload finishRaw Code.left Code.right src
    simp only [comp1,pair1,proj1,fE,gE,fstPair,sndPair]
  exact main.trans (congrArg (pairN Z) emit)

#print axioms shape
#print axioms actual_last
end Aperture.PRA.StockModelCutFinish
