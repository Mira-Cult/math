import StockModelCutTurnShape

/-! Exact raw route between the two actual original Cut requests. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutSecondCall
open Bridge Code
open StockSponsor.Static (join)
open StockSponsor.Static.Rules (caseCut)
open StockModelCutFirstCall (src sceneRaw argLeftRaw)
open StockModelCutTurnShape (ask pureSend)
open StockModelStaticJoin (leftPC rightPC first_done first_calls second_calls)
open StockModelOriginalCutSelect (key)
variable {M : Type} [Ops M] [Model M]

def argRightRaw : PR 1 :=
  one (pair (StockIndexedUnifiedPRArithmetic.field (one (one first src) src) 3)
    (pair (one first (one sceneRaw src)) (one first (one Code.second (one sceneRaw src))))) src

def responseRaw (which : PR 1) : PR 1 :=
  pair (one StockSponsor.Static.Occurrence.inferAt.out.pr (one which (one first src))) (one Code.second src)

def rightWarmRaw : PR 1 :=
  pair (constant 0) (pair src (inc argRightRaw))

def rightLaunchRaw : PR 1 :=
  pair (constant 0) (pair src (one rightWarmRaw (one first src)))

set_option maxHeartbeats 2000000 in
theorem shape : ∃ finish : PR 1,
    caseCut.box.turn = join (join ask (responseRaw argLeftRaw) pureSend) rightLaunchRaw
      (join (join ask (responseRaw argRightRaw) pureSend) finish pureSend) := by
  exact ⟨_,rfl⟩

private theorem pair1 (x y : PR 1) (w : M) :
    at1 (pair x y) w = pairN (at1 x w) (at1 y w) := by
  unfold at1
  rw [pairE]
private theorem inc1 (x : PR 1) (w : M) : at1 (inc x) w = S (at1 x w) := by
  unfold at1
  rw [incE]
private theorem comp1 (p x : PR 1) (w : M) : at1 (one p x) w = at1 p (at1 x w) := by
  unfold at1
  rw [oneE]
  rfl
private theorem field1 (x : PR 1) (i : Nat) (w : M) :
    at1 (StockIndexedUnifiedPRArithmetic.field x i) w = StockWordFields.nth (at1 x w) i := by
  unfold at1
  rw [StockWordFields.field_model]
private theorem proj1 (w : M) : at1 (.proj 0) w = w := by
  unfold at1
  rw [Equations.proj]
  rfl
private theorem const0 (w : M) : at1 (constant 0) w = Z := Equations.zero _

theorem right_key (A L R ctx roof : M) :
    at1 argRightRaw (key A L R ctx roof) = pairN R (pairN ctx roof) := by
  let w := key A L R ctx roof
  have src_ : StockWordFields.nth (F w) 3 = R := by
    change StockWordFields.nth (F (key A L R ctx roof)) 3 = R
    rw [key,fstPair]
    simp [StockModelCutSource.cutWord,StockModelSourceGrammar.vec,StockWordFields.nth,
      StockWordFields.tailN,tailCons,headCons]
  have env : G w = pairN ctx roof := by
    change G (key A L R ctx roof) = _
    rw [key,sndPair]
  have first : F (G w) = ctx := by rw [env,fstPair]
  have rest : G (G w) = roof := by rw [env,sndPair]
  change at1 argRightRaw w = _
  simp only [argRightRaw,sceneRaw,src,comp1,pair1,field1,proj1,fE,gE,fstPair,sndPair,src_,first,rest]

theorem secondEntry (w val : M) :
    at1 rightLaunchRaw (pairN w val) =
      leftPC (pairN w val) (leftPC w (S (at1 argRightRaw w))) := by
  simp only [rightLaunchRaw,rightWarmRaw,src,comp1,pair1,inc1,proj1,const0,fE,fstPair,leftPC]

theorem ask_return (reply : M) : at1 ask (pairN Z reply) = pairN Z reply := by
  let v := push (pairN (Z : M) reply) Fin.elim0
  have v0 : v 0 = pairN Z reply := rfl
  have z0 : eval (constant 0) v = Z := Equations.zero _
  change eval ask v = _
  unfold ask Code.left Code.right
  simp only [chooseE,oneE,pairE,Equations.proj,v0,fE,gE,z0,fstPair,sndPair,condZ]

theorem pure_return (i reply : M) : at1 pureSend (pairN i reply) = pairN Z i := by
  simp only [pureSend,pair1,const0,comp1,fE,proj1,fstPair,Code.left]

theorem mapped_return (mapper : PR 1) (w reply : M) :
    at1 (join ask mapper pureSend) (pairN (leftPC w Z) reply) =
      pairN Z (at1 mapper (pairN w reply)) := by
  rw [first_done _ _ _ _ _ _ _ (ask_return _),StockModelStaticJoin.second_done _ _ _ _ _ _
    (pure_return _ _)]

theorem actual_second (A L R ctx roof leftReply : M) :
    let w := key A L R ctx roof
    let doneL := at1 (responseRaw argLeftRaw) (pairN w leftReply)
    at1 caseCut.box.turn (pairN (leftPC w (leftPC w Z)) leftReply) =
      pairN (S (pairN R (pairN ctx roof))) (rightPC (leftPC (pairN w doneL) (leftPC w Z))) := by
  dsimp only
  obtain ⟨finish,turn⟩ := shape
  rw [turn,first_done _ _ _ _ _ _ _ (mapped_return _ _ _),secondEntry,right_key]
  exact second_calls _ _ _ _ _ _ _ (first_calls _ _ _ _ _ _ _ _ (first_calls _ _ _ _ _ _ _ _
    (StockModelCutTurnShape.ask_pends _ _)))

#print axioms shape
#print axioms actual_second
end Aperture.PRA.StockModelCutSecondCall
