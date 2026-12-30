import StockModelCutFinish
import StockPRAStackScore

/-! The exact final historical Cut Plan emitter: actual numerical
rotation outputs remain explicit until the source widths are known. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutBillShape
open Bridge Code
open StockSponsor.Static (Rep)
open StockSponsor.Static.Rules (At Return mkCut)
open StockModelCutFirstCall (src)
open StockModelCutFinish (billRaw)
open StockStackScore (node1 node1_model withOne withTwo node2_model)
open StockIndexedUnifiedPRPaintThin (node2)
variable {M : Type} [Ops M] [Model M]

def lroute : PR 1 :=
  let t := (At.scenePR (shape:=mkCut)).param (Return × Return)
  let g := t.first.Paths_left0
  let p := t.second.second.Seq_ant.length
  let d := t.second.second.Seq_suc.length
  ((g.sum p).rotated d).out.pr

def rroute : PR 1 :=
  let t := (At.scenePR (shape:=mkCut)).param (Return × Return)
  let g := t.first.Paths_left0
  let p := t.second.second.Seq_ant.length
  let d := t.second.second.Seq_suc.length
  (g.rotated (p.sum d)).out.pr

def lplan : PR 1 := one Code.second (one first (one first src))
def rplan : PR 1 := one Code.second (one Code.second (one first src))
def viewPlan (r b : M) : M := withOne 7 (withTwo 11 r b)

set_option maxHeartbeats 2000000 in
theorem syntax_exact :
    billRaw = node1 7 (node2 10
      (node1 3 (node1 7 (node2 11 lroute lplan))) (node1 7 (node2 11 rroute rplan))) := rfl

theorem exact (l r w : M) :
    let x := pairN (pairN l r) w
    at1 billRaw x = withOne 7 (withTwo 10
      (withOne 3 (viewPlan (at1 lroute x) (G l))) (viewPlan (at1 rroute x) (G r))) := by
  let x := pairN (pairN l r) w
  let v := push x Fin.elim0
  have v0 : v 0 = x := rfl
  have pL : eval lplan v = G l := by
    unfold lplan src
    rw [oneE,oneE,oneE,Equations.proj,v0,fE,fE,gE,fstPair,fstPair]
  have pR : eval rplan v = G r := by
    unfold rplan src
    rw [oneE,oneE,oneE,Equations.proj,v0,fE,gE,gE,fstPair,sndPair]
  change eval billRaw v = _
  rw [syntax_exact,node1_model,node2_model,node1_model,node1_model,node2_model,
    node1_model,node2_model,pL,pR]
  rfl

#print axioms syntax_exact
#print axioms exact
end Aperture.PRA.StockModelCutBillShape
