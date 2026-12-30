import StockSponsorPRADelayedEigenReady

/-!
**Search terms** · eigen instructions | actual Plan equality | allR exL child return
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair)
open Aperture.PRA
open Aperture.PRA.StockWordFields (push_model tail_model)
open Aperture.PRA.StockPairRaw (cons_eta)
open StockD4CodeHeader (frame instr plan mk okPR and_eval eq_eval)
open StockD4CodeBasic (header sel f p)
open StockD4CodeSigned (vals fields sel_eval)
open StockD4CodeMux (mux chosen select)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawPaint (paintPR)
open StockIndexedUnifiedPRRawRoles (big)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]


open StockD4CodeHeader (instr_mk frame_mk plan_mk)
open StockD4CompanionInvariant (wanted previous)
open StockD4LeafInfer (tagWord firstArg)
open StockSponsor.Static.Occurrence (target inferAt)

namespace Eigen
open StockD4EigenSource
open Static (Rep)
open StockWordFields (nth)
open Numeric (guard slot bindScope held)
open Roster (bumped)
set_option maxRecDepth 1700
set_option maxHeartbeats 500000

open Aperture.Code (left right constant)
open StockModelCutRootRoutes (guards)
open StockModelCutFirstCall (src)

def tip (i : Nat) (d : Layout) : Shell := .tip (idsPR i d) (right (left src)) false

def universal := Shell.fam atR (.affirm (constant 0) (.split (constant 0) (.deny (constant 1)
  (tip 1 ⟨5,⟨0,none⟩,⟨1,some 0⟩⟩))))

def existential := Shell.deny guards (Shell.fam (constant 0) (.affirm (constant 0)
  (.split (constant 0) (tip 0 ⟨5,⟨1,some 1⟩,⟨0,none⟩⟩))))

theorem all_price : bill false = universal.bill := rfl
theorem ex_price : bill true = existential.bill := rfl

def build (ex : Bool) (s : Shell) : PR 3 :=
  let w := PR.proj 0
  let q := one inferAt.out.pr (one (key ex) w)
  let x := pair (pair q (field (.proj 1) 2)) w
  Shell.emit x (.proj 1) (.proj 2) s (one target.out.pr w)

theorem build_ok (ex : Bool) (s : Shell) (p c b l r : M) :
    let w := pairN p (pairN c b)
    let x := at1 (key ex) w
    let a := packet w (at1 inferAt.out.pr x) (plan l)
    at1 Static.planPR w = at1 s.bill a →
    s.Good a l r (at1 target.out.pr w) →
    wanted baseOk w (at3 (build ex s) w l r) := by
  intro w x a price good
  let v := push w (push l (push r Fin.elim0))
  have v0 : v 0 = w := rfl
  have v1 : v 1 = l := rfl
  have v2 : v 2 = r := rfl
  let arg : PR 3 := pair (pair (one inferAt.out.pr (one (key ex) (.proj 0)))
    (field (.proj 1) 2)) (.proj 0)
  have ar : eval arg v = a := by
    unfold arg
    rw [pairE,pairE,oneE,oneE,fieldE,Equations.proj,Equations.proj,v0,v1]
    rfl
  have result := good arg (.proj 1) (.proj 2) (one target.out.pr (.proj 0)) v ar
    (by rw [Equations.proj,v1]) (by rw [Equations.proj,v2]) (by rw [oneE,Equations.proj,v0])
  exact ⟨result.1,result.2.trans price.symm⟩

#print axioms all_price
#print axioms ex_price
#print axioms build_ok
end Eigen
end StockSponsor.PRA.Delayed
