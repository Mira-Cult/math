import StockSponsorPRADelayedStructuralRows

/-!
**Search terms** · source weakening and contraction | exact delayed assembly | recovered plan selector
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

open StockModelSourceGrammar (Parsed cannot_zero)
open StockModelCompilerArm (unarySlot)
open StockD4InferChildEquation (childTable)
open StockWordFields (nth)
open StockSponsor.Static (planPR binary)
open StockModelCutFirstCall (src)
open Aperture.Code (left right)
open StockD4CutAssemble (wrapPR wrap_eval)

def thinBuild : PR 3 :=
  let w := PR.proj 0
  let is := field (field (one planPR w) 1) 1
  wrapPR (one target.out.pr w) is (.proj 1)

theorem thin_build (w l r is : M) (D : M)
    (price : at1 planPR w = thinM is (plan l))
    (route : Routes is (at1 target.out.pr w) D) (ok : at2 baseOk l D = O) :
    wanted baseOk w (at3 thinBuild w l r) := by
  let v := push w (push l (push r Fin.elim0))
  have v0 : v 0 = w := rfl
  have v1 : v 1 = l := rfl
  change wanted baseOk w (eval thinBuild v)
  unfold thinBuild
  rw [wrap_eval,oneE,fieldE,fieldE,oneE,Equations.proj,Equations.proj,v0,v1,price]
  have e : fieldM (fieldM (thinM is (plan l)) 1) 1 = is := by
    change fieldM (fieldM (node1M 7 (node2M 11 is (plan l))) 1) 1 = _
    rw [fieldM_node1_1,fieldM_node2_1]
  rw [e]
  exact ⟨thin_here _ _ _ _ route ok,(plan_mk ..).trans price.symm⟩

theorem bill_value (j : Nat) (s : Bool) (q v w : M) :
    let r := pairN (pairN q v) w
    at1 (structBill j s) r = thinM (at1 (routePR j s) r) v := by
  intro r
  let a := push r Fin.elim0
  have e : a 0 = pairN (pairN q v) w := rfl
  change eval (structBill j s) a = _
  unfold structBill right left src
  rw [pNode1E,pNode2E,oneE,oneE,Equations.proj,e,gE,StockModelEmptyGuardRoster.first_m,
    fstPair,sndPair]
  rfl

theorem structuralRow (j : Nat) (s : Bool) (h : j < 2) (p c b l r : M)
    (parse : Parsed .proof p) (tag : Aperture.PRA.head p = lit (2 + 2*j + s.toNat))
    (live : at1 inferAt.out.pr (pairN p (pairN c b)) ≠ Z)
    (prev : previous baseOk (pairN p (pairN c b)) Z l) :
    let w := pairN p (pairN c b)
    wanted baseOk w (at3 thinBuild w l r) := by
  intro w
  let k := 2 + 2*j + s.toNat
  have bound : k < 19 := by unfold k; cases s <;> simp [Bool.toNat] <;> omega
  have nz : p ≠ Z := fun e => cannot_zero (e ▸ parse)
  obtain ⟨child,inf,price⟩ := unary k (structBill j s) (struct_bytes j s (by omega))
    (by omega) p c b l parse tag prev
  rw [bill_value] at price
  have tr := StockD4InferChildEquation.source p c b parse
  rw [StockD4InferStrict.plainShape p c _ _ k tag nz bound,inf] at tr
  rw [tr] at live
  have shape := structural_infer p c _ _ j s h tag nz live
  rw [← tr] at shape
  exact thin_build _ _ _ _ _ price
    (structural_routes p (nth p (unarySlot k)) c b (plan l) s j h shape) child.1

#print axioms thin_build
#print axioms structuralRow
end StockSponsor.PRA.Delayed
