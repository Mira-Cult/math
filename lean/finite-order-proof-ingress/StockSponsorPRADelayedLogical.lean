import StockSponsorPRADelayedShell

/-!
**Search terms** · logical source rows | unary PR emitter | exact historical branch pricing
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

open StockModelCutFirstCall (src)
open StockModelCutRootRoutes (guards ant)
open StockModelCompilerArm (same unarySlot)
open StockWordFields (nth)
open StockModelSourceGrammar (Parsed)
open Aperture.Code (left right add constant)
open StockD4InferChildEquation (childTable)
open StockModelCutInferRow (input4)

set_option maxRecDepth 8000

def atR := add guards ant
def tipOne (d : Layout) : Shell := .tip (idsPR d) (right (left src)) false
def negLS := Shell.deny guards (tipOne ⟨1,⟨1,none⟩,⟨0,some 0⟩⟩)
def negRS := Shell.affirm atR (tipOne ⟨1,⟨0,some 0⟩,⟨1,none⟩⟩)
def andLS (i : Nat) := Shell.split guards (tipOne ⟨2,⟨1,some i⟩,⟨0,none⟩⟩)
def impRS := Shell.affirm atR (.split (constant 0) (.deny (constant 1)
  (tipOne ⟨4,⟨0,some 1⟩,⟨1,some 0⟩⟩)))
def orRS (i : Nat) := Shell.affirm atR (.split (constant 0) (.deny (constant i)
  (tipOne ⟨4,⟨0,none⟩,⟨1,some 0⟩⟩)))

set_option maxHeartbeats 1500000 in
theorem bytes9 : UnaryBill 9 (negLS).bill := ⟨_,rfl,rfl,rfl⟩
set_option maxHeartbeats 1500000 in
theorem bytes10 : UnaryBill 10 (negRS).bill := ⟨_,rfl,rfl,rfl⟩
set_option maxHeartbeats 1500000 in
theorem bytes12 : UnaryBill 12 (impRS).bill := ⟨_,rfl,rfl,rfl⟩
set_option maxHeartbeats 1500000 in
theorem bytes13 : UnaryBill 13 (andLS 0).bill := ⟨_,rfl,rfl,rfl⟩
set_option maxHeartbeats 1500000 in
theorem bytes14 : UnaryBill 14 (andLS 1).bill := ⟨_,rfl,rfl,rfl⟩
set_option maxHeartbeats 1500000 in
theorem bytes17 : UnaryBill 17 (orRS 0).bill := ⟨_,rfl,rfl,rfl⟩
set_option maxHeartbeats 1500000 in
theorem bytes18 : UnaryBill 18 (orRS 1).bill := ⟨_,rfl,rfl,rfl⟩

def unaryEmit (j : Nat) (s : Shell) : PR 3 :=
  let w := PR.proj 0
  let q := one inferAt.out.pr (one (same (unarySlot j)) w)
  let x := pair (pair q (field (.proj 1) 2)) w
  Shell.emit x (.proj 1) (.proj 2) s (one target.out.pr w)

theorem unary_emit (j : Nat) (s : Shell) (p c b l r : M) :
    let w := pairN p (pairN c b)
    let x := pairN (nth p (unarySlot j)) (pairN c b)
    let a := packet w (at1 inferAt.out.pr x) (plan l)
    at1 Static.planPR w = at1 s.bill a →
    s.Good a l r (at1 target.out.pr w) →
    wanted baseOk w (at3 (unaryEmit j s) w l r) := by
  intro w x a price good
  let v := push w (push l (push r Fin.elim0))
  have v0 : v 0 = w := rfl
  have v1 : v 1 = l := rfl
  have v2 : v 2 = r := rfl
  let arg : PR 3 := pair (pair (one inferAt.out.pr (one (same (unarySlot j)) (.proj 0)))
    (field (.proj 1) 2)) (.proj 0)
  have ar : eval arg v = a := by
    unfold arg
    rw [pairE,pairE,oneE,oneE,fieldE,Equations.proj,Equations.proj,v0,v1]
    unfold w; rw [StockModelCompilerArm.same_value]; rfl
  have result := good arg (.proj 1) (.proj 2) (one target.out.pr (.proj 0)) v ar
    (by rw [Equations.proj,v1]) (by rw [Equations.proj,v2]) (by rw [oneE,Equations.proj,v0])
  exact ⟨result.1,result.2.trans price.symm⟩

theorem unary_row (j : Nat) (s : Shell) (h : j < 19) (bytes : UnaryBill j s.bill)
    (localProof : ∀ p c b q l r R : M, p ≠ Z → Aperture.PRA.head p = lit j →
      let w := pairN p (pairN c b)
      let x := pairN q (pairN c b)
      let L := at1 inferAt.out.pr x
      at1 inferAt.out.pr w = eval StockIndexedSourcePRInferLocal.localPR (input4 p c L R) →
      at1 inferAt.out.pr w ≠ Z → wanted baseOk x l →
      s.Good (packet w L (plan l)) l r (at1 target.out.pr w)) :
    Row (M:=M) j (unaryEmit j s) := by
  intro p c b l r parse tag live hl _ w
  obtain ⟨ok,inf,price⟩ := unary j s.bill bytes (by omega) p c b l parse tag hl
  have nz : p ≠ Z := fun e => StockModelSourceGrammar.cannot_zero (e ▸ parse)
  have tr := StockD4InferChildEquation.source p c b parse
  rw [StockD4InferStrict.plainShape p c _ _ j tag nz h,inf] at tr
  exact unary_emit j s p c b l r price (localProof p c b _ l r _ nz tag tr live ok)

#print axioms unary_row
end StockSponsor.PRA.Delayed
