import StockSponsorPRADelayedPinShell

/-!
**Search terms** · pinned compiler | variable witness | identity plan reserve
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

namespace Pin
open Static (Rep)
open RichGentzen (E Tree Br)
open Closing (proof shut Form fixed guard_shape)
open Numeric (held)
open Aperture.Code (constant)
open StockD4CodeHeader (mkPR packed)
open PortPeel (peel)
set_option maxHeartbeats 600000

open StockIndexedUnifiedPRTableAt (three)
def build : PR 3 :=
  let c := Shell.emit (.proj 0) (.proj 1) .zero sponsor (.proj 2)
  mkPR (.proj 2) (pNode1 7 (field c 2)) (pNode1 14 c)

theorem build_ok (s a D k t : M)
    (neg : Z <ₚ at1 lenPR D ∧ valAtM Z D = sNegM (eAllM s a))
    (pos : k <ₚ at1 lenPR D ∧ valAtM k D = sPosM (eAllM s a))
    (ok : treeCheckM t (bothSigns (opened s a D) D) = O) :
    let x := fromTreeM t (bothSigns (opened s a D) D)
    let w := packet k (ePM s (brRoofM D)) x
    let c := at3 build w t D
    at2 baseOk c D = O ∧ plan c = planReserveM (familyM Z (extendM (S k) selectBodyM x)) := by
  intro x w c
  obtain ⟨g,h⟩ := good s a D k t neg pos ok
  obtain ⟨v,b⟩ := g (.proj 0 : PR 3) (.proj 1) .zero (.proj 2) (push w (push t (push D Fin.elim0)))
    (Equations.proj _ _) (Equations.proj _ _) (Equations.zero _) (Equations.proj _ _)
  unfold c at3 build
  rw [packed,pNode1E,pNode1E,fieldE,Equations.proj,plan_mk]
  exact ⟨reserve v,congrArg planReserveM (b.trans h)⟩

def pinned : PR 3 :=
  let r : PR 3 := one PortPeel.code (pair (.proj 1) .zero)
  let e := one Aperture.Code.second r
  let t := one Aperture.Code.first (one PortPeel.code (pair (one Aperture.Code.first r) .zero))
  let v := field (one Aperture.Code.first r) 3
  let x := one fromTreePR (pair t (pushPR (pNode1 17 e) (pushPR (pNode1 18 e) (.proj 2))))
  three build (pair (.proj 0) (pair v x)) t (.proj 2)

theorem pinned_val (s a D k t : M) :
    let n := brRoofM D
    let v := ePM s n
    at3 pinned k (trFreshM s a n (trAllTM s a v t)) D =
    at3 build (packet k v (fromTreeM t (bothSigns (opened s a D) D))) t D := by
  intro n v
  unfold at3 pinned
  simp only [threeE,pairE,fieldE,fE,gE,oneE,pushE,pNode1E,Equations.proj,Equations.zero]
  have h := PortPeel.fresh s a n (trAllTM s a v t)
  have q := PortPeel.allT s a v t
  unfold peel at h q
  let y := trFreshM s a n (trAllTM s a v t)
  have mid : push k (push y (push D Fin.elim0)) (1 : Fin 3) = y := rfl
  unfold y at mid
  simp only [mid]
  simp only [h,q,fstPair,sndPair]
  simp only [trAllTM,fieldM_node4_3]
  rfl

theorem pinned_ok {X : Type} {u i : X → Nat} {e : X → E} {C : X → Br}
    (d : Rep u i) (p : Rep u e) (z : Rep u C) (w s t n : M)
    (shape : at1 p.out.pr w = Numeric.guard s (ePM t n))
    (neg : Z <ₚ at1 lenPR (at1 z.out.pr w) ∧ valAtM Z (at1 z.out.pr w) = sNegM (at1 p.out.pr w))
    (pos : at1 d.out.pr w <ₚ at1 lenPR (at1 z.out.pr w) ∧
      valAtM (at1 d.out.pr w) (at1 z.out.pr w) = sPosM (at1 p.out.pr w)) :
    let tr := p.StockCanonicalSpec_identity z
    let c := at3 pinned (at1 d.out.pr w) (at1 tr.out.pr w) (at1 z.out.pr w)
    at2 baseOk c (at1 z.out.pr w) = O ∧
    plan c = planReserveM (at1 (d.Port_pin z tr).out.pr w) := by
  intro tr c
  obtain ⟨j,a,h,f,g⟩ := guard_shape s t n
  rw [shape,h] at neg pos
  obtain ⟨r,eq,ok⟩ := identity_tail j a (at1 z.out.pr w) f g
  have literal := identity_val p z w
  rw [shape,h,eq] at literal
  unfold c tr
  rw [PortPeel.pin_fresh_allT d z _ w _ _ _ _ _ literal,literal,pinned_val]
  exact build_ok j a _ _ _ neg pos ok

#print axioms pinned_ok
#print axioms build_ok
#print axioms pinned_val
end Pin
end StockSponsor.PRA.Delayed
