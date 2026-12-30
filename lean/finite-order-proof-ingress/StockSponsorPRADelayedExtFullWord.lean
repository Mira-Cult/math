import StockSponsorPRADelayedExtHeadRun
import StockSponsorPRADelayedExtMakeInput
import StockSponsorPRADelayedExtDiagonalInput
import StockSponsorPRADelayedExtBoundPR

/-! Source-only: exact shape of the historical make1 tree in an arbitrary
PRA model. The dependent diagonal child is the same actual recursive
program word with the actual ordered Ext roof, not a fresh proof term.
This identifies bytes and budget, not the checker's success. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.ExtFullWord
open Aperture.PRA
open StockSponsor.Static (Rep tick period)
open StockSponsor.Static.Relate (clauses)
open StockSponsor.PRA.RelateCodeModel (rawAsk)
open StockSponsor.PRA.Delayed.ReadLinear (askLimit)
open RichGentzen (Br E)
open Z3Source (SortTy)
open ExtShell (shell afterX afterY rightFM arrM)
open ExtDiagonalInput (actualSolve)
open ExtBoundPR (rep_bound)
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {l : X → List (SortTy × E)} {t : X → SortTy} {C : X → Br}

def actualChild (s yy gx gy dg eq C : M) : M :=
  let D := afterX s yy gx C
  let x := ePM s (brRoofM C)
  let y := ePM s (brRoofM D)
  let d := node2M 4 x y
  let F := rightFM dg eq (afterY gy dg eq D)
  let k := rawAsk s Z (pairN d (pairN Z F))
  G (run (tick clauses.entry clauses.turn) (at1 (period clauses.bound) (S (askLimit s d)))
    (launchM clauses.entry k Z))

set_option maxHeartbeats 28000 in
theorem exactCompiled (scope : Rep u l) (elem : Rep u t) (roof : Rep u C) (z : M) :
    let s := S (at1 elem.out.pr z)
    let F := at1 roof.out.pr z
    ∃ rawX yy gx gy dg eq,
      at1 (StockSponsor.Static.Rep.Provider_ext scope elem roof).out.pr z =
        shell s rawX yy gx gy dg eq F (actualChild s yy gx gy dg eq F) := by
  dsimp only
  rw [← StockSponsor.Static.ExtStencil.samePR]
  unfold StockSponsor.Static.ExtStencil.emit
  simp only [ExtWire.fresh,ExtWire.impF,ExtWire.level,ExtWire.sortSet,rep_bound,ExtWire.rightF,
    ExtWire.arr,Rep_E_all_M,Rep_E_p_M,Rep_Signed_neg_M,Rep_cons_M,actualSolve]
  let s := elem.sortSet
  let j := s.level
  let raw := ((scope.Scope_bind s).Scope_bind s).Scope_expression elem.StockBucketTheoryKits_extCore
  let guard := s.E_guard (Rep.K 0).E_slot
  let rawY := guard.E_arr raw
  let x := j.E_p roof.RichGentzen_bound
  let yy := x.E_plug (Rep.K 1) rawY
  let gx := s.E_guard x
  let v := j.E_all yy
  let D := gx.StockPALeavesSymbolicThree_rightF v ((gx.E_arr v).Signed_neg.cons roof)
  let y := j.E_p D.RichGentzen_bound
  let gy := s.E_guard y
  let dg := elem.StockSealedRelationTermSelf_diagonal x y
  let eq := s.E_equality x y
  let grade := S (at1 elem.out.pr z)
  let g := at1 guard.out.pr z
  let rawX := arrM g (eAllM grade (arrM g (at1 raw.out.pr z)))
  refine ⟨rawX,at1 yy.out.pr z,at1 gx.out.pr z,at1 gy.out.pr z,at1 dg.out.pr z,at1 eq.out.pr z,?_⟩
  unfold shell actualChild afterX afterY
  rfl

theorem make1Word (req pf : M) :
    let z := pairN req pf
    let s := S (fieldM pf 1)
    let F := G (G req)
    ∃ rawX yy gx gy dg eq,
      at1 StockSponsor.Static.Provider.make1.out.pr z =
        shell s rawX yy gx gy dg eq F (actualChild s yy gx gy dg eq F) := by
  dsimp only
  have e := exactCompiled StockSponsor.Static.ExtMakeInput.request.Scope_trace StockSponsor.Static.ExtMakeInput.elem
    StockSponsor.Static.ExtMakeInput.request.Request_target (pairN req pf)
  rw [StockSponsor.Static.ExtMakeInput.realProvider]
  rwa [StockSponsor.Static.ExtMakeInput.modelElem,StockSponsor.Static.ExtMakeInput.modelTarget] at e

#print axioms exactCompiled
#print axioms make1Word
end StockSponsor.PRA.Delayed.ExtFullWord
