import StockSponsorPRADelayedExtFullWord
import StockSponsorPRADelayedExtPrice
import StockSponsorPRADelayedExtRoof
import StockSponsorPRADelayedExtBound

/-! From the actually accepted original q24 occurrence, identify the
historical retained shell and its same price. The final implication
makes the precise remaining formula and two plug obligations explicit. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.ExtOriginal
open Aperture.PRA
open StockModelSourceGrammar (Parsed)
open StockD4OldRootSigned (FmPR)
open StockSponsor.Static.Occurrence (inferAt target)
open StockSponsor.Static.Provider (make1)
open ExtShell (shell shellOwned afterX afterY arrM rightFM)
open ExtFullWord (actualChild)
variable {M : Type} [Ops M] [Model M]

theorem sameOriginal (p c b : M) (parse : Parsed .proof p)
    (tag : Aperture.PRA.head p = lit 24)
    (live : at1 inferAt.out.pr (pairN p (pairN c b)) ≠ Z) :
    let w := pairN p (pairN c b)
    let C := at1 target.out.pr w
    let req := reqM b c C
    let s := S (fieldM p 1)
    let a := at1 FmPR (pairN (ExtRoof.selectedFormula p c) b)
    ∃ rawX yy gx gy dg eq,
      let child := actualChild s yy gx gy dg eq C
      let result := shell s rawX yy gx gy dg eq C child
      at1 make1.out.pr (pairN req p) = result ∧
      at1 StockSponsor.Static.planPR w = planReserveM (fromTreeM result C) ∧
      (a = eAllM s rawX →
        plugM (ePM s (brRoofM C)) Z rawX = arrM gx (eAllM s yy) →
        plugM (ePM s (brRoofM (afterX s yy gx C))) Z yy = arrM gy (arrM dg eq) →
        treeCheckM child (rightFM dg eq (afterY gy dg eq (afterX s yy gx C))) = O →
        treeCheckM (at1 make1.out.pr (pairN req p)) C = O) := by
  dsimp only
  have h := ExtFullWord.make1Word (reqM b c (at1 target.out.pr (pairN p (pairN c b)))) p
  dsimp only at h
  rw [reqM,sndPair,sndPair] at h
  obtain ⟨rawX,yy,gx,gy,dg,eq,emitted⟩ := h
  refine ⟨rawX,yy,gx,gy,dg,eq,emitted,?_,?_⟩
  · have price := ExtPrice.actualPrice p c b parse tag
    exact price.trans (congrArg (fun z => planReserveM (fromTreeM z _)) emitted)
  · intro ha first second diagonal
    have owns := (ExtRoof.originalPort p c b parse tag live).2.2
    rw [ha] at owns
    rw [reqM,emitted]
    exact shellOwned owns first second diagonal

#print axioms sameOriginal
end StockSponsor.PRA.Delayed.ExtOriginal
