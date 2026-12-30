import StockModelStaticQuota
import StockModelCompilerChild
import StockModelCutFinish

/-! Compositional actual Cut compiler induction: completed lower rows
at the exact same context and nominal scope yield a completed parent
row. Each lower row is rerun only to its first return in the real saved
continuation, and the historical parent quota is proved sufficient. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutCompilerInduction
open Bridge Code
open StockSponsor.Static (tick planPR)
open StockModelOriginalCompiler (network quota)
open StockModelCompilerChild (fetched firstReturn prog seed)
open StockModelCutSource (cutWord cut_fields)
open StockModelSourceGrammar (Parsed)
open StockModelOriginalCutSelect (key)
open StockModelStaticDispatch (label)
open StockModelStaticJoin (leftPC rightPC)
open StockModelCutFirstCall (argLeftRaw)
open StockModelCutSecondCall (argRightRaw responseRaw)
open StockModelCutFinish (billRaw)
variable {M : Type} [Ops M] [Model M]

def replyPacket (w l r : M) : M :=
  pairN (pairN (at1 (responseRaw argLeftRaw) (pairN w l))
    (at1 (responseRaw argRightRaw) (pairN w r))) w

theorem uses_two : 2 ≤ network.bound := by decide

theorem exact (A L R ctx roof : M) (parsed : Parsed .proof (cutWord A L R))
    (hl : F (fetched (pairN L (pairN ctx roof))) = Z)
    (hr : F (fetched (pairN R (pairN ctx roof))) = Z) :
    let w := key A L R ctx roof
    let l := pairN L (pairN ctx roof)
    let r := pairN R (pairN ctx roof)
    fetched w = pairN Z (at1 billRaw (replyPacket w (at1 planPR l) (at1 planPR r))) := by
  let w := key A L R ctx roof
  let l := pairN L (pairN ctx roof)
  let r := pairN R (pairN ctx roof)
  let lP := at1 planPR l
  let rP := at1 planPR r
  let L0 := leftPC w (leftPC w Z)
  let LV := at1 (responseRaw argLeftRaw) (pairN w lP)
  let R0 := rightPC (leftPC (pairN w LV) (leftPC w Z))
  let ls := label 8 L0
  let rs := label 8 R0
  let result := at1 billRaw (replyPacket w lP rP)
  have first : at1 network.turn (pairN (at1 network.entry w) Z) = pairN (S l) ls := by
    rw [StockModelOriginalCutSelect.entry]
    exact StockModelOriginalCutSelect.call _ _ _ _ (StockModelCutTurnShape.actual_first A L R ctx roof)
  have second : at1 network.turn (pairN ls lP) = pairN (S r) rs :=
    StockModelOriginalCutSelect.call _ _ _ _ (StockModelCutSecondCall.actual_second A L R ctx roof lP)
  have ret : at1 network.turn (pairN rs rP) = pairN Z result :=
    StockModelOriginalCutSelect.returned _ _ _ (StockModelCutFinish.actual_last w lP rP)
  have lchild := StockModelCompilerChild.exact l hl
  have rchild := StockModelCompilerChild.exact r hr
  have lRet := lchild.2 (consN ls Z)
  have rRet := rchild.2 (consN rs Z)
  have lr := cut_fields A L R parsed
  have room : StockModelStaticBinary.cost (firstReturn l) (firstReturn r) ≤ₚ quota w := by
    unfold quota at lchild rchild ⊢
    have ql : F l = L := fstPair _ _
    have qr : F r = R := fstPair _ _
    have qw : F w = cutWord A L R := fstPair _ _
    rw [qw]
    have le := lchild.1
    have re := rchild.1
    rw [ql] at le
    rw [qr] at re
    exact StockModelStaticQuota.two_room _ _ _ _ _ _ uses_two lr.2.2.2.1 lr.2.2.2.2 le re
  have one := StockModelStaticBinary.exact network.entry network.turn w Z l r ls rs lP rP result
    (firstReturn l) (firstReturn r) first lRet second rRet ret
  exact StockModelStaticBinary.padded _ _ _ _ _ _ one room

#print axioms uses_two
#print axioms exact
end Aperture.PRA.StockModelCutCompilerInduction
