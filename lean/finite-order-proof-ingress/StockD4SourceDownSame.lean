import StockD4SourceAsked
import StockD4InferStrict

/-! In all non-eigen original source cases, successful parent inference and
an actual ordered compiler Ask suffice for validity of the chosen child.
No ambient reroot, frame equality, or part of child validity is assumed. -/
set_option warningAsError true
set_option autoImplicit false
namespace Aperture.PRA.StockD4SourceDownSame
open Bridge Code StockSponsor.PRA
open StockD4SourceLegal (valid)
open StockModelSourceGrammar (Parsed)
open StockModelCompilerAtlas (askAt)
open StockD4InferChildEquation (childTable child_eval)
open StockIndexedSourcePRInferRoot (wholeInfer)
open StockD4LeafInfer (roh)
open StockWordFields (nth)
variable {M : Type} [Ops M] [Model M]

theorem child (p c b a x : M) (parse : Parsed .proof p)
    (nonEigen : head p ≠ lit 20 ∧ head p ≠ lit 22)
    (validParent : at1 valid (pairN p (pairN c b)) = O)
    (bit : a = Z ∨ a = O)
    (ask : at2 askAt (pairN p (pairN c b)) a = S x) :
    at1 valid x = O := by
  obtain ⟨j,k,jl,tag,own,hx,parsedChild,state⟩ :=
    StockD4SourceAsked.deck p c b a x parse nonEigen bit ask
  have parent := (StockD4SourceLegal.actual p c b).mp validParent
  have demanded := StockD4InferStrict.demanded p c b a j jl tag parse bit
    (fun e => by have no := own.symm.trans e; cases no) parent.2.1
  rw [child_eval,state,condS,predS,fstPair,sndPair] at demanded
  rw [hx]
  apply (StockD4SourceLegal.actual _ _ _).mpr
  refine ⟨parsedChild,?_,parent.2.2⟩
  rw [StockModelCutRootSequent.infer_model]
  exact demanded

theorem local_down (w x a : M) (parsed : Parsed .proof (F w))
    (nonEigen : head (F w) ≠ lit 20 ∧ head (F w) ≠ lit 22)
    (parent : at1 valid w = O) (bit : a = Z ∨ a = O)
    (ask : at2 askAt w a = S x) : at1 valid x = O := by
  let p := F w
  let c := F (G w)
  let b := G (G w)
  have eq : pairN p (pairN c b) = w := by
    unfold p c b
    rw [StockPairRaw.pair_eta,StockPairRaw.pair_eta]
  exact child p c b a x parsed nonEigen (eq.symm ▸ parent) bit (eq.symm ▸ ask)

#print axioms child
#print axioms local_down
end Aperture.PRA.StockD4SourceDownSame
