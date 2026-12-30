import StockSponsorPRADelayedMatrixHigh
/-!
**Search terms** · EqSubst | QF invariant | oriented equality | iterated descriptor flips | original read
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.PRA
open StockD4NominalSourceLegal (nominalScope cons_iff)
open StockModelOrderedCat (size size_cons size_zero)
open StockPairRaw (cons_eta)
open Numeric
variable {M : Type} [Ops M] [Model M]

open Aperture.Bridge (PR)
open StockIndexedSourcePRScope (formPR formStep natPR termPR testTag compareCoord)
open StockIndexedSourcePRWell (wfPR depthTest depthTestStep)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockStackGo (lit_eq)
attribute [local instance] Classical.propDecidable


open Linked (pairTerm binaryTerm atTerm)
variable {x y d s c : M → M}

theorem directed_qf (hc : Term c) (hs : Term s) (hx : Term x) (hy : Term y) (hd : Term d) :
    QF (fun z => Directed (c z) (s z) (x z) (y z) (d z)) := by
  have ho : Term (fun z => orient (d z)) := termAt (by unfold orient; pra_matrix) hd
  have hw : Term (fun z => origin (orient (d z))) := termAt (by unfold origin G; pra_matrix) ho
  refine QF.conj (qfAt (p:=fun w => w ≠ Z) (by pra_matrix) ho) (.conj (.eq (termAt ?_ ho) (pairTerm hx hy)) ?_)
  · unfold front F; pra_matrix
  unfold eqAt
  exact .eq (binaryTerm (fun a b => memM (sPosM a) b)
    (by unfold memM sPosM node1M consN pairN tri F G; pra_matrix)
    (atTerm _ (pairTerm hs (pairTerm (termAt fst_term hw) (termAt (by unfold G; pra_matrix) hw))))
    hc) (.par O)

theorem high_test : Test (High (M:=M)) := by
  have ctx : Term (fun z : M => roof (F (F z))) := by unfold roof F G; pra_matrix
  have l : Term (fun z : M => lscope (V (F (F z)))) := by unfold lscope V F G; pra_matrix
  have r : Term (fun z : M => rscope (V (F (F z)))) := by unfold rscope V F G; pra_matrix
  have ty : Term (fun z : M => G (F z)) := by unfold F G; pra_matrix
  have i : Term (G (M:=M)) := by unfold G; pra_matrix

  have n : Term (fun z : M => nums (V (F (F z)))) := by unfold nums V F G; pra_matrix
  have g : Term (fun z : M => found (slots (V (F (F z)))) (G (F z)) (G z)) := by
    unfold found seek foldrM slots V F G pairN tri; pra_matrix
  have x := name_term l (.par Z) i
  refine QF.imp (by unfold V F G; pra_matrix) (.conj (.imp (by unfold F G; pra_matrix)
    (.conj (.eq x (name_term r (.par Z) i)) (.conj ?_ (.conj (.eq ?_ x)
      (guarded_qf (.par Z) x ctx)))))
    (.imp (by unfold F G; pra_matrix) (.conj (qfAt (p:=fun w => w ≠ Z) (by pra_matrix) g)
      (directed_qf ctx ty (name_term l ty i) (name_term r ty i) ?_))))
  · unfold LTh LEq size nums V F G; pra_matrix
  · exact binaryTerm valAtM (by unfold valAtM run F G; pra_matrix) i n
  · exact termAt (a:=fun w => G (G (Aperture.PRA.P w))) (by unfold G; pra_matrix) g

#print axioms high_test
end StockSponsor.PRA.Delayed.Covariance
