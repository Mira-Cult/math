import StockSponsorPRADelayedMatrixLow
/-!
**Search terms** · induction | EqSubst | QF invariant | Matrix.low | arithmetic covariance | checked lines | weakening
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

open Linked (Keeps keeps_self)
variable {R : M → M → M → M → Prop}

open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockNatMatrixCov (Cell)
open Static (Rep)
open StockModelEmptyGuardRoster (binary_m)
variable {X : Type} {u : X → Nat} {g : X → Cell}
variable {D H C : M}

variable {v s t i a k : M}
open Anchored (mapAtM mapAt_length mapAt_lookup)

variable {x y p c b : M → M}
open Linked (pairTerm binaryTerm atTerm)

theorem support_qf {d : M → M} (hc : Term c) (hx : Term x) (hy : Term y) (hd : Term d) :
    QF (fun z => Linked.Support (c z) (x z) (y z) (d z)) :=
  .disj (.eq hx hy) (.conj (qfAt (p:=fun a => Numeric.Safe Z a)
    (by unfold Numeric.Safe wfEM closedEM; pra_matrix) hx)
    (.conj (.eq (binaryTerm lineCheckM (by unfold lineCheckM; pra_matrix) hd hc) (.par O))
      (.eq (atTerm lineEndsPR hd) (pairTerm hx hy))))

theorem basis_qf (hc : Term c) (hx : Term x) (hp : Term p) :
    QF (fun z => BasisOK (c z) (x z) (p z)) := by
  have ha : Term (fun z => F (G (p z))) := termAt (a:=fun w => F (G w)) (by unfold F G; pra_matrix) hp
  refine QF.conj (.eq (termAt fst_term hp) hx) (.conj (support_qf hc ha hx
    (termAt (a:=fun w => G (G (G w))) (by unfold G; pra_matrix) hp)) ?_)
  let z := Rep.ofInput (id : RichGentzen.E → _)
  have kn := atTerm z.E_number.out.pr ha
  unfold z at kn
  simp only [isNat_eval,Rep_ofInput_M] at kn
  exact .eq (binaryTerm (fun a b => memM (sPosM a) b)
    (by unfold memM sPosM node1M consN pairN tri F G; pra_matrix) kn hc) (.par O)

theorem cell_qf (hc : Term c) (hx : Term x) (hy : Term y) (hp : Term p) :
    QF (fun z => CellOK (c z) (x z) (y z) (p z)) := by
  have hg : Term (fun z => G (p z)) := termAt (by unfold G; pra_matrix) hp
  have hgg : Term (fun z => G (G (p z))) := termAt (by unfold G; pra_matrix) hg
  exact .conj (basis_qf hc hx (termAt fst_term hp))
    (.conj (basis_qf hc hy (termAt fst_term hg))
      (.conj (.eq (binaryTerm lineCheckM (by unfold lineCheckM F G; pra_matrix) hgg hc) (.par O))
        (.eq (atTerm lineEndsPR hgg) (pairTerm hx hy))))

theorem name_term (hx : Term x) (hy : Term y) (hb : Term b) :
    Term (fun z => readName (x z) (y z) (b z)) := by
  let z := Rep.ofInput (id : Static.Scope × Z3Source.SortTy × Nat → _)
  have h := atTerm (z.first.Scope_names z.second.first z.second.second).out.pr
    (pairTerm hx (pairTerm hy hb))
  unfold z at h
  simp only [read_eval,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair] at h
  exact h

theorem guarded_qf (hx : Term x) (hy : Term y) (hc : Term c) :
    QF (fun z => memM (sPosM (Numeric.guard (x z) (y z))) (c z) = O) :=
  .eq (binaryTerm (fun a b => memM (sPosM a) b)
    (by unfold memM sPosM node1M consN pairN tri F G; pra_matrix) (guard_term hx hy) hc) (.par O)

theorem low_test : Test (Low (M:=M)) := by
  have ctx : Term (fun z : M => roof (F (F z))) := by unfold roof F G; pra_matrix
  have l : Term (fun z : M => lscope (V (F (F z)))) := by unfold lscope V F G; pra_matrix
  have r : Term (fun z : M => rscope (V (F (F z)))) := by unfold rscope V F G; pra_matrix
  have ty : Term (fun z : M => G (F z)) := by unfold F G; pra_matrix
  have i : Term (G (M:=M)) := by unfold G; pra_matrix
  refine QF.imp (by unfold V F G; pra_matrix) (.conj (.imp (by unfold F G; pra_matrix)
    (.conj ?_ (cell_qf ctx (name_term l (.par Z) i) (name_term r (.par Z) i) ?_)))
    (.imp (by unfold F G; pra_matrix) (.conj (.eq (name_term l ty i) (name_term r ty i))
      (guarded_qf ty (name_term l ty i) ctx))))
  · unfold LTh LEq size cells V F G; pra_matrix
  · unfold valAtM run cells V F G; pra_matrix

#print axioms low_test
end StockSponsor.PRA.Delayed.Covariance
