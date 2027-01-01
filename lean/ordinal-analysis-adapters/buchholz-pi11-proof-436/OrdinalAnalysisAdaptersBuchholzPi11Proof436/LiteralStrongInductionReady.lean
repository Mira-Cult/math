import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralOrderClausePRA
import ParameterFreeReaders.BuchholzIDStrongInduction
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open _root_.ParameterFreeReaders.Buchholz.ID.ND
namespace PRAReady
variable {history : PR 2} {op : PR 3} {B : Bank} {truth : Nat→List Nat→Bool}

theorem mergeDisj (Δ : Sequent) (A D : Formula)
    (d : StandardProof B truth (D::A::Δ)) (hd : PRAReady history op d) :
    PRAReady history op (ND.mergeDisj Δ A D d) := hd

theorem closure (Δ : Sequent) (i : Nat) (t : NTerm) (hi : i<B.operators.length)
    (d : StandardProof B truth ((B.operator i).at t::Δ)) (hd : PRAReady history op d) :
    PRAReady history op (.closure Δ i t hi d) := hd

theorem least (i : Nat) (A : Formula) (t : NTerm) (hi : i<B.operators.length) :
    PRAReady history op (StandardProof.least (B:=B) (truth:=truth) i A t hi) := by
  intro a h; contradiction

theorem arithmetic (s : Nat) (args : List NTerm) (b : Bool)
    (ht : ∀ env,truth s (args.map (NTerm.eval env))=b)
    (h : ClauseProof history op [.arith s args b]) :
    PRAReady history op (.arithmetic (B:=B) s args b ht) := by
  intro a ha
  have e:a=[.arith s args b]:=by simpa [StandardProof.atomicRoster] using ha
  rw [e]
  exact h

theorem beforeFormulaPoint (F : Formula) (x y : NTerm) :
    PRAReady history op (ND.beforeFormulaPoint (B:=B) (truth:=truth) ltSymbol F x y) := by
  unfold ND.beforeFormulaPoint
  apply weaken
  apply ex
  apply castType (e:=by
    simp only [Formula.neg,Formula.at,Formula.subst,List.map_cons,List.map_nil,Formula.neg_subst]
    congr 2
    cases x <;> rfl)
  apply conj
  · exact weaken _ _ (identity _)
  · exact weaken _ _ (identity _)

theorem beforeZero (F : Formula) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) :
    PRAReady history op (ND.beforeZero (B:=B) ltSymbol F hLt) := by
  unfold ND.beforeZero
  apply all
  apply disj
  exact arithmetic _ _ _ _ (notLTZeroClausePRA history op (.var 0))

theorem beforeTransfer (F : Formula) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (x y : NTerm) :
    PRAReady history op (ND.beforeTransfer (B:=B) ltSymbol F hLt x y) := by
  unfold ND.beforeTransfer
  apply all
  apply mergeDisj
  apply castType (e:=by
    have hS : (Formula.arith ltSymbol [y,x.succ] false).rename Nat.succ =
      .arith ltSymbol [y.rename Nat.succ,(x.rename Nat.succ).succ] false := by cases x <;> cases y <;> rfl
    have hG : ((Formula.all (.disj (.arith ltSymbol [.var 0,x.rename Nat.succ] false) F)).neg).rename Nat.succ=
      (ND.beforeFormula ltSymbol F.shiftParams (x.rename Nat.succ)).neg := by
        rw [←ND.beforeFormula,Formula.neg_rename,ND.beforeFormulaRename]
        rfl
    simp only [List.map_cons,List.map_nil,hS,hG])
  apply cut
  · apply weaken
    exact atomic _ _ _ (predecessorTransferClausePRA history op (x.rename Nat.succ) (y.rename Nat.succ) (.var 0))
  · apply weaken
    apply castType (e:=by rw [Formula.shiftParams_at_var])
    exact beforeFormulaPoint _ _ _

theorem directStrongInduction (F : Formula) (Δ : Sequent)
    (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (d : StrongStep B truth ltSymbol F Δ) (t : NTerm)
    (ready : ∀ k x,PRAReady history op (d k x)) :
    PRAReady history op (ND.directStrongInduction ltSymbol F Δ hLt d t) := by
  unfold ND.directStrongInduction
  apply cut
  · apply weaken
    apply castType (e:=by rw [beforeTemplateAt])
    apply cut
    · apply cut
      · apply weaken
        apply castType (e:=by rw [beforeTemplateAt])
        exact beforeZero _ _
      · exact weaken _ _ (ind _ _)
    · apply weaken
      apply castType (e:=by simp [Formula.inductionFailure,Formula.neg,Formula.neg_neg])
      apply all
      apply mergeDisj
      apply weaken
      apply castType (e:=by rw [beforeTemplateShift])
      apply castType (e:=by rw [beforeTemplateAt])
      apply weaken
      apply all
      apply mergeDisj
      apply castType (e:=by
        have eG : (beforeTemplate ltSymbol F).neg.rename Nat.succ=
          (beforeFormula ltSymbol (shiftFamily 2 F) (.var 1)).neg := by
          rw [Formula.neg_rename]
          unfold beforeTemplate
          rw [beforeFormulaRename]
          rfl
        rw [List.map_append]
        simp only [List.map_cons,List.map_nil,eG])
      apply castType (e:=by congr 1;exact Formula.shiftParams_at_var F.shiftParams)
      apply cut
      · exact weaken _ _ (beforeTransfer _ _ _ _)
      · exact weaken _ _ (ready 2 (.var 0))
  · exact weaken _ _ (ready 0 t)

#print axioms directStrongInduction
#print axioms beforeTransfer
end PRAReady
end ParameterFreeReaders.Buchholz.ID.Candidates
