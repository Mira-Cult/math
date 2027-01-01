import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralNNFInduction
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RuntimeRowParity
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert

theorem ntermAtCongr {m n : Nat} (ts : Fin m→PATerm) (us : Fin n→PATerm) (v : NTerm)
    (h : ∀ i∈v.free,termAt ts i=termAt us i) : ntermAt ts v=ntermAt us v := by
  cases v <;> simp_all [NTerm.free,ntermAt]

theorem nnfEnvCongr {T : L2Form→Prop} (p : PR 2) (op : PR 3) (f : Formula) :
    ∀ {m n : Nat} (ts : Fin m→PATerm) (us : Fin n→PATerm),
    (∀ i∈f.free,termAt ts i=termAt us i) →
    FormEquiv T (litFormula p op ts f) (litFormula p op us f) := by
  induction f with
  | arith s args b=>
    intro m n ts us h
    apply (directNNFReadback p op _ _ _).trans
    apply FormEquiv.trans _ (directNNFReadback p op _ _ _).symm
    simp only [directNNF]
    have he : (fun i : Fin args.length=>ntermAt ts args[i.val]) =
        (fun i : Fin args.length=>ntermAt us args[i.val]) := by
      funext i
      apply ntermAtCongr
      intro j hj
      exact h j (List.mem_flatMap.mpr ⟨args[i.val],List.getElem_mem _,hj⟩)
    rw [he]
    exact FormEquiv.refl _
  | row i v b=>
    intro m n ts us h
    apply (directNNFReadback p op _ _ _).trans
    apply FormEquiv.trans _ (directNNFReadback p op _ _ _).symm
    simp only [directNNF]
    rw [ntermAtCongr ts us v h]
    exact FormEquiv.refl _
  | conj f g ih jh=>
    intro m n ts us h
    exact (ih ts us (fun i hi=>h i (List.mem_append_left _ hi))).and
      (jh ts us (fun i hi=>h i (List.mem_append_right _ hi)))
  | disj f g ih jh=>
    intro m n ts us h
    exact (ih ts us (fun i hi=>h i (List.mem_append_left _ hi))).neg.imp
      (jh ts us (fun i hi=>h i (List.mem_append_right _ hi)))
  | all f ih=>
    intro m n ts us h
    apply FormEquiv.allRel _ _ ts us
    intro v
    apply ih
    intro j hj
    cases j with
    | zero=>rfl
    | succ j=>rw [termAtConsSucc,termAtConsSucc];exact h j (mem_bindFree.mpr hj)
  | ex f ih=>
    intro m n ts us h
    apply FormEquiv.exRel _ _ ts us
    intro v
    apply ih
    intro j hj
    cases j with
    | zero=>rfl
    | succ j=>rw [termAtConsSucc,termAtConsSucc];exact h j (mem_bindFree.mpr hj)

#print axioms nnfEnvCongr
end ParameterFreeReaders.Buchholz.ID.Candidates
