import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RuntimeAtomModel
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open ParameterFreeReaders.Numeric (word mk switch tag field runtimePR evalPR retPR callPR loopPR numPR)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
theorem wordM {n : Nat} (ps : List (PR n)) (v : Fin n→M) :
    eval (word ps) v=packM (ps.map (fun p=>eval p v)) := by
  induction ps with
  | nil=>exact Equations.zero v
  | cons p ps ih=>
    simp only [word,List.map_cons,packM]
    rw [incE,pairE,ih]
    rfl
theorem mkM {n : Nat} (i : Nat) (ps : List (PR n)) (v : Fin n→M) :
    eval (mk i ps) v=consN (modelNumeral i) (packM (ps.map (fun p=>eval p v))) := by
  unfold mk
  rw [wordM,List.map_cons,packM,constantM]
theorem numeralMInj (i j : Nat) (h : (modelNumeral (M:=M) i)=modelNumeral j) : i=j := by
  induction i generalizing j with
  | zero=>cases j with
    | zero=>rfl
    | succ j=>exact False.elim (Equations.nz _ h.symm)
  | succ i ih=>cases j with
    | zero=>exact False.elim (Equations.nz _ h)
    | succ j=>exact congrArg Nat.succ (ih j (Equations.inj _ _ h))

theorem switchStepModel {n : Nat} (t : PR n) (i : Nat) (a : PR n) (ps : List (PR n)) (v : Fin n→M) :
    eval (ParameterFreeReaders.Numeric.switch t i (a::ps)) v=if eval t v=modelNumeral i then eval a v else eval (ParameterFreeReaders.Numeric.switch t (i+1) ps) v := by
  rw [ParameterFreeReaders.Numeric.switch.eq_2,eqIfE',constantM]

theorem slotPackM (ps : List M) (i : Nat) :
    slot (modelNumeral i) (packM ps)=ps[i]?.getD Z := by
  induction i generalizing ps with
  | zero=>cases ps with
    | nil=>exact slotNil _
    | cons x xs=>exact slotZ _ _
  | succ i ih=>cases ps with
    | nil=>exact slotNil _
    | cons x xs=>rw [modelNumeral,packM,slotS,ih];rfl

#print axioms mkM
#print axioms slotPackM
end ParameterFreeReaders.Buchholz.ID.Candidates
