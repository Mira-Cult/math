import OrdinalAnalysisAdaptersBuchholzPi11Proof436.PrimSourcePRA
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.PlainRosterPRA
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel Aperture.KB
open ParameterFreeReaders.Numeric (field)
open _root_.ParameterFreeReaders.Buchholz.ID.PRSource
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
theorem eqBitM {n : Nat} (p q : PR n) (v : Fin n→M) :
    eval (eqBit p q) v=if eval p v=eval q v then Aperture.PRA.O else Z := by
  unfold eqBit
  rw [eqIfE',constantM,Equations.zero]
  rfl

theorem directNumReturnM (history : PR 2) (op : PR 3) (k c : M) :
    directModel history op 21 [k,c] ↔
      c=packM [modelNumeral 1,slot (modelNumeral 1) c,k] ∧
      slot (modelNumeral 1) c=packM [modelNumeral 0,slot (modelNumeral 1) (slot (modelNumeral 1) c)] := by
  unfold directModel
  change eval (andBit
    (eqBit (argPR 2 1) (packPRList [constant 1,atPR (argPR 2 1) 1,argPR 2 0]))
    (eqBit (atPR (argPR 2 1) 1) (packPRList [constant 0,atPR (atPR (argPR 2 1) 1) 1]))) _=Aperture.PRA.O ↔ _
  unfold andBit
  rw [chooseE,eqBitM,eqBitM,Equations.zero]
  simp only [packPRListM,List.map_cons,List.map_nil,atPRM,constantM,argPRM (n:=2) _ 0 (by decide),argPRM (n:=2) _ 1 (by decide)]
  change cond (if c=packM [modelNumeral 1,slot (modelNumeral 1) c,k] then Aperture.PRA.O else Z) Z
    (if slot (modelNumeral 1) c=packM [modelNumeral 0,slot (modelNumeral 1) (slot (modelNumeral 1) c)] then Aperture.PRA.O else Z)=Aperture.PRA.O ↔ _
  by_cases h:c=packM [modelNumeral 1,slot (modelNumeral 1) c,k]
  · rw [ite_eq_left h,condNZ (show (Aperture.PRA.O:M)≠Z from Equations.nz Z)]
    constructor
    · intro he
      refine ⟨h,?_⟩
      split at he
      · assumption
      · exact False.elim (Equations.nz Z he.symm)
    · intro he
      rw [ite_eq_left he.2]
  · rw [ite_eq_right h,condZ]
    constructor
    · intro he; exact False.elim (Equations.nz Z he.symm)
    · intro he; exact False.elim (h he.1)

theorem directNumReturnPack (history : PR 2) (op : PR 3) (k d : M) :
    directModel history op 21 [k,packM [modelNumeral 1,packM [modelNumeral 0,d],k]] := by
  rw [directNumReturnM]
  simp only [slotPackM,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,true_and]

namespace PRAReady
variable {B : Bank}
theorem numeralBack (history : PR 2) (op : PR 3) (i n : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (e k : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.numeralBack history op i n hB hi e k) := by
  unfold Closure.numeralBack
  apply plainRosterOf
  · exact hc
  · apply guardedStepClauseOfModel
    intro N _ _ ν c d l hg h1 h2
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM] at h1 ⊢
    rw [numeralPackM] at h1 ⊢
    simp only [List.map_cons,List.map_nil] at h1 ⊢
    rw [directEvalM] at h1
    rw [directStepM,h1,numeralEvalRM] at h2
    rw [directRetM]
    split at h2
    · exact (Equations.inj _ _ h2).symm
    · exact False.elim (Equations.nz d h2.symm)

theorem drawBackGraph (history : PR 2) (op : PR 3) (i : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (e k : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.drawBackGraph history op i hB hi e k) := by
  unfold Closure.drawBackGraph
  apply plainRosterOf
  · exact hc
  · apply guardedStepClauseOfModel
    intro N _ _ ν c d l hg h1 h2
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM] at h1 ⊢
    rw [numeralPackM] at h1
    simp only [List.map_cons,List.map_nil] at h1
    rw [directEvalM] at h1
    rw [directStepM,h1,drawEvalRM] at h2
    have hd := (Equations.inj _ _ h2).symm
    rw [hd]
    exact directNumReturnPack history op _ _

theorem loopZeroBack (history : PR 2) (op : PR 3) (i : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (j z f k : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.loopZeroBack history op i hB hi j z f k) := by
  unfold Closure.loopZeroBack
  apply plainRosterOf
  · exact hc
  · apply guardedStepClauseOfModel
    intro N _ _ ν c d l hg h1 h2
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM] at h1 ⊢
    rw [directLoopM] at h1
    rw [directStepM,h1,loopZeroRM] at h2
    rw [directRetM]
    split at h2
    · exact (Equations.inj _ _ h2).symm
    · exact False.elim (Equations.nz d h2.symm)
#print axioms drawBackGraph
#print axioms loopZeroBack
end PRAReady
end ParameterFreeReaders.Buchholz.ID.Candidates
