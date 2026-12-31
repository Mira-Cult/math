import ParameterFreeReadersCoding.WitnessOracleUnpack
import ParameterFreeReadersCoding.WitnessFamilyElim
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
open PRSource (graphAtom)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives theoremIn hyp andLeft andRight andIntro orLeft orRight orElim contradiction)
variable {B : Bank}

theorem packFamilyParam (Q : Formula) (σ : Nat→NTerm) :
    paramSubst (packFamily Q) σ=packFamily (Q.subst (subLift (subLift σ))) := by
  unfold paramSubst packFamily
  simp only [Formula.subst,graphAtom,List.map_cons,List.map_nil,inst2_subst]
  unfold inst2
  congr 3
  rw [Formula.subst_comp]
  congr 1
  funext i
  cases i with
  | zero=>rfl
  | succ i=>
    cases i with
    | zero=>rfl
    | succ i=>
      simp only [env]
      -- apply the standard lifted environment substitution.
      change (env 3 i).subst (liftN 3 σ)=((subLift (subLift σ) (i+2)).subst (fun | 0=>.var 0 | 1=>.var 1 | j+2=>env 3 j))
      rw [liftN_env]
      change (σ i).rename (fun j=>3+j)=((σ i).rename Nat.succ |>.rename Nat.succ).subst _
      rw [NTerm.rename_subst,NTerm.rename_subst,NTerm.rename_as_subst]
      rfl

def columnBody (A K F : Formula) : Formula :=
  .disj (.conj (.arith eqSymbol [.var 1,.num 0] true) (shiftPred A))
    (.disj (.conj (.arith eqSymbol [.var 1,.num 1] true) (shiftPred K))
      (.conj (.arith eqSymbol [.var 1,.num 2] true) (shiftPred F)))

def packColumns (A K F : Formula) : Formula := packFamily (columnBody A K F)

theorem columnBodyParam (A K F : Formula) (σ : Nat→NTerm) :
    (columnBody A K F).subst (subLift (subLift σ)) =
      columnBody (paramSubst A σ) (paramSubst K σ) (paramSubst F σ) := by
  unfold columnBody
  simp only [Formula.subst,List.map_cons,List.map_nil]
  have h (Q : Formula) : (shiftPred Q).subst (subLift (subLift σ))=shiftPred (paramSubst Q σ) :=
    shiftPredUnder Q σ
  rw [h,h,h]
  rfl

theorem packColumnsParam (A K F : Formula) (σ : Nat→NTerm) :
    paramSubst (packColumns A K F) σ =
      packColumns (paramSubst A σ) (paramSubst K σ) (paramSubst F σ) := by
  unfold packColumns
  rw [packFamilyParam,columnBodyParam]

/-- Encode every structured witness as one unary formula with the
three fixed tag columns and recursively packed family coordinates. -/
def packWitness : WitnessData→Formula
  | .dummy=>falsePred
  | .arr a k W | .poly a k W=>packColumns a k (packFamily (packWitness W))

theorem packWitnessParam (W : WitnessData) (σ : Nat→NTerm) :
    paramSubst (packWitness W) σ=packWitness (W.subst σ) := by
  induction W generalizing σ with
  | dummy=>rfl
  | arr a k W ih | poly a k W ih=>
    simp only [packWitness,WitnessData.subst,packColumnsParam,packFamilyParam]
    rw [show (packWitness W).subst (subLift (subLift σ))=packWitness (W.subst (subLift σ)) from ih _]

#print axioms packWitnessParam
end ParameterFreeReaders.Buchholz.ID.Candidates
