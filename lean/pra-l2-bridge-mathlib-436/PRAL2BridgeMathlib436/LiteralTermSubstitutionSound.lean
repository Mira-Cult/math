import PRAL2BridgeMathlib436.LiteralTermSubstitutionModel
import PRAL2BridgeMathlib436.LiteralTermOccurrenceSound

/-! Exact raw term substitution validity and evaluation in all PRA
models, by strong induction on the actual numerical syntax codes. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.ModelArithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def subProgram : PR 2:=two termSubLiteral (Aperture.Code.pair envX envV) (.proj 0)
def evaluatedTerm : PR 2:=two evalTermLiteral envA envV
def substitutedEnv : PR 2:=inc (Aperture.Code.pair (Aperture.Code.pair envX evaluatedTerm) envA)

def termSubSoundCheck : PR 2 :=
  chooseZero (one termHeightLiteral (.proj 0)) (constant 1)
    (andPR (nonzeroPR (one termHeightLiteral subProgram))
      (isEqPR (two evalTermLiteral envA subProgram) (two evalTermLiteral substitutedEnv (.proj 0))))

theorem termSubSoundCheckIff (n x t a : M) :
    at2 termSubSoundCheck n (pairN x (pairN t a))=O ↔
      (termHeightM n≠Z → termHeightM (subTermM x t n)≠Z ∧
        termEvalM a (subTermM x t n)=termEvalM (consN (pairN x (termEvalM a t)) a) n) := by
  unfold at2 termSubSoundCheck
  let C:=Aperture.PRA.push n (Aperture.PRA.push (pairN x (pairN t a)) Fin.elim0)
  change eval (chooseZero (one termHeightLiteral (.proj 0)) (constant 1)
    (andPR (nonzeroPR (one termHeightLiteral subProgram))
      (isEqPR (two evalTermLiteral envA subProgram) (two evalTermLiteral substitutedEnv (.proj 0))))) C=O ↔ _
  have ex : eval envX C=x:=by rw [envX,oneE,Equations.proj];change F (pairN x (pairN t a))=x;rw [fstPair]
  have et : eval envV C=t:=by rw [envV,oneE,oneE,Equations.proj];change F (G (pairN x (pairN t a)))=t;rw [sndPair,fstPair]
  have ea : eval envA C=a:=by rw [envA,oneE,oneE,Equations.proj];change G (G (pairN x (pairN t a)))=a;rw [sndPair,sndPair]
  have sub : eval subProgram C=subTermM x t n:=by rw [subProgram,twoE,pairE,ex,et,Equations.proj];rfl
  have upd : eval substitutedEnv C=consN (pairN x (termEvalM a t)) a:=by
    rw [substitutedEnv,incE,pairE,pairE,ex,evaluatedTerm,twoE,ea,et];rfl
  simp only [chooseE,oneE,Equations.proj,constE,andPRModel,nonzeroPRModel,sub,isEqPRModel,twoE,ea,upd,condModel]
  change (if termHeightM n=Z then O else
      if (if termHeightM (subTermM x t n)=Z then Z else O)=Z then Z
      else if termEvalM a (subTermM x t n)=termEvalM (consN (pairN x (termEvalM a t)) a) n then O else Z)=O ↔ _
  by_cases h:termHeightM n=Z <;> by_cases v:termHeightM (subTermM x t n)=Z <;>
    by_cases e:termEvalM a (subTermM x t n)=termEvalM (consN (pairN x (termEvalM a t)) a) n <;>
      simp [h,v,e,O,Equations.nz] <;> exact fun h=>Equations.nz Z h.symm

theorem termSubSound (n x t a : M) (valid:termHeightM n≠Z) (vt:termHeightM t≠Z) :
    termHeightM (subTermM x t n)≠Z ∧
      termEvalM a (subTermM x t n)=termEvalM (consN (pairN x (termEvalM a t)) a) n := by
  apply (termSubSoundCheckIff n x t a).mp ?_ valid
  apply strongBool termSubSoundCheck (pairN x (pairN t a))
  intro m ih
  apply (termSubSoundCheckIff m x t a).mpr
  intro hv
  have sub (z : M) (lt:z<ₚm) (vz:termHeightM z≠Z) :=
    (termSubSoundCheckIff z x t a).mp (ih z lt) vz
  rcases termCase m hv with ⟨y,rfl⟩|⟨rfl⟩|⟨y,rfl,vy⟩|⟨tag,y,z,ht,rfl,vy,vz⟩
  · rw [subTermVar]
    by_cases e:x=y
    · rw [ite_eq_left e,termEvalVar]
      refine ⟨vt,?_⟩
      change termEvalM a t=lookupM (consN (pairN x (termEvalM a t)) a) y
      rw [lookupPush,ite_eq_left e]
    · rw [ite_eq_right e,termEvalVar,termEvalVar]
      refine ⟨termVarValid _,?_⟩
      change lookupM a y=lookupM (consN (pairN x (termEvalM a t)) a) y
      rw [lookupPush,ite_eq_right e]
  · rw [subTermZero,termEvalZero,termEvalZero]
    exact ⟨termZeroValid,rfl⟩
  · rw [subTermSucc,termSuccValid,termEvalSucc,termEvalSucc]
    obtain ⟨v,e⟩:=sub y (codeOneSmall 2 (by decide) y) vy
    exact ⟨v,congrArg _ e⟩
  · rw [subTermBin tag ht,termBinaryValid tag ht]
    obtain ⟨vy',ey⟩:=sub y (codeTwoLeftSmall tag (by omega) y z) vy
    obtain ⟨vz',ez⟩:=sub z (codeTwoRightSmall tag (by omega) y z) vz
    refine ⟨⟨vy',vz'⟩,?_⟩
    rcases ht with rfl|rfl
    · rw [termEvalAdd,termEvalAdd,ey,ez]
    · rw [termEvalMul,termEvalMul,ey,ez]

#print axioms termSubSound
end L2Logic.CodedOmega.Literal.ModelArithmetic
