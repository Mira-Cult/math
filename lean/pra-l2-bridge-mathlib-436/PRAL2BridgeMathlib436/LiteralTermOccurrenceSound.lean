import PRAL2BridgeMathlib436.LiteralTermOccurrenceModel

/-! Raw term scope independence in arbitrary PRA models, proved by
primitive-recursive strong induction, with fixed numerical parameters. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.ModelArithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def envX : PR 2:=one first (.proj 1)
def envV : PR 2:=one first (one second (.proj 1))
def envA : PR 2:=one second (one second (.proj 1))
def updatedEnv : PR 2:=inc (Aperture.Code.pair (Aperture.Code.pair envX envV) envA)

def occurrenceSoundCheck : PR 2 :=
  chooseZero (one termHeightLiteral (.proj 0)) (constant 1)
    (chooseZero (two termOccursLiteral envX (.proj 0))
      (isEqPR (two evalTermLiteral updatedEnv (.proj 0)) (two evalTermLiteral envA (.proj 0)))
      (constant 1))

theorem occurrenceSoundCheckIff (n x v a : M) :
    at2 occurrenceSoundCheck n (pairN x (pairN v a))=O ↔
      (termHeightM n≠Z → occursM x n=Z → termEvalM (consN (pairN x v) a) n=termEvalM a n) := by
  unfold at2 occurrenceSoundCheck
  let C:=Aperture.PRA.push n (Aperture.PRA.push (pairN x (pairN v a)) Fin.elim0)
  change eval (chooseZero (one termHeightLiteral (.proj 0)) (constant 1)
    (chooseZero (two termOccursLiteral envX (.proj 0))
      (isEqPR (two evalTermLiteral updatedEnv (.proj 0)) (two evalTermLiteral envA (.proj 0)))
      (constant 1))) C=O ↔ _
  have ex : eval envX C=x:=by rw [envX,oneE,Equations.proj];change F (pairN x (pairN v a))=x;rw [fstPair]
  have ev : eval envV C=v:=by rw [envV,oneE,oneE,Equations.proj];change F (G (pairN x (pairN v a)))=v;rw [sndPair,fstPair]
  have ea : eval envA C=a:=by rw [envA,oneE,oneE,Equations.proj];change G (G (pairN x (pairN v a)))=a;rw [sndPair,sndPair]
  have upd : eval updatedEnv C=consN (pairN x v) a:=by
    rw [updatedEnv,incE,pairE,pairE,ex,ev,ea];rfl
  simp only [chooseE,oneE,Equations.proj,constE,twoE,ex,isEqPRModel,upd,ea,condModel]
  change (if termHeightM n=Z then O else
    if occursM x n=Z then (if termEvalM (consN (pairN x v) a) n=termEvalM a n then O else Z) else O)=O ↔ _
  by_cases ht:termHeightM n=Z <;> by_cases ho:occursM x n=Z <;>
    by_cases he:termEvalM (consN (pairN x v) a) n=termEvalM a n <;> simp [ht,ho,he,O];
      exact fun h=>Equations.nz Z h.symm

theorem termOccurrenceSound (n x v a : M) (valid:termHeightM n≠Z) (free:occursM x n=Z) :
    termEvalM (consN (pairN x v) a) n=termEvalM a n := by
  apply (occurrenceSoundCheckIff n x v a).mp ?_ valid free
  apply strongBool occurrenceSoundCheck (pairN x (pairN v a))
  intro m ih
  apply (occurrenceSoundCheckIff m x v a).mpr
  intro hv hf
  have sub (z : M) (lt:z<ₚm) (vz:termHeightM z≠Z) (fz:occursM x z=Z) :=
    (occurrenceSoundCheckIff z x v a).mp (ih z lt) vz fz
  rcases termCase m hv with ⟨y,rfl⟩|⟨rfl⟩|⟨y,rfl,vy⟩|⟨tag,y,z,ht,rfl,vy,vz⟩
  · rw [occursVar] at hf
    have ne : x≠y:=by intro eq;rw [ite_eq_left eq] at hf;exact Equations.nz _ hf
    simp only [termEvalVar]
    change lookupM (consN (pairN x v) a) y=lookupM a y
    rw [lookupPush,ite_eq_right ne]
  · rw [termEvalZero,termEvalZero]
  · rw [occursSucc] at hf
    rw [termEvalSucc,termEvalSucc,sub y (codeOneSmall 2 (by decide) y) vy hf]
  · rw [occursBin tag ht] at hf
    have ly:occursM x y=Z := by
      by_contra hn
      rw [ite_eq_right hn] at hf
      exact Equations.nz _ hf
    rw [ite_eq_left ly] at hf
    have sy:=sub y (codeTwoLeftSmall tag (by omega) y z) vy ly
    have sz:=sub z (codeTwoRightSmall tag (by omega) y z) vz hf
    rcases ht with rfl|rfl
    · rw [termEvalAdd,termEvalAdd,sy,sz]
    · rw [termEvalMul,termEvalMul,sy,sz]

#print axioms termOccurrenceSound
end L2Logic.CodedOmega.Literal.ModelArithmetic
