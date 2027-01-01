import OrdinalAnalysisAdaptersPAClockReflection436.InitialPackContext
import OrdinalAnalysisAdaptersPAClockReflection436.DirectFamilyLaw
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax (formHeightPR formValidPR formSubPR formCode)
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open Aperture.Graded.ArrowFloor.Candidate (args3)
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local irreducible] graphTemplate mkImp

def familyInner:GraphMacro 5:=
  andG (oneG second (.var 4) (.var 1))
    (andG (packDirect (.var 3) (.var 2) (.var 0)) (rawDirect true (.var 1) (.var 0)))
def familyEnv:GraphMacro 4:=exG familyInner
def familyRaw:GraphMacro 3:=exG familyEnv
def familyWitness:GraphMacro 2:=exG familyRaw
def familyAll:GraphMacro 1:=.all familyWitness

def familyArgs (f:PR k):Fin 1→PR k:=fun _=>numeralAt f
def familyWArgs (f:PR k):Fin 2→PR k:=Fin.cases (mkVar .zero) (familyArgs f)
def familyRawArgs (f:PR k):Fin 3→PR k:=Fin.cases (mkVar (constant 1)) (familyWArgs f)
def familyEnvArgs (f:PR k):Fin 4→PR k:=Fin.cases (numeralAt (one second f)) (familyRawArgs f)

def secondFormula (o f:PR k):PR k:=graphNumeral second o (fun _=>f) (one second f)
theorem familyInnerParity (o f e:PR k):
    template o familyInner (Fin.cases e (familyEnvArgs f))=
      mkAnd (secondFormula o f) (mkAnd (packGraph o e) (rawWitnessCode true o (one second f) e)):=by
  simp only [familyInner,familyEnvArgs,familyRawArgs,familyWArgs,familyArgs,packGraph,secondFormula,template,
    andG,packDirect,oneG,twoG,graphNumeral,rawWitnessCode,rawDirect,exG,args3,args2,argTemplate,mkAnd]
  congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1
  all_goals try (congr 1 <;> congr 1 <;> congr 1)
  all_goals funext j;obtain ⟨j,hj⟩:=j;have hh:j=0∨j=1:=by omega
            rcases hh with rfl|rfl <;> first | rfl | omega

def familyValidFlag (o f:PR k):PR k:=graphTemplate formValidPR o (familyArgs f) (mkSucc mkZero)
def normalizedFamily (o f:PR k):PR k:=template o (ofRelation receiptFamily) (familyArgs f)
theorem familyLawCode (o f:PR k):
    template o familyDirectBody (familyArgs f)=
      mkImp (mkAnd (familyValidFlag o f) (template o familyAll (familyArgs f))) (normalizedFamily o f):=rfl

theorem familyValidFlagValid (o f:PR k)(v:Fin k→M):
    VForm (eval (familyValidFlag o f) v):=graphTemplateValid _ _ _ _ _ (fun _=>numeralAtValid _ _) (validSucc _ _ (validZero _))

theorem familyValidProofValid (d:GraphProofData formValidPR)(o f:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))(hf:VForm (eval f v)):
    VProof (eval (d.compile k o (fun _=>f)) v) (eval (familyValidFlag o f) v):=by
  have h:=d.compileValid hd k o (fun _=>f) v hb
  have eq:eval (graphValueCode formValidPR o (fun _=>f)) v=eval (familyValidFlag o f) v:=by
    unfold graphValueCode graphNumeral familyValidFlag familyArgs
    apply graphTemplateCongr _ _ _ _ _ _ _ _ (fun _=>numeralAtValid _ _) (fun _=>numeralAtValid _ _) (numeralAtValid _ _) (validSucc _ _ (validZero _))
    · intro j;rfl
    · apply canonicalTermEq (numeralAtValid _ _) (validSucc _ _ (validZero _))
      rw [numeralAtRaw,Equations.comp,rawSucc,rawZero]
      have e:(fun _:Fin 1=>eval f v)=push (eval f v) Fin.elim0:=by funext i;exact Fin.cases rfl (fun z=>z.elim0) i
      rw [e]
      change at1 numeralRaw (at1 formValidPR (eval f v))=_
      rw [hf];change at1 numeralRaw (S Z)=_;rw [numeralRawSucc,numeralRawZero]
    · rfl
  rw [eq] at h;exact h

#print axioms familyInnerParity
#print axioms familyLawCode
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
