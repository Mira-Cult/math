import OrdinalAnalysisAdaptersPAClockReflection436.MaskedFormulaGoal
import OrdinalAnalysisAdaptersPAClockReflection436.DirectReceiptLaws
import OrdinalAnalysisAdaptersPAClockReflection436.DirectLawCertificates
import OrdinalAnalysisAdaptersPASchematic436.ContextProofBuilder
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric PALogic.PRRepresentation
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local irreducible] graphTemplate mkImp

def binCtorPR (d:Bool):PR 2:=binRaw d (.proj 0) (.proj 1)
theorem binCtorRead (d:Bool)(a b:PR k)(v:Fin k→M):
    eval (PR.comp (binCtorPR d) (args2 a b)) v=binRawM d (eval a v) (eval b v):=by
  cases d <;> simp only [binCtorPR,binRaw,binRawM,Bool.true_eq_false,Bool.false_eq_true,ite_true,ite_false,
    Equations.comp,pairE,constE,Equations.proj,args2,Fin.cases_zero,Fin.cases_succ] <;> rfl

theorem binaryPositionalLawDerives (d s:Bool):PALogic.Spec.PA.Derives (positionalLaw (binaryDirectBody d s)) :=
  positionalFromClosed _ (fun _ _ _ _ _=>binaryDirectValid d s)

theorem rawSyntaxEnvironmentIrrelevant (o f e e':PR k):
    rawWitnessCode false o f e=rawWitnessCode false o f e' := by
  simp only [rawWitnessCode,rawDirect,Bool.false_eq_true,ite_false,exG,andG,oneG,template,argTemplate,args2]
  rfl

theorem binaryReceiptLawParity (d s:Bool)(o a b e f:PR k):
    template o (binaryDirectBody d s) (args4 (numeralAt a) (numeralAt b) e (numeralAt f))=
      mkImp (mkAnd (graphNumeral (binCtorPR d) o (args2 a b) f)
        (mkAnd (rawWitnessCode (if d then s else true) o a e)
          (rawWitnessCode (if d then !s else true) o b e)))
        (rawWitnessCode true o f e) := by
  cases d <;> cases s <;>
    simp only [binaryDirectBody,template,andG,twoG,rawWitnessCode,rawDirect,exG,oneG,graphNumeral,binCtorPR,args2,args4,
      argTemplate,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false,Bool.not_true,Bool.not_false,mkAnd]
  all_goals
    congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1
  all_goals try (congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1)
  all_goals try (congr 1 <;> congr 1 <;> congr 1)
  all_goals funext j;refine Fin.cases ?_ (fun q=>?_) j <;> first | rfl | exact q.elim0 | exact Fin.cases rfl (fun z=>z.elim0) q

def nativeBinary (d:Bool)(a b:PR k):PR k:=if d then mkOr a b else mkAnd a b

theorem nativeBinaryValid (d:Bool)(a b:PR k)(v:Fin k→M)(ha:VForm (eval a v))(hb:VForm (eval b v)):
    VForm (eval (nativeBinary d a b) v):=by
  cases d
  · exact andCodeValid _ _ _ ha hb
  · exact orCodeValid _ _ _ ha hb

theorem nativeBinaryExact (d:Bool)(a b:PR k)(v:Fin k→M)
    (ha:at1 formHeightPR (eval a v)≠Z)(hb:at1 formHeightPR (eval b v)≠Z):
    eval (nativeBinary d (canonF a) (canonF b)) v=
      eval (canonF (PR.comp (binCtorPR d) (args2 a b))) v := by
  have ha':VForm (eval (canonF a) v):=by rw [canonFE];exact (canonFValid _).mpr ha
  have hb':VForm (eval (canonF b) v):=by rw [canonFE];exact (canonFValid _).mpr hb
  apply canonicalFormulaEq (nativeBinaryValid _ _ _ _ ha' hb')
  · rw [canonFE,binCtorRead]
    apply (canonFValid _).mpr
    cases d
    · unfold binRawM
      rw [ite_eq_right (by decide),formNeg,formImp,formNeg,uPos,bPos,uPos]
      exact ⟨ha,hb⟩
    · unfold binRawM
      rw [ite_eq_left (by decide),formImp,formNeg,bPos,uPos]
      exact ⟨ha,hb⟩
  · cases d
    · unfold nativeBinary
      rw [ite_eq_right (by decide),mkAnd,rawNeg,rawImp,rawNeg,canonFE,canonFE,canonFE,sndPair,sndPair,sndPair,binCtorRead]
      rfl
    · unfold nativeBinary
      rw [ite_eq_left (by decide),mkOr,rawImp,rawNeg,canonFE,canonFE,canonFE,sndPair,sndPair,sndPair,binCtorRead]
      rfl
#print axioms nativeBinaryExact
#print axioms binaryReceiptLawParity
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
