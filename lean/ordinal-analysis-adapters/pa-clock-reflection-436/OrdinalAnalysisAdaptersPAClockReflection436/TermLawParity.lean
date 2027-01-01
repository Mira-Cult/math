import OrdinalAnalysisAdaptersPAClockReflection436.SourceTermGraph
import OrdinalAnalysisAdaptersPAClockReflection436.DirectTermLaws
import OrdinalAnalysisAdaptersPAClockReflection436.DirectLawCertificates
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open L2Logic.DirectGraph PALogic.PRRepresentation
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local irreducible] graphTemplate mkImp

def args2 (a b:PR k):Fin 2→PR k:=Fin.cases a (fun _=>b)
def args4 (a b c d:PR k):Fin 4→PR k:=Fin.cases a (Fin.cases b (Fin.cases c (fun _=>d)))
def args7 (a b c d e f g:PR k):Fin 7→PR k:=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (Fin.cases e (Fin.cases f (fun _=>g))))))
def varCtorPR:PR 1:=termTag 0 (.proj 0)
def zeroCtorPR:PR 1:=termTag 1 .zero
def succCtorPR:PR 1:=termTag 2 (.proj 0)
def binaryCtorPR (mul:Bool):PR 2:=termTag (if mul then 4 else 3) (Aperture.Code.pair (.proj 0) (.proj 1))

theorem varPositionalDerives : PALogic.Spec.PA.Derives (positionalLaw varDirectBody):=
  positionalFromClosed _ (fun _ _ _ _ _=>varDirectValid)
theorem zeroPositionalDerives : PALogic.Spec.PA.Derives (positionalLaw zeroDirectBody):=
  positionalFromClosed _ (fun _ _ _ _ _=>zeroDirectValid)
theorem succPositionalDerives : PALogic.Spec.PA.Derives (positionalLaw succDirectBody):=
  positionalFromClosed _ (fun _ _ _ _ _=>succDirectValid)
theorem binaryPositionalDerives (mul:Bool):PALogic.Spec.PA.Derives (positionalLaw (binaryTermDirectBody mul)):=
  positionalFromClosed _ (fun _ _ _ _ _=>binaryTermDirectValid mul)

theorem varLawParity (o i e u t:PR k):
    template o varDirectBody (args4 (numeralAt i) e u (numeralAt t))=
      mkImp (mkAnd (graphNumeral varCtorPR o (fun _=>i) t) (lookupGraph o i e u)) (termGraph o t e u) := by
  simp only [varDirectBody,template,andG,oneG,lookupDirect,termDirect,twoG,argTemplate,args4,graphNumeral,varCtorPR,lookupGraph,termGraph,mkAnd,Fin.cases_zero,Fin.cases_succ]
  congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1
  all_goals funext j;refine Fin.cases ?_ (fun q=>?_) j <;> first | rfl | exact q.elim0 | exact Fin.cases rfl (fun z=>z.elim0) q

theorem zeroLawParity (o e t:PR k):
    template o zeroDirectBody (args2 e (numeralAt t))=
      mkImp (graphTemplate zeroCtorPR o (fun _=>mkZero) (numeralAt t)) (termGraph o t e mkZero) := by
  simp only [zeroDirectBody,template,oneG,termDirect,twoG,argTemplate,args2,zeroCtorPR,termGraph,Fin.cases_zero,Fin.cases_succ]
  congr 1 <;> congr 1
  all_goals funext j;refine Fin.cases ?_ (fun q=>?_) j <;> first | rfl | exact q.elim0 | exact Fin.cases rfl (fun z=>z.elim0) q

theorem succLawParity (o a e u t:PR k):
    template o succDirectBody (args4 (numeralAt a) e u (numeralAt t))=
      mkImp (mkAnd (graphNumeral succCtorPR o (fun _=>a) t) (termGraph o a e u)) (termGraph o t e (mkSucc u)) := by
  simp only [succDirectBody,template,andG,oneG,termDirect,twoG,argTemplate,args4,graphNumeral,succCtorPR,termGraph,mkAnd,Fin.cases_zero,Fin.cases_succ]
  congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1
  all_goals funext j;refine Fin.cases ?_ (fun q=>?_) j <;> first | rfl | exact q.elim0 | exact Fin.cases rfl (fun z=>z.elim0) q

theorem binaryLawParity (mul:Bool)(o a b e u w t:PR k):
    template o (binaryTermDirectBody mul) (args7 (numeralAt a) (numeralAt b) e u w (numeralAt t) (arithmeticOutput mul u w))=
      mkImp (mkAnd (graphNumeral (binaryCtorPR mul) o (args2 a b) t)
        (mkAnd (termGraph o a e u) (mkAnd (termGraph o b e w) (arithmeticGraphTemplate mul o u w))))
      (termGraph o t e (arithmeticOutput mul u w)) := by
  simp only [binaryTermDirectBody,template,andG,twoG,termDirect,argTemplate,args7,args2,graphNumeral,binaryCtorPR,termGraph,arithmeticGraphTemplate,arithmeticGraphPR,mkAnd,Fin.cases_zero,Fin.cases_succ]
  congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1
  all_goals try (congr 1 <;> congr 1 <;> congr 1 <;> congr 1)
  all_goals funext j;refine Fin.cases ?_ (fun q=>?_) j <;> first | rfl | exact q.elim0 | exact Fin.cases rfl (fun z=>z.elim0) q
#print axioms binaryLawParity
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
