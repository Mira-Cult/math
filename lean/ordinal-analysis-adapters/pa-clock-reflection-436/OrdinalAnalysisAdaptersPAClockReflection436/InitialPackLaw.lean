import OrdinalAnalysisAdaptersPAClockReflection436.FormulaCourseValidity
import OrdinalAnalysisAdaptersPAClockReflection436.DirectPackLaws
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open Aperture.Graded.ArrowFloor.Candidate (args3)
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local irreducible] graphTemplate mkImp directLawInstance

def packGraph (o e:PR k):PR k:=template o (packDirect (n:=3) (.var 0) (.var 1) (.var 2))
  (args3 (mkVar .zero) (mkVar (constant 1)) e)

def packTotalInner:GraphMacro 3:=packDirect (.var 1) (.var 2) (.var 0)
def packTotalBody:GraphMacro 2:=exG packTotalInner

theorem packTotalValid:holds (M:=M) (closeG 2 packTotalBody) Fin.elim0:=by
  rw [closeHolds];intro xs
  unfold packTotalBody;rw [holdsEx]
  refine ⟨packTwoM (xs 0) (xs 1),?_⟩
  rw [packTotalInner,packDirectExact]
  rfl

theorem packTotalDerives:PALogic.Spec.PA.Derives (positionalLaw packTotalBody):=
  positionalFromClosed _ (fun _ _ _ _ _=>packTotalValid)

def packSideBody (b:Bool):GraphMacro 3:=if b then packOneBody else packZeroBody

theorem packSideDerives (b:Bool):PALogic.Spec.PA.Derives (positionalLaw (packSideBody b)):=by
  cases b
  · exact positionalFromClosed _ (fun _ _ _ _ _=>packZeroValid)
  · exact positionalFromClosed _ (fun _ _ _ _ _=>packOneValid)

theorem packGraphValid (o e:PR k)(v:Fin k→M)(he:VTerm (eval e v)):VForm (eval (packGraph o e) v):=by
  apply templateValid
  intro j;refine Fin.cases (validVar _ _) (fun q=>Fin.cases (validVar _ _) (fun z=>Fin.cases he (fun w=>w.elim0) z) q) j

theorem packTotalInnerParity (o e:PR k):
    template o packTotalInner (Fin.cases e (args2 (mkVar .zero) (mkVar (constant 1))))=packGraph o e:=by
  unfold packTotalInner packGraph
  simp only [packDirect,twoG,template,argTemplate,args3,args2]
  congr 1
  all_goals first | rfl | (funext j; exact Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>z.elim0) q) j)

theorem packSideLawParity (b:Bool)(o e:PR k)(v:Fin k→M)(he:VTerm (eval e v)):
    eval (template o (packSideBody b) (args3 (mkVar .zero) (mkVar (constant 1)) e)) v=
      eval (mkImp (packGraph o e) (lookupGraph o (constant (if b then 1 else 0)) e (mkVar (constant (if b then 1 else 0))))) v:=by
  let xs:=args3 (mkVar .zero) (mkVar (constant 1)) e
  have hv:∀i,VTerm (eval (xs i) v):=by
    intro j;refine Fin.cases (validVar _ _) (fun q=>Fin.cases (validVar _ _) (fun z=>Fin.cases he (fun w=>w.elim0) z) q) j
  cases b
  · change eval (mkImp (packGraph o e) (template o (lookupDirect .zero (.var 2) (.var 0)) xs)) v=_
    apply impCodeCongr v rfl
    unfold lookupGraph
    simp only [lookupDirect,twoG,template,argTemplate]
    apply graphTemplateCongr _ _ _ _ _ _ _ _ (fun j=>argTemplateValid _ _ _ hv) (fun j=>Fin.cases (numeralAtValid _ _) (fun _=>he) j)
      (validVar _ _) (validVar _ _)
    · intro j;refine Fin.cases ?_ (fun q=>Fin.cases rfl (fun z=>z.elim0) q) j
      apply canonicalTermEq (validZero _) (numeralAtValid _ _)
      rw [rawZero,numeralAtRaw,constE]
      change _=at1 numeralRaw Z
      rw [numeralRawZero]
    · simp only [mkVar,canonTE,var,taggedModel,Equations.zero,constE];rfl
    · rfl
  · change eval (mkImp (packGraph o e) (template o (lookupDirect (.succ .zero) (.var 2) (.var 1)) xs)) v=_
    apply impCodeCongr v rfl
    unfold lookupGraph
    simp only [lookupDirect,twoG,template,argTemplate]
    apply graphTemplateCongr _ _ _ _ _ _ _ _ (fun j=>argTemplateValid _ _ _ hv) (fun j=>Fin.cases (numeralAtValid _ _) (fun _=>he) j)
      (validVar _ _) (validVar _ _)
    · intro j;refine Fin.cases ?_ (fun q=>Fin.cases rfl (fun z=>z.elim0) q) j
      apply canonicalTermEq (validSucc _ _ (validZero _)) (numeralAtValid _ _)
      rw [rawSucc,rawZero,numeralAtRaw,constE]
      change _=at1 numeralRaw (S Z)
      rw [numeralRawSucc,numeralRawZero]
    · rfl
    · rfl

structure PackSourceData where
  side:Bool→Nat
  total:Nat

def PackSourceData.Valid (d:PackSourceData):Prop:=
  (∀b,test checkedPR (d.side b) (encodeFormula (positionalLaw (packSideBody b)))=1) ∧
    test checkedPR d.total (encodeFormula (positionalLaw packTotalBody))=1

def PackSourceData.Bounded (_d:PackSourceData)(o:M):Prop:=
  (∀b,lit (formCode (positionalLaw (packSideBody b)))<ₚo) ∧ lit (formCode (positionalLaw packTotalBody))<ₚo

def packSideProof (d:PackSourceData)(b:Bool)(o e:PR k):PR k:=
   directLawInstance (packSideBody b) (d.side b) o (args3 (mkVar .zero) (mkVar (constant 1)) e)
theorem packSideProofValid (d:PackSourceData)(b:Bool)(o e:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))(he:LowTerm o e v)(ho:O≤ₚeval o v):
    VProof (eval (packSideProof d b o e) v)
      (eval (mkImp (packGraph o e) (lookupGraph o (constant (if b then 1 else 0)) e (mkVar (constant (if b then 1 else 0))))) v):=by
  have hargs:∀j,LowTerm o (args3 (mkVar .zero) (mkVar (constant 1)) e j) v:=by
    intro j;exact Fin.cases (lowVar _ _ _ (by rw [Equations.zero];exact leZ _))
      (fun q=>Fin.cases (lowVar _ _ _ (by rw [constE];exact ho)) (fun z=>Fin.cases he (fun w=>w.elim0) z) q) j
  have h:=directLawInstanceValid (packSideBody b) (d.side b) o _ v (hd.1 b) (hb.1 b) hargs
  rw [packSideLawParity _ _ _ _ he.1] at h;exact h

def packTotalProof (d:PackSourceData)(o a:PR k):PR k:=
  let xs:=args2 (mkVar .zero) (mkVar (constant 1))
  mpProof (template o packTotalBody xs) (mkEx a (packGraph o (mkVar a)))
    (directExToLow packTotalInner o a xs) (directLawInstance packTotalBody d.total o xs)

theorem packTotalProofValid (d:PackSourceData)(o a:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))(ha:eval a v≤ₚeval o v)(ho:O≤ₚeval o v)
    (h0:eval a v≠Z)(h1:eval a v≠O):
    VProof (eval (packTotalProof d o a) v) (eval (mkEx a (packGraph o (mkVar a))) v):=by
  let xs:=args2 (mkVar (.zero:PR k)) (mkVar (constant 1))
  have hargs:∀j,LowTerm o (xs j) v:=by
    intro j;exact Fin.cases (lowVar _ _ _ (by rw [Equations.zero];exact leZ _))
      (fun _=>lowVar _ _ _ (by rw [constE];exact ho)) j
  have hfree:∀j,at2 PALogic.Spec.PA.NumericSyntax.varPR (Aperture.PRA.Packed.G (eval (xs j) v)) (eval a v)=Z:=by
    intro j;exact Fin.cases (varDifferentAbsent .zero a v (by rw [Equations.zero];exact h0))
      (fun _=>varDifferentAbsent (constant 1) a v (by rw [constE];exact h1)) j
  have ht:=directLawInstanceValid packTotalBody d.total o xs v hd.2 hb.2 hargs
  have hc:=directExToLowValid packTotalInner o a xs v hargs ha hfree
  unfold xs at hc
  rw [packTotalInnerParity] at hc
  exact mpProofValid _ _ _ _ v hc ht (validEx _ _ _ (packGraphValid _ _ _ (validVar _ _)))
#print axioms packSideProofValid
#print axioms packTotalProofValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
