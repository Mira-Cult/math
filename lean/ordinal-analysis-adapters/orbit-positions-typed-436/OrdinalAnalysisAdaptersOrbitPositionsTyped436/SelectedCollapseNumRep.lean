import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseNumSyntax
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseTySub
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
universe u
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

theorem rawExtractTySub (P A : Ty) (m k z : Term) (s : Nat→Ty) :
    (rawExtractAt P A m k z).tySub s=rawExtractAt (P.sub s) (A.sub s) (m.tySub s) (k.tySub s) (z.tySub s) := by
  have cn : CN.sub s=CN:=Ty.subClosed Ty.cnClosed (fun _ h=>by omega)
  simp only [rawExtractAt,Term.tySub,rawPackageFieldTySub,arrowsSub,cn,List.map_cons,List.map_nil]

theorem rawWApplyTySub (P A : Ty) (w m : Term) (s : Nat→Ty) :
    (rawWApplyAt P A w m).tySub s=rawWApplyAt (P.sub s) (A.sub s) (w.tySub s) (m.tySub s) := rfl

theorem rawNumBranchTySub (P A : Ty) (m x j : Term) (s : Nat→Ty) :
    (rawNumBranch P A m x j).tySub s=rawNumBranch (P.sub s) (A.sub s) (m.tySub s) (x.tySub s) (j.tySub s) := by
  have cn : CN.sub s=CN:=Ty.subClosed Ty.cnClosed (fun _ h=>by omega)
  simp only [rawNumBranch,Term.tySub,rawExtractTySub,rawWApplyTySub,cn,termTySubTermRen]

theorem rawNumBodyTySub (P A : Ty) (m x j : Term) (s : Nat→Ty) :
    (rawNumBody P A m x j).tySub s=rawNumBody (P.sub s) (A.sub s) (m.tySub s) (x.tySub s) (j.tySub s) := by
  have cn : CN.sub s=CN:=Ty.subClosed Ty.cnClosed (fun _ h=>by omega)
  simp only [rawNumBody,Term.tySub,rawPackageFieldTySub,rawNumBranchTySub,Ty.sub,cn]

def numAtW (f j : Term) : Term := rawWAbstract (rawNumBody (.var 1) (.var 0) (.var 0) (lexShift f) (lexShift j))

theorem rawNumApply (g : Nat) (f j : Term) (hf : Value f) (hj : Value j) :
    Silent (.app (.app (collapseNum (g:=g) (Δ:=[]) (Γ:=[])).term f) j) (numAtW f j) := by
  rw [collapseNumRaw]
  have e:=telescopePending [.arr CN CollapseR,CN] [f,j] [f,j]
    (rawWAbstract (rawNumBody (.var 1) (.var 0) (.var 0) (.var 2) (.var 1))) rfl
    (EvalFields.cons (.refl _) hf (.cons (.refl _) hj .nil))
  simp only [apps,lams,rawWAbstract,Term.sub,rawNumBodySub,Term.upSub,List.reverse_cons,List.reverse_nil,
    List.nil_append,env,lexShift,numAtW] at e ⊢
  exact e

theorem numAtWApply (f j m : Term) (hm : Value m) :
    Silent (Abstract.rawWApply (numAtW f j) m) (rawNumBody PL L m f j) := by
  let b:=rawNumBody (.var 1) (.var 0) (.var 0) (lexShift f) (lexShift j)
  refine silentTrans (lexicalSilent b PL L m hm) ?_
  have e:=termTyPlugTwice b PL L
  apply (congrArg (fun t : Term=>Silent (t.plug m) (rawNumBody PL L m f j)) e).mpr
  dsimp only [b]
  change Silent (((rawNumBody (.var 1) (.var 0) (.var 0) (lexShift f) (lexShift j)).tySub (lexTypes PL L)).plug m) _
  rw [rawNumBodyTySub]
  simp only [lexShiftTySub]
  unfold Term.plug
  simp only [rawNumBodySub,termSubRen,termSubId]
  exact .refl _

namespace Abstract
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) {g : Nat} (sys : RawOccurrences I lt g)
variable [DecidableEq I] [DecidableRel lt]

theorem collapseNumSelected (seed : ∀ j,ClassTree wf j) (F : CollapseFields wf sys seed)
    (ts : Nat→∀ j,ClassTree wf j) (f : Term) (hf : Value f)
    (hr : ∀ n k,NumRep n k→CollapseFunctionRep wf sys (ts n) (.app f k)) :
    CollapseFunctionRep wf sys (fun j=>ClassTree.num wf (fun n=>ts n j)) (.app (collapseNum (g:=g) (Δ:=[]) (Γ:=[])).term f) := by
  rw [collapseNumRaw]
  let b : Term := .lam CN (rawWAbstract (rawNumBody (.var 1) (.var 0) (.var 0) (.var 2) (.var 1)))
  have e:=silentBeta (.arr CN CollapseR) b hf
  refine ⟨b.plug f,e,.lam _ _,?_⟩
  intro j k hk
  obtain ⟨z,ez,hz⟩:=hk
  apply sglobalPrefix wf sys j _ (silentAppR ez (.lam _ _))
  have hfull:=rawNumApply g f z hf hz.1
  have hafter:=silentCancel (silentAppL e z) hfull (.gen _ _)
  apply sglobalPrefix wf sys j _ hafter
  rw [sglobalEq wf sys]
  refine ⟨numAtW f z,.refl _,.gen _ _,?_⟩
  intro o ho
  apply slocalPrefix wf sys j o _ (numAtWApply f z _ (F.packageValue o))
  unfold rawNumBody
  apply F.vecRep j o ho
  apply F.numRep j o ho _ _ (.lam _ _)
  intro n k hk
  obtain ⟨v,ev,hv⟩:=hk
  apply streePrefix wf sys j _ (silentAppR ev (.lam _ _))
  apply streePrefix wf sys j _ (rawNumBranchApply _ f z v hv.1)
  apply F.extractRep j o ho _ _ _ ⟨z,.refl _,hz⟩
  have R:=collapseFunctionApply wf sys _ (hr n v ⟨v,.refl _,hv⟩) j ⟨z,.refl _,hz⟩
  obtain ⟨w,ew,hw,hwrep⟩:=(sglobalEq wf sys j _ _).mp R
  apply slocalPrefix wf sys j o _ (rawWApplyPrefix ew)
  exact hwrep o ho

#print axioms collapseNumSelected
end Abstract
end NativeLongAsk.IterativeCollapseTerms
