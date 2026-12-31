import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseSuccSub
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
universe u
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

def succAtW (f j : Term) : Term := rawWAbstract (rawSuccBody (.var 1) (.var 0) (.var 0) (lexShift f) (lexShift j))

theorem rawSuccApply (g : Nat) (f j : Term) (hf : Value f) (hj : Value j) :
    Silent (.app (.app (collapseSucc (g:=g) (Δ:=[]) (Γ:=[])).term f) j) (succAtW f j) := by
  rw [collapseSuccRaw]
  have e:=telescopePending [CollapseR,CN] [f,j] [f,j]
    (rawWAbstract (rawSuccBody (.var 1) (.var 0) (.var 0) (.var 2) (.var 1))) rfl
    (EvalFields.cons (.refl _) hf (.cons (.refl _) hj .nil))
  simp only [apps,lams,rawWAbstract,Term.sub,rawSuccBodySub,Term.upSub,List.reverse_cons,List.reverse_nil,
    List.nil_append,env,lexShift,succAtW] at e ⊢
  exact e

theorem succAtWApply (f j m : Term) (hm : Value m) :
    Silent (Abstract.rawWApply (succAtW f j) m) (rawSuccBody PL L m f j) := by
  let b:=rawSuccBody (.var 1) (.var 0) (.var 0) (lexShift f) (lexShift j)
  refine silentTrans (lexicalSilent b PL L m hm) ?_
  have e:=termTyPlugTwice b PL L
  apply (congrArg (fun t : Term=>Silent (t.plug m) (rawSuccBody PL L m f j)) e).mpr
  dsimp only [b]
  change Silent (((rawSuccBody (.var 1) (.var 0) (.var 0) (lexShift f) (lexShift j)).tySub (lexTypes PL L)).plug m) _
  rw [rawSuccBodyTySub]
  simp only [lexShiftTySub]
  unfold Term.plug
  simp only [rawSuccBodySub,termSubRen,termSubId]
  exact .refl _

theorem rawSuccBranchApply (m f j k : Term) (hk : Value k) :
    Silent (.app (rawSuccBranch PL L m f j) k)
      (rawCollapseRepeatAt PL L m (rawSucc k) (rawExtractAt PL L m j (rawWApplyAt PL L (.app f j) m))) := by
  let r:=rawExtractAt PL L m j (rawWApplyAt PL L (.app f j) m)
  have e:=silentBeta CN (rawCollapseRepeatAt PL L (m.ren (·+1)) (rawSucc (.var 0)) (r.ren (·+1))) hk
  unfold Term.plug at e
  rw [rawCollapseRepeatAtSub] at e
  simp only [rawSuccSub,Term.sub,termSubRen,termSubId] at e
  exact e

namespace Abstract
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) {g : Nat} (sys : RawOccurrences I lt g)
variable [DecidableEq I] [DecidableRel lt]

theorem collapseSuccSelected (seed : ∀ j,ClassTree wf j) (F : CollapseFields wf sys seed)
    (ts : ∀ j,ClassTree wf j) (f : Term) (hr : CollapseFunctionRep wf sys ts f) :
    CollapseFunctionRep wf sys (fun j=>ClassTree.num wf (fun n=>ClassTree.repeatTree wf (ts j) (n+1)))
      (.app (collapseSucc (g:=g) (Δ:=[]) (Γ:=[])).term f) := by
  rw [collapseSuccRaw]
  obtain ⟨v,e,hv,vr⟩:=hr
  apply collapseFunctionPrefix wf sys _ (silentAppR e (.lam _ _))
  let b : Term := .lam CN (rawWAbstract (rawSuccBody (.var 1) (.var 0) (.var 0) (.var 2) (.var 1)))
  have eb:=silentBeta CollapseR b hv
  refine ⟨b.plug v,eb,.lam _ _,?_⟩
  intro j k hk
  obtain ⟨z,ez,hz⟩:=hk
  apply sglobalPrefix wf sys j _ (silentAppR ez (.lam _ _))
  have hfull:=rawSuccApply g v z hv hz.1
  have hafter:=silentCancel (silentAppL eb z) hfull (.gen _ _)
  apply sglobalPrefix wf sys j _ hafter
  rw [sglobalEq wf sys]
  refine ⟨succAtW v z,.refl _,.gen _ _,?_⟩
  intro o ho
  apply slocalPrefix wf sys j o _ (succAtWApply v z _ (F.packageValue o))
  unfold rawSuccBody
  apply F.vecRep j o ho
  apply F.numRep j o ho _ _ (.lam _ _)
  intro n k hk
  obtain ⟨u,eu,hu⟩:=hk
  apply streePrefix wf sys j _ (silentAppR eu (.lam _ _))
  apply streePrefix wf sys j _ (rawSuccBranchApply _ v z u hu.1)
  apply rawCollapseRepeatAtRep wf sys seed F j o ho (ts j) _ _ (n+1)
  · exact rawSuccRep _ ⟨u,.refl _,hu⟩
  · apply F.extractRep j o ho _ _ _ ⟨z,.refl _,hz⟩
    have R:=vr j z ⟨z,.refl _,hz⟩
    obtain ⟨w,ew,hw,wr⟩:=(sglobalEq wf sys j _ _).mp R
    apply slocalPrefix wf sys j o _ (rawWApplyPrefix ew)
    exact wr o ho

#print axioms collapseSuccSelected
end Abstract
end NativeLongAsk.IterativeCollapseTerms
