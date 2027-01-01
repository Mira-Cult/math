import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawCollapseAtRep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeLongAsk.ParametricPR.Typed
open NativeQuery.NativeSelectedSemantics

theorem rawCollapseFoldClosedList {g : Nat} (c : Tm g [] [] CTy) (a : Term) :
    rawCollapseFold g a c.term = apps (.spec a CollapseR)
      [(collapseZero (g:=g) (Δ:=[]) (Γ:=[])).term,(collapseSucc (g:=g) (Δ:=[]) (Γ:=[])).term,
       (collapseNum (g:=g) (Δ:=[]) (Γ:=[])).term,(collapseHigh c).term] := by
  rw [collapseZeroRaw,collapseSuccRaw,collapseNumRaw,collapseHighRaw]
  rfl

theorem rawCollapseFoldSubClosed {g : Nat} (c : Tm g [] [] CTy) (a : Term) (s : Nat→Term) :
    (rawCollapseFold g a c.term).sub s=rawCollapseFold g (a.sub s) c.term := by
  rw [rawCollapseFoldClosedList,rawCollapseFoldClosedList]
  simp only [appsSub,Term.sub,List.map_cons,List.map_nil,closedTmSub]

theorem lexShiftSub (t : Term) (s : Nat→Term) :
    (lexShift t).sub (Term.upSub (fun i=>((s i).tyRen (·+1)).tyRen (·+1))) = lexShift (t.sub s) := by
  unfold lexShift
  rw [termSubLift,termTyRenSub,termTyRenSub]

theorem rawCollapseAtSubClosed {g : Nat} (c : Tm g [] [] CTy) (u j a : Term) (s : Nat→Term) :
    (rawCollapseAt g u c.term j a).sub s=rawCollapseAt g (u.sub s) c.term (j.sub s) (a.sub s) := by
  unfold rawCollapseAt rawWAbstract rawCollapseAtBody
  simp only [Term.sub,rawExtractSub,rawWApplySub,lexShiftSub,rawCollapseFoldSubClosed,rawLiftFnAtSub]
  rfl

theorem rawLAddSub (x y : Term) (s : Nat→Term) : (rawLAdd x y).sub s=rawLAdd (x.sub s) (y.sub s) := by
  unfold rawLAdd
  have s₁:(rawSuccFn).sub s=rawSuccFn:=closedTmSub (lSuccFn (g:=0) (Δ:=[]) (Γ:=[])) s
  have s₂:(rawNumFn).sub s=rawNumFn:=closedTmSub (lNumFn (g:=0) (Δ:=[]) (Γ:=[])) s
  have s₃:(rawHighFn).sub s=rawHighFn:=closedTmSub (lHighFn (g:=0) (Δ:=[]) (Γ:=[])) s
  simp only [appsSub,Term.sub,List.map_cons,List.map_nil,s₁,s₂,s₃]

theorem rawTreeEntrySubClosed {g : Nat} (u : Tm g [] [] U) (c : Tm g [] [] CTy) (n table : Term) (s : Nat→Term) :
    (rawTreeEntryTerm g u.term c.term n table).sub s=rawTreeEntryTerm g u.term c.term (n.sub s) (table.sub s) := by
  unfold rawTreeEntryTerm
  have z : rawLZero.sub s=rawLZero:=closedTmSub (lZero (g:=0) (Δ:=[]) (Γ:=[])) s
  simp only [rawChooseSub,rawLAddSub,rawCollapseAtSubClosed,rawClosedUnarySub,Term.sub,closedTmSub,z]

theorem finiteRawStepTerm {g : Nat} (u : Tm g [] [] U) (c : Tm g [] [] CTy) :
    (finiteRawStep u c).term=.lam CN (.lam (.arr CN L) (rawTreeEntryTerm g u.term c.term (.var 1) (.var 0))) := by
  unfold finiteRawStep
  simp only [Tm.lam,rawTreeEntryExact,Tm.var,weakenPrefix,Tm.weak,Tm.rename]
  simp only [closedTmRen]

theorem finiteRawStepApply {g : Nat} (u : Tm g [] [] U) (c : Tm g [] [] CTy) (n tab : Term) (hn : Value n) (ht : Value tab) :
    Silent (.app (.app (finiteRawStep u c).term n) tab) (rawTreeEntryTerm g u.term c.term n tab) := by
  rw [finiteRawStepTerm]
  have e:=telescopePending [CN,.arr CN L] [n,tab] [n,tab]
    (rawTreeEntryTerm g u.term c.term (.var 1) (.var 0)) rfl (.cons (.refl _) hn (.cons (.refl _) ht .nil))
  simp only [apps,lams,rawTreeEntrySubClosed,List.reverse_cons,List.reverse_nil,List.nil_append,Term.sub] at e
  exact e

#print axioms rawCollapseAtSubClosed
#print axioms finiteRawStepApply
end NativeLongAsk.IterativeCollapseTerms
