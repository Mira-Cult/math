import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawCollapseAtSyntax
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawCollapseTermSub
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed

theorem rawCollapseAtSub (g : Nat) (u c j a : Term) (s : Nat→Term) :
    (rawCollapseAt g u c j a).sub s=rawCollapseAt g (u.sub s) (c.sub s) (j.sub s) (a.sub s) := by
  have h (t : Term) : (lexShift t).sub (Term.upSub (fun i=>((s i).tyRen (·+1)).tyRen (·+1)))=lexShift (t.sub s) := by
    unfold lexShift
    rw [termSubLift,termTyRenSub,termTyRenSub]
  unfold rawCollapseAt rawWAbstract rawCollapseAtBody
  simp only [Term.sub,rawExtractSub,rawWApplySub,h,rawCollapseFoldSub,rawLiftFnAtSub]
  rfl

theorem rawLAddGenericSub (x y : Term) (s : Nat→Term) : (rawLAdd x y).sub s=rawLAdd (x.sub s) (y.sub s) := by
  unfold rawLAdd
  have s₁:(rawSuccFn).sub s=rawSuccFn:=closedTmSub (lSuccFn (g:=0) (Δ:=[]) (Γ:=[])) s
  have s₂:(rawNumFn).sub s=rawNumFn:=closedTmSub (lNumFn (g:=0) (Δ:=[]) (Γ:=[])) s
  have s₃:(rawHighFn).sub s=rawHighFn:=closedTmSub (lHighFn (g:=0) (Δ:=[]) (Γ:=[])) s
  simp only [appsSub,Term.sub,List.map_cons,List.map_nil,s₁,s₂,s₃]

theorem rawTreeEntrySub (g : Nat) (u c n table : Term) (s : Nat→Term) :
    (rawTreeEntryTerm g u c n table).sub s=
      rawTreeEntryTerm g (u.sub s) (c.sub s) (n.sub s) (table.sub s) := by
  unfold rawTreeEntryTerm
  have z : rawLZero.sub s=rawLZero:=closedTmSub (lZero (g:=0) (Δ:=[]) (Γ:=[])) s
  simp only [rawChooseSub,rawLAddGenericSub,rawCollapseAtSub,rawClosedUnarySub,Term.sub,z]

def rawFiniteStep (g : Nat) (u c : Term) : Term :=
  .lam CN (.lam (.arr CN L) (rawTreeEntryTerm g (u.ren (·+2)) (c.ren (·+2)) (.var 1) (.var 0)))

theorem rawFiniteStepSub (g : Nat) (u c : Term) (s : Nat→Term) :
    (rawFiniteStep g u c).sub s=rawFiniteStep g (u.sub s) (c.sub s) := by
  unfold rawFiniteStep
  simp only [Term.sub,rawTreeEntrySub,termSubRen,termRenSub,Term.upSub,termRen_comp,Term.ren]

variable {g : Nat} {Δ : List Kind} {Γ : List Ty}
theorem finiteRawStepExact (u : Tm g Δ Γ U) (c : Tm g Δ Γ CTy) :
    (finiteRawStep u c).term=rawFiniteStep g u.term c.term := by
  unfold finiteRawStep rawFiniteStep
  simp only [Tm.lam,rawTreeEntryExact,Tm.var,weakenPrefix,Tm.weak,Tm.rename,termRen_comp]

#print axioms rawTreeEntrySub
#print axioms rawFiniteStepSub
#print axioms finiteRawStepExact
end NativeLongAsk.IterativeCollapseTerms
