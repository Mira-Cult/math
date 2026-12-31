import PRAL2Bridge.PRPredicateRoster
import PRALogic.ModelAutomation.PackedRows

/-! Literal equality-check view of an arbitrary PR graph. Output is the
first numeric argument; the remaining arguments are the original
program inputs. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA.Object (Tm Fm)
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def graphValueCheck {k:Nat}(p:PR k):PR (k+1):=
  eqIf (.comp p (fun i=>.proj i.succ)) (.proj 0) (constant 1) .zero
theorem graphValueCheckIff {k:Nat}{M:Type}[Ops M][Model M](p:PR k)(xs:Fin (k+1)→M):
    eval (graphValueCheck p) xs=O↔eval p (fun i=>xs i.succ)=xs 0:=by
  classical
  unfold graphValueCheck
  rw [eqIfE',Equations.comp,constE,Equations.zero,Equations.proj]
  have eq:(fun i:Fin k=>eval (.proj i.succ : PR (k+1)) xs)=(fun i:Fin k=>xs i.succ):=by funext i;rw [Equations.proj]
  rw [eq]
  by_cases h:eval p (fun i=>xs i.succ)=xs 0
  · simp [h];rfl
  · simp [h,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]

def graphValueFormula {k:Nat}(p:PR k):Fm:=.eq (.op p (fun i=>.var i.succ.val)) (.var 0)

theorem graphValueCheckDerives {k:Nat}(p:PR k):
    Aperture.PRA.Object.Derives Aperture.PRA.Object.plain [] (.imp (graphValueFormula p) (predicateFormula (graphValueCheck p))):=by
  apply Aperture.PRA.Object.complete
  intro M _ _ _ ν _
  simp only [graphValueFormula,predicateFormula,programTm,Fm.holds,Tm.val,Tm.valSucc,Tm.valZero]
  exact (graphValueCheckIff p (fun i=>ν i.val)).mpr

theorem graphValueCheckReadDerives {k:Nat}(p:PR k):
    Aperture.PRA.Object.Derives Aperture.PRA.Object.plain [] (.imp (predicateFormula (graphValueCheck p)) (graphValueFormula p)):=by
  apply Aperture.PRA.Object.complete
  intro M _ _ _ ν _
  simp only [graphValueFormula,predicateFormula,programTm,Fm.holds,Tm.val,Tm.valSucc,Tm.valZero]
  exact (graphValueCheckIff p (fun i=>ν i.val)).mp

theorem graphValueCheckRead {k:Nat}(p:PR k)(ts:Fin k→Term)(out:Term):
    D T Γ (graph p ts out)↔D T Γ (graph (graphValueCheck p) (Fin.cases out ts) (.num 1)):=by
  let us:Fin (k+1)→Term:=Fin.cases out ts
  let ρ:=envTerms us
  have ep:∀ i:Fin (k+1),ρ i.val=us i:=by intro i;simp [ρ,envTerms,i.isLt]
  have ev:∀ i:Fin k,ρ i.succ.val=ts i:=fun i=>ep i.succ
  have e0:ρ 0=out:=ep 0
  have a:D T Γ (translate ρ (graphValueFormula p))↔D T Γ (graph p ts out):=by
    apply translateOpEqValues _ _ _ _ _ _ ?_ ?_
    · intro i;exact (termVar _ ρ _ Γ).mpr (by rw [ev];exact eqRefl _)
    · exact (termVar _ ρ _ Γ).mpr (by rw [e0];exact eqRefl _)
  have b:=predicateRead (T:=T) (Γ:=Γ) (graphValueCheck p) us
  have forward:D T [] (.imp (translate ρ (graphValueFormula p)) (translate ρ (predicateFormula (graphValueCheck p)))):=
    praLiteralTransfer (T:=T) (graphValueCheckDerives p) ρ
  have reverse:D T [] (.imp (translate ρ (predicateFormula (graphValueCheck p))) (translate ρ (graphValueFormula p))):=
    praLiteralTransfer (T:=T) (graphValueCheckReadDerives p) ρ
  exact ⟨fun h=>b.mp (mp (weaken forward (by simp)) (a.mpr h)),
    fun h=>a.mp (mp (weaken reverse (by simp)) (b.mpr h))⟩

#print axioms graphValueCheckRead
end L2Logic.ACA0.Context
