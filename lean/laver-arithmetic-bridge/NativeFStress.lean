import NativeFRootStock
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
open Aperture.MarkerAddress
noncomputable section

def zeroF : NativeLongAsk.Term :=
  .gen .star (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0) (.var 0)))

theorem zeroFTyped (Γ : List FType) : FTyped Γ zeroF fCN := by
  exact .gen (.lam (a:=.arr (.var 0) (.var 0)) (.lam (a:=.var 0) (.var rfl)))

def tickF : NativeLongAsk.Term := .lam fCN.ty (.ask (.lam fCN.ty (.var 0)))

theorem tickFTyped (Γ : List FType) : FTyped Γ tickF (.arr fCN fCN) := by
  exact .lam (.ask (.lam (.var rfl)))

/-- Query for n, then run n additional asks. This is an actual closed
root, not a fixed-depth bound on admitted replies. -/
def stressF : NativeLongAsk.Term :=
  .ask (.lam fCN.ty (.app (.app (.spec (.var 0) fCN.ty) tickF) zeroF))

theorem stressFTyped : FTyped [] stressF fCN := by
  apply FTyped.ask
  apply FTyped.lam
  apply FTyped.app
  · apply FTyped.app
    · exact FTyped.spec (b:=.arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0))) (a:=fCN) (.var rfl)
    · exact tickFTyped _
  · exact zeroFTyped _

theorem stressFScoped : tmScoped 0 0 stressF := by
  simp [stressF,tickF,zeroF,tmScoped,tyScoped,FType.ty,fCN]

theorem stressFStock (qu : PR 1) :
    ∃ p : Pf, infer (Ctx.empty 2) p = some ⟨[],[WO (formula (beforeCodePR (canonicalI qu) (tmCode stressF)))]⟩ :=
  fRootStock _ _ stressFTyped stressFScoped qu

#print axioms stressFStock
end
end NativeLongAsk.FinitePlan.Numeric
