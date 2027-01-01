import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardPhysicalCompose
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

def rawTick (t : Term) := Term.app (.lam t.weaken) .draw
def rawLet (t u : Term) := Term.app (.lam u) t

def padRaw : Form→Term
 | .out | .slot _ => .lam (.var 0)
 | .arr a b => .lam (.lam (rawTick (rawLet
       (.app (.var 1) (.app (padRaw a) (.var 0)))
       (rawTick (.app (padRaw b) (.var 0))))))
 | .closed b | .fold b => .lam (.gen (.lam (rawTick (rawLet
       (.app (.spec (.var 1)) (.var 0))
       (rawTick (.app (padRaw b) (.var 0)))))))

theorem castTypeTerm {Γ : List Ty} {A B : Ty} (h : A=B) (x : Checked Γ A) :
    (castType h x).term=x.term := by subst B; rfl

theorem padRawExact (A : Form) (z : Nat) (h : A.fits z) :
    (pad A z h).term=padRaw A := by
  induction A generalizing z with
  | out | slot => rfl
  | arr a b ia ib =>
    simp only [pad,padRaw,Checked.lam,Checked.app,Checked.appendEnv,Checked.tick,
      Checked.letIn,Checked.weaken,Checked.top,Checked.var,Checked.draw,rawTick,rawLet,ia,ib]
  | closed b ih =>
    simp only [pad,padRaw,Checked.lam,Checked.app,Checked.appendEnv,Checked.tick,
      Checked.letIn,Checked.weaken,Checked.top,Checked.var,Checked.gen,Checked.spec,
      Checked.draw,rawTick,rawLet]
    erw [castTypeTerm,ih]
  | fold b ih =>
    simp only [pad,padRaw,Checked.lam,Checked.app,Checked.appendEnv,Checked.tick,
      Checked.letIn,Checked.weaken,Checked.top,Checked.var,Checked.gen,Checked.spec,
      Checked.draw,rawTick,rawLet]
    erw [castTypeTerm,ih]

#print axioms padRawExact
end Aperture.Graded.Port.DirectReader
