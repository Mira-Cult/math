import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardGuardInstances
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

def wireRaw : {A : Form}→WireShape A→Term
 | _, .blank _ => .lam (rawTick (.var 0))
 | _, .marked a => .lam (rawTick (.app (padRaw a) (.var 0)))
 | .arr a b,.arr wa wb =>
    .lam (rawTick (.app (padRaw (.arr a b))
      (.lam (rawTick (rawLet
         (.app (.app (padRaw (.arr a b)) (.var 1)) (.app (wireRaw wa) (.var 0)))
         (.app (wireRaw wb) (.var 0)))))))
 | .closed b,.closed wb =>
    .lam (rawTick (.app (padRaw (.closed b))
      (.gen (.lam (rawTick (rawLet
        (.app (.spec (.app (padRaw (.closed b)) (.var 1))) (.var 0))
        (.app (wireRaw wb) (.var 0))))))))
 | .fold b,.fold wb =>
    .lam (rawTick (.app (padRaw (.fold b))
      (.gen (.lam (rawTick (rawLet
        (.app (.spec (.app (padRaw (.fold b)) (.var 1))) (.var 0))
        (.app (wireRaw wb) (.var 0))))))))

theorem wireRawExact {A : Form} (w : WireShape A) (z : Nat) (h : A.fits z) :
    (wireTerm w z h).term=wireRaw w := by
  induction w generalizing z with
  | blank a => rfl
  | marked a =>
    simp only [wireTerm,wireRaw,Checked.lam,Checked.top,Checked.var,Checked.tick,
      Checked.letIn,Checked.app,Checked.appendEnv,Checked.weaken,Checked.draw,rawTick,padRawExact]
  | arr wa wb ia ib =>
    simp only [wireTerm,wireRaw,Checked.lam,Checked.top,Checked.var,Checked.tick,
      Checked.letIn,Checked.app,Checked.appendEnv,Checked.weaken,Checked.draw,rawTick,rawLet,
      padRawExact,ia,ib]
  | closed wb ih =>
    simp only [wireTerm,wireRaw,Checked.lam,Checked.top,Checked.var,Checked.tick,
      Checked.letIn,Checked.app,Checked.appendEnv,Checked.weaken,Checked.draw,Checked.gen,Checked.spec,
      rawTick,rawLet,padRawExact]
    erw [castTypeTerm,ih]
  | fold wb ih =>
    simp only [wireTerm,wireRaw,Checked.lam,Checked.top,Checked.var,Checked.tick,
      Checked.letIn,Checked.app,Checked.appendEnv,Checked.weaken,Checked.draw,Checked.gen,Checked.spec,
      rawTick,rawLet,padRawExact]
    erw [castTypeTerm,ih]

#print axioms wireRawExact
end Aperture.Graded.Port.DirectReader
