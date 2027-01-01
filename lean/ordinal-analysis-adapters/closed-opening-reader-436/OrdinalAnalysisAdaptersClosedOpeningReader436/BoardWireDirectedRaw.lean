import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardWireDirected
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders Checked

def oldPadRaw : {A : Form}→WireShape A→Term
 | _, .blank a=>padRaw a
 | _, .marked _=>.lam (.var 0)
 | .arr _a _b,.arr wa wb=>.lam (.lam (rawTick (rawLet
      (.app (.var 1) (.app (oldPadRaw wa) (.var 0)))
      (rawTick (.app (oldPadRaw wb) (.var 0))))))
 | .closed b,.closed _=>padRaw (.closed b)
 | .fold b,.fold _=>padRaw (.fold b)

theorem oldPadExact {A : Form} (w : WireShape A) (z : Nat) (h : A.fits z) :
    (padByShape w z h).term=oldPadRaw w := by
  induction w generalizing z with
  | blank a => exact padRawExact a z h
  | marked a => rfl
  | arr wa wb ia ib =>
    simp only [padByShape,oldPadRaw,Checked.lam,Checked.top,Checked.var,Checked.tick,
      Checked.letIn,Checked.app,Checked.appendEnv,Checked.weaken,Checked.draw,rawTick,rawLet,ia,ib]
  | closed wb => exact padRawExact _ z h
  | fold wb => exact padRawExact _ z h

theorem oldPadBlank (A : Form) : oldPadRaw (blankShape A)=padRaw A := by
  induction A with
  | out | slot | closed | fold => rfl
  | arr a b ia ib => simp [oldPadRaw,blankShape,padRaw,ia,ib]

theorem oldPadMarked (D B : Form) : oldPadRaw (markedShape D B)=padRaw B := by
  induction B with
  | out | slot | closed | fold => rfl
  | arr a b ia ib => simp [oldPadRaw,markedShape,padRaw,ia,ib,Form.plug]

def inputPadRaw {A : Form} (w : WireShape A) (dir : Bool) :=
 if dir then padRaw A else oldPadRaw w
def outputPadRaw {A : Form} (w : WireShape A) (dir : Bool) :=
 if dir then oldPadRaw w else padRaw A

def wireRawDir : {A : Form}→WireShape A→Bool→Term
 | _, .blank _,_ => .lam (rawTick (.var 0))
 | _, .marked a,_ => .lam (rawTick (.app (padRaw a) (.var 0)))
 | .arr _a _b,.arr wa wb,dir =>
    .lam (rawTick (.app (outputPadRaw (.arr wa wb) dir)
      (.lam (rawTick (rawLet
         (.app (.app (inputPadRaw (.arr wa wb) dir) (.var 1)) (.app (wireRawDir wa (!dir)) (.var 0)))
         (.app (wireRawDir wb dir) (.var 0)))))))
 | .closed b,.closed wb,dir =>
    .lam (rawTick (.app (padRaw (.closed b))
      (.gen (.lam (rawTick (rawLet
        (.app (.spec (.app (padRaw (.closed b)) (.var 1))) (.var 0))
        (.app (wireRawDir wb dir) (.var 0))))))))
 | .fold b,.fold wb,dir =>
    .lam (rawTick (.app (padRaw (.fold b))
      (.gen (.lam (rawTick (rawLet
        (.app (.spec (.app (padRaw (.fold b)) (.var 1))) (.var 0))
        (.app (wireRawDir wb dir) (.var 0))))))))

theorem wireRawDirExact {A : Form} (w : WireShape A) (dir : Bool) (z : Nat) (h : A.fits z) :
    (wireTermDir w dir z h).term=wireRawDir w dir := by
  induction w generalizing z dir with
  | blank=>rfl
  | marked a =>
    simp only [wireTermDir,wireRawDir,Checked.lam,Checked.top,Checked.var,Checked.tick,
      Checked.letIn,Checked.app,Checked.appendEnv,Checked.weaken,Checked.draw,rawTick,padRawExact]
  | arr wa wb ia ib =>
    cases dir <;> simp only [wireTermDir,wireRawDir,Checked.lam,Checked.top,Checked.var,Checked.tick,
      Checked.letIn,Checked.app,Checked.appendEnv,Checked.weaken,Checked.draw,rawTick,rawLet,
      inputPadRaw,outputPadRaw,Bool.false_eq_true,ite_false,ite_true,padRawExact,oldPadExact,ia,ib]
  | closed wb ih =>
    simp only [wireTermDir,wireRawDir,Checked.lam,Checked.top,Checked.var,Checked.tick,
      Checked.letIn,Checked.app,Checked.appendEnv,Checked.weaken,Checked.draw,Checked.gen,Checked.spec,
      rawTick,rawLet,padRawExact]
    erw [castTypeTerm,ih]
  | fold wb ih =>
    simp only [wireTermDir,wireRawDir,Checked.lam,Checked.top,Checked.var,Checked.tick,
      Checked.letIn,Checked.app,Checked.appendEnv,Checked.weaken,Checked.draw,Checked.gen,Checked.spec,
      rawTick,rawLet,padRawExact]
    erw [castTypeTerm,ih]

def wireConfigDir {A : Form} (w : WireShape A) (dir : Bool) (v : Value) (e : List Value) : Config :=
  .call (.lam (bodyRaw (wireRawDir w dir)) e) v .done

theorem wireDirLambda {A : Form} (w : WireShape A) (dir : Bool) :
    wireRawDir w dir=.lam (bodyRaw (wireRawDir w dir)) := by cases w <;> rfl

#print axioms wireRawDirExact
#print axioms oldPadMarked
end Aperture.Graded.Port.DirectReader
