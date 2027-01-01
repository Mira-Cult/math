import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardReaderCombinators
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders Checked

/-- The specialization's output form carries the entire operand at a
marked leaf. Under a binder all further leaves are blank. -/
inductive WireShape : Form → Type
 | blank (A : Form) : WireShape A
 | marked (D : Form) : WireShape D
 | arr {a b : Form} : WireShape a → WireShape b → WireShape (.arr a b)
 | closed {b : Form} : WireShape b → WireShape (.closed b)
 | fold {b : Form} : WireShape b → WireShape (.fold b)

def blankShape : (A : Form) → WireShape A
 | .out => .blank .out
 | .slot i => .blank (.slot i)
 | .arr a b => .arr (blankShape a) (blankShape b)
 | .closed b => .closed (blankShape b)
 | .fold b => .fold (blankShape b)

def markedShape (D : Form) : (B : Form) → WireShape (Form.plug D B)
 | .out => .blank .out
 | .slot _ => .marked D
 | .arr a b => .arr (markedShape D a) (markedShape D b)
 | .closed b => .closed (blankShape b)
 | .fold b => .fold (blankShape b)

def wireTerm {A : Form} (w : WireShape A) (z : Nat) (h : A.fits z) :
    Checked [] (.arr (valueType A) (valueType A)) :=
 match w with
 | .blank a =>
   let pf := valueTypePF a z h
   lam pf (tick (top pf))
 | .marked a =>
   let pf := valueTypePF a z h
   lam pf (tick (app (appendEnv (pad a z h) _) (top pf)))
 | @WireShape.arr a b wa wb =>
   let A := valueType a
   let B := valueType b
   let F := Ty.arr A B
   let ha := ((Bool.and_eq_true _ _).mp h).1
   let hb := ((Bool.and_eq_true _ _).mp h).2
   let apf := valueTypePF a z ha
   let bpf := valueTypePF b z hb
   let fpf := valueTypePF (.arr a b) z h
   let arg : Checked [A,F] A := top apf
   let f : Checked [A,F] F := var 1 rfl fpf
   let x := app (appendEnv (wireTerm wa z ha) _) arg
   let f' := app (appendEnv (pad (.arr a b) z h) _) f
   let result := app f' x
   let ret := app (appendEnv (wireTerm wb z hb) [B,A,F]) (top bpf)
   let lamValue := lam apf (tick (letIn result ret))
   lam fpf (tick (app (appendEnv (pad (.arr a b) z h) _) lamValue))
 | @WireShape.closed b wb =>
   let U := valueType (.closed b)
   let B := valueType b
   let upf := valueTypePF (.closed b) z h
   let bpf := valueTypePF b 1 h
   let bc := valueTypeClosed b 1 h
   let Uc := valueTypeClosed (.closed b) 0 h
   let eq : U.rename Nat.succ=U := renameClosed U 0 Uc _ (by omega)
   let f : Checked [.var 0,U.rename Nat.succ] U :=
     var 1 (by simp only [List.getElem?_cons_succ,List.getElem?_cons_zero]; rw [eq]) upf
   let f := app (appendEnv (pad (.closed b) z h) _) f
   let e : (Ty.arr (.var 0) B).instantiate (.var 0) = Ty.arr (.var 0) B :=
     substClosed (Ty.arr (.var 0) B) 1 ⟨by change 0<1; omega,bc⟩ _
      (by intro i hi; cases i with | zero => rfl | succ i => omega)
   let f' := castType e (spec (.var 0) trivial (e.symm ▸ (show (Ty.arr (.var 0) B).parameterFree from ⟨trivial,bpf⟩)) f)
   let d : Checked [.var 0,U.rename Nat.succ] (.var 0) := top trivial
   let ret : Checked [B,.var 0,U.rename Nat.succ] B := app (appendEnv (wireTerm wb 1 h) _) (top bpf)
   let poly := gen (Γ:=[U]) (A:=.arr (.var 0) B) ⟨by change 0<1; omega,bc⟩ (lam trivial (tick (letIn (app f' d) ret)))
   lam upf (tick (app (appendEnv (pad (.closed b) z h) _) poly))
 | @WireShape.fold b wb =>
   let hb := ((Bool.and_eq_true _ _).mp h).1
   let U := valueType (.fold b)
   let B := valueType b
   let upf := valueTypePF (.fold b) z h
   let bpf := valueTypePF b 1 hb
   let bc := valueTypeClosed b 1 hb
   let Uc := valueTypeClosed (.fold b) 0 h
   let eq : U.rename Nat.succ=U := renameClosed U 0 Uc _ (by omega)
   let f : Checked [.var 0,U.rename Nat.succ] U :=
     var 1 (by simp only [List.getElem?_cons_succ,List.getElem?_cons_zero]; rw [eq]) upf
   let f := app (appendEnv (pad (.fold b) z h) _) f
   let e : (Ty.arr (.var 0) B).instantiate (.var 0) = Ty.arr (.var 0) B :=
     substClosed (Ty.arr (.var 0) B) 1 ⟨by change 0<1; omega,bc⟩ _
      (by intro i hi; cases i with | zero => rfl | succ i => omega)
   let f' := castType e (spec (.var 0) trivial (e.symm ▸ (show (Ty.arr (.var 0) B).parameterFree from ⟨trivial,bpf⟩)) f)
   let d : Checked [.var 0,U.rename Nat.succ] (.var 0) := top trivial
   let ret : Checked [B,.var 0,U.rename Nat.succ] B := app (appendEnv (wireTerm wb 1 hb) _) (top bpf)
   let poly := gen (Γ:=[U]) (A:=.arr (.var 0) B) ⟨by change 0<1; omega,bc⟩ (lam trivial (tick (letIn (app f' d) ret)))
   lam upf (tick (app (appendEnv (pad (.fold b) z h) _) poly))

#print axioms blankShape
#print axioms markedShape
#print axioms wireTerm
end Aperture.Graded.Port.DirectReader
