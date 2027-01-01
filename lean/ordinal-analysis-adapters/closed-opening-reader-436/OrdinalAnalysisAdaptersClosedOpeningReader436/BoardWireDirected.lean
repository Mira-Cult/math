import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardWireLeaves
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders Checked

/-- The old side of a marked stencil is abstract at a marked leaf.
The typed identity, not operand-shape padding, is used there. -/
def padByShape {A : Form} (w : WireShape A) (z : Nat) (h : A.fits z) :
    Checked [] (.arr (valueType A) (valueType A)) :=
 match w with
 | .blank a => pad a z h
 | .marked a => lam (valueTypePF a z h) (top (valueTypePF a z h))
 | @WireShape.arr a b wa wb =>
   let ha := ((Bool.and_eq_true _ _).mp h).1
   let hb := ((Bool.and_eq_true _ _).mp h).2
   let apf := valueTypePF a z ha
   let bpf := valueTypePF b z hb
   let fpf := valueTypePF (.arr a b) z h
   let arg : Checked [valueType a,valueType (.arr a b)] (valueType a) := top apf
   let f : Checked [valueType a,valueType (.arr a b)] (valueType (.arr a b)) := var 1 rfl fpf
   let farg := app (appendEnv (padByShape wa z ha) _) arg
   let result := app f farg
   let ret : Checked [valueType b,valueType a,valueType (.arr a b)] (valueType b) :=
     tick (app (appendEnv (padByShape wb z hb) _) (top bpf))
   lam fpf (lam apf (tick (letIn result ret)))
 | @WireShape.closed b wb => pad (.closed b) z h
 | @WireShape.fold b wb => pad (.fold b) z h

/-- Exact direction-aware wire compiler. Inverse argument uses
opposite direction. The source and target padding at marked leaf
shapes are distinct even though specialization has equal erased types. -/
def wireTermDir {A : Form} (w : WireShape A) (dir : Bool) (z : Nat) (h : A.fits z) :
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
   let x := app (appendEnv (wireTermDir wa (!dir) z ha) _) arg
   let f' := app (appendEnv (if dir then pad (.arr a b) z h else padByShape (.arr wa wb) z h) _) f
   let result := app f' x
   let ret := app (appendEnv (wireTermDir wb dir z hb) [B,A,F]) (top bpf)
   let lamValue := lam apf (tick (letIn result ret))
   lam fpf (tick (app (appendEnv (if dir then padByShape (.arr wa wb) z h else pad (.arr a b) z h) _) lamValue))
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
   let ret : Checked [B,.var 0,U.rename Nat.succ] B := app (appendEnv (wireTermDir wb dir 1 h) _) (top bpf)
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
   let ret : Checked [B,.var 0,U.rename Nat.succ] B := app (appendEnv (wireTermDir wb dir 1 hb) _) (top bpf)
   let poly := gen (Γ:=[U]) (A:=.arr (.var 0) B) ⟨by change 0<1; omega,bc⟩ (lam trivial (tick (letIn (app f' d) ret)))
   lam upf (tick (app (appendEnv (pad (.fold b) z h) _) poly))

#print axioms padByShape
#print axioms wireTermDir
end Aperture.Graded.Port.DirectReader
