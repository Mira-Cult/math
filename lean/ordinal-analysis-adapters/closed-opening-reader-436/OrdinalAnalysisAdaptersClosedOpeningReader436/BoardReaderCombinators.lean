import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardReaderTypes
import ParameterFreeReaders.ChronologicalCPS
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders

structure Checked (Γ : List Ty) (A : Ty) where
 term : Term
 typed : Typed Γ term A

namespace Checked
variable {Γ : List Ty} {A B : Ty}
def num (n : Nat) : Checked Γ .nat := ⟨.num n,.num⟩
def draw : Checked Γ .nat := ⟨.draw,.draw⟩
def var (i : Nat) (h : Γ[i]?=some A) (pf : A.parameterFree) : Checked Γ A := ⟨.var i,.var h pf⟩
def top (pf : A.parameterFree) : Checked (A::Γ) A := var 0 rfl pf
def lam (pf : A.parameterFree) (b : Checked (A::Γ) B) : Checked Γ (.arr A B) :=
 ⟨.lam b.term,.lam pf b.typed⟩
def app (f : Checked Γ (.arr A B)) (x : Checked Γ A) : Checked Γ B :=
 ⟨.app f.term x.term,.app f.typed x.typed⟩
def letIn (x : Checked Γ A) (b : Checked (A::Γ) B) : Checked Γ B := app (lam x.typed.parameterFree b) x
def weaken (x : Checked Γ A) (B : Ty) : Checked (B::Γ) A := ⟨x.term.weaken,x.typed.weakenTerm B⟩
def tick (x : Checked Γ A) : Checked Γ A := letIn draw (x.weaken .nat)
def gen (hc : A.closedAt 1) (x : Checked (Γ.map (Ty.rename Nat.succ)) A) : Checked Γ (.all A) :=
 ⟨.gen x.term,.gen hc x.typed⟩
def spec (D : Ty) (hd : D.parameterFree) (hr : (A.instantiate D).parameterFree)
    (x : Checked Γ (.all A)) : Checked Γ (A.instantiate D) := ⟨.spec x.term,.spec hd hr x.typed⟩
def appendEnv (x : Checked [] A) (Γ : List Ty) : Checked Γ A := ⟨x.term,x.typed.closedInContext Γ⟩
def castType {A B : Ty} (h : A=B) (x : Checked Γ A) : Checked Γ B := h ▸ x
def castEnv {Γ Δ : List Ty} (h : Γ=Δ) (x : Checked Γ A) : Checked Δ A := h ▸ x
def recur (n : Checked Γ .nat) (z : Checked Γ A) (s : Checked Γ (.arr .nat (.arr A A))) : Checked Γ A :=
 ⟨.recur n.term z.term s.term,.recur n.typed z.typed s.typed⟩
def prim (c : Nat) (x y : Checked Γ .nat) : Checked Γ .nat := ⟨.prim c x.term y.term,.prim x.typed y.typed⟩

/-- Select a delayed value and force only that thunk. The numeric
condition is zero versus nonzero. -/
def ifZero (n : Checked Γ .nat) (z s : Checked Γ A) : Checked Γ A :=
 let Z := lam (A:=.nat) trivial (z.weaken .nat)
 let S := lam (A:=.nat) trivial (s.weaken .nat)
 let f := lam (A:=.nat) trivial
   (lam (A:=.arr .nat A) ⟨trivial,z.typed.parameterFree⟩
    ((S.weaken .nat).weaken (.arr .nat A)))
 app (recur n Z f) (num 0)

end Checked

open Checked

def defaultVal (A : Form) (z : Nat) (h : A.fits z)
    (Γ : List Ty) (D : (i : Fin z) → Checked Γ (.var i.val)) :
    Checked Γ (valueType A) :=
 match A with
 | .out => lam trivial (num 0)
 | .slot i => D ⟨i,of_decide_eq_true h⟩
 | .arr a b =>
   let ha := ((Bool.and_eq_true _ _).mp h).1
   let hb := ((Bool.and_eq_true _ _).mp h).2
   lam (valueTypePF a z ha) (defaultVal b z hb _ (fun i=> (D i).weaken (valueType a)))
 | .closed b =>
   gen ⟨by change 0<1; omega,valueTypeClosed b 1 h⟩
    (lam trivial (defaultVal b 1 h _ (fun i => castType (by have hi:=i.isLt; congr 1; omega) (top trivial))))
 | .fold b =>
   let hb := ((Bool.and_eq_true _ _).mp h).1
   gen ⟨by change 0<1; omega,valueTypeClosed b 1 hb⟩
    (lam trivial (defaultVal b 1 hb _ (fun i => castType (by have hi:=i.isLt; congr 1; omega) (top trivial))))

/-- Guard padding is a finite value-to-value operator. Every actual
call/opening of a positive guard is paid by two ticks around the
inner elimination. A private block needs only the first tick. -/
def pad (A : Form) (z : Nat) (h : A.fits z) :
    Checked [] (.arr (valueType A) (valueType A)) :=
 match A with
 | .out => lam (valueTypePF .out z h) (top (valueTypePF .out z h))
 | .slot i => lam trivial (top trivial)
 | .arr a b =>
   let ha := ((Bool.and_eq_true _ _).mp h).1
   let hb := ((Bool.and_eq_true _ _).mp h).2
   let apf := valueTypePF a z ha
   let bpf := valueTypePF b z hb
   let fpf := valueTypePF (.arr a b) z h
   let arg : Checked [valueType a,valueType (.arr a b)] (valueType a) := top apf
   let f : Checked [valueType a,valueType (.arr a b)] (valueType (.arr a b)) := var 1 rfl fpf
   let farg := app (appendEnv (pad a z ha) _) arg
   let result := app f farg
   let ret : Checked [valueType b,valueType a,valueType (.arr a b)] (valueType b) :=
     tick (app (appendEnv (pad b z hb) _) (top bpf))
   lam fpf (lam apf (tick (letIn result ret)))
 | .closed b =>
   let U := valueType (.closed b)
   let B := valueType b
   let upf := valueTypePF (.closed b) z h
   let bpf := valueTypePF b 1 h
   let bc := valueTypeClosed b 1 h
   let Uc := valueTypeClosed (.closed b) 0 h
   let eq : U.rename Nat.succ=U := renameClosed U 0 Uc _ (by omega)
   let f : Checked [.var 0,U.rename Nat.succ] U := var 1 (by simp only [List.getElem?_cons_succ,List.getElem?_cons_zero]; rw [eq]) upf
   let e : (Ty.arr (.var 0) B).instantiate (.var 0) = Ty.arr (.var 0) B :=
     substClosed (Ty.arr (.var 0) B) 1 ⟨by change 0<1; omega,bc⟩ _ (by intro i hi; cases i with | zero => rfl | succ i => omega)
   let f' := castType e (spec (.var 0) trivial (e.symm ▸ (show (Ty.arr (.var 0) B).parameterFree from ⟨trivial,bpf⟩)) f)
   let d : Checked [.var 0,U.rename Nat.succ] (.var 0) := top trivial
   let ret : Checked [B,.var 0,U.rename Nat.succ] B := tick (app (appendEnv (pad b 1 h) _) (top bpf))
   lam upf (gen (A:=.arr (.var 0) B) ⟨by change 0<1;omega,bc⟩ (lam trivial (tick (letIn (app f' d) ret))))
 | .fold b =>
   let hb := ((Bool.and_eq_true _ _).mp h).1
   let U := valueType (.fold b)
   let B := valueType b
   let upf := valueTypePF (.fold b) z h
   let bpf := valueTypePF b 1 hb
   let bc := valueTypeClosed b 1 hb
   let Uc := valueTypeClosed (.fold b) 0 h
   let eq : U.rename Nat.succ=U := renameClosed U 0 Uc _ (by omega)
   let f : Checked [.var 0,U.rename Nat.succ] U := var 1 (by simp only [List.getElem?_cons_succ,List.getElem?_cons_zero]; rw [eq]) upf
   let e : (Ty.arr (.var 0) B).instantiate (.var 0) = Ty.arr (.var 0) B :=
     substClosed (Ty.arr (.var 0) B) 1 ⟨by change 0<1; omega,bc⟩ _ (by intro i hi; cases i with | zero => rfl | succ i => omega)
   let f' := castType e (spec (.var 0) trivial (e.symm ▸ (show (Ty.arr (.var 0) B).parameterFree from ⟨trivial,bpf⟩)) f)
   let d : Checked [.var 0,U.rename Nat.succ] (.var 0) := top trivial
   let ret : Checked [B,.var 0,U.rename Nat.succ] B := tick (app (appendEnv (pad b 1 hb) _) (top bpf))
   lam upf (gen (A:=.arr (.var 0) B) ⟨by change 0<1;omega,bc⟩ (lam trivial (tick (letIn (app f' d) ret))))

#print axioms Checked.ifZero
#print axioms defaultVal
#print axioms pad
end Aperture.Graded.Port.DirectReader
