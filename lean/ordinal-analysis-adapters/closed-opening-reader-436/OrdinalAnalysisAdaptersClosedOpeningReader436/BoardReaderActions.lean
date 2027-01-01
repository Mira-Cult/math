import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardReaderContext
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders Checked

/-- Explicit let/Second/Call template for every Feed branch. -/
def feedTerm {Γ : List Ty} (A D : Form) (z : Nat)
    (ha : A.fits z) (hd : D.fits z)
    (f : Checked Γ (valueType (.arr D A))) (x : Checked Γ (valueType D)) :
    Checked Γ (valueType A) :=
 let F := valueType (.arr D A)
 let D' := valueType D
 let pfF := valueTypePF (.arr D A) z (by simp [Form.fits,ha,hd])
 let pfD := valueTypePF D z hd
 let body : Checked (D'::F::Γ) (valueType A) :=
   app (app (appendEnv (pad (.arr D A) z (by simp [Form.fits,ha,hd])) _)
      (var 1 rfl pfF)) (top pfD)
 letIn f (tick (letIn (x.weaken F) body))

def bindArrow {Γ : List Ty} (A B : Form) (z : Nat)
    (ha : A.fits z) (hb : B.fits z)
    (body : Checked (valueType A::Γ) (valueType B)) :
    Checked Γ (valueType (.arr A B)) :=
 app (appendEnv (pad (.arr A B) z (by simp [Form.fits,ha,hb])) _)
     (lam (valueTypePF A z ha) (tick body))

/-- The binder-body computation already takes the correctly shifted
live captures; its outer dummy value establishes the bound type
dictionary, never an older type dependency. -/
def bindClosed {Γ : List Ty} (B : Form) (z : Nat) (hb : B.fits 1)
    (body : Checked (.var 0::Γ.map (Ty.rename Nat.succ)) (valueType B)) :
    Checked Γ (valueType (.closed B)) :=
 app (appendEnv (pad (.closed B) z hb) _)
    (gen (A:=.arr (.var 0) (valueType B)) ⟨by change 0<1; omega,valueTypeClosed _ _ hb⟩
     (lam trivial (tick body)))

def bindFold {Γ : List Ty} (B : Form) (z : Nat) (hb : B.fits 1) (hp : B.plain)
    (body : Checked (.var 0::Γ.map (Ty.rename Nat.succ)) (valueType B)) :
    Checked Γ (valueType (.fold B)) :=
 app (appendEnv (pad (.fold B) z (by simp [Form.fits,hb,hp])) _)
    (gen (A:=.arr (.var 0) (valueType B)) ⟨by change 0<1; omega,valueTypeClosed _ _ hb⟩
     (lam trivial (tick body)))

theorem instantiatedBody (B D : Form) (h : B.fits 1) :
    (Ty.arr (.var 0) (valueType B)).instantiate (valueType D) =
      Ty.arr (valueType D) (valueType (Form.plug D B)) := by
  change Ty.arr (valueType D) ((valueType B).instantiate (valueType D)) = _
  rw [plugValueType _ _ h]

/-- Opening after a specialization, before its independently generated
wire.  The type equality is actual Form.plug, not a coercion assumed
from the paper semantics. -/
def openingTerm {Γ : List Ty} (B D : Form) (z : Nat)
    (hb : B.fits 1) (hd : D.fits z) (hp : (Form.plug D B).fits z)
    (f : Checked Γ (.all (.arr (.var 0) (valueType B))))
    (dd : Checked Γ (valueType D)) : Checked Γ (valueType (Form.plug D B)) :=
 let eq := instantiatedBody B D hb
 let pf : (Ty.arr (.var 0) (valueType B)).instantiate (valueType D) |>.parameterFree :=
   eq.symm ▸ ⟨valueTypePF D z hd,valueTypePF (Form.plug D B) z hp⟩
 app (castType eq (spec (valueType D) (valueTypePF D z hd) pf f)) dd

def sealClosed {Γ : List Ty} (B D : Form) (z : Nat)
    (hb : B.fits 1) (hd : D.fits z) (hp : (Form.plug D B).fits z)
    (f : Checked Γ (valueType (.closed B))) (dd : Checked Γ (valueType D)) :
    Checked Γ (valueType (Form.plug D B)) :=
 let pf := valueTypePF (.closed B) z hb
 let F := valueType (.closed B)
 let guarded := app (appendEnv (pad (.closed B) z hb) _) (top pf)
 let opened := openingTerm B D z hb hd hp guarded (dd.weaken F)
 let body := tick (app (appendEnv (wireTerm (markedShape D B) z hp) _) opened)
 letIn f body

def sealFold {Γ : List Ty} (B D : Form) (z : Nat)
    (hb : B.fits 1) (hpB : B.plain) (hd : D.fits z) (hp : (Form.plug D B).fits z)
    (f : Checked Γ (valueType (.fold B))) (dd : Checked Γ (valueType D)) :
    Checked Γ (valueType (Form.plug D B)) :=
 let hf : (Form.fold B).fits z := by simp [Form.fits,hb,hpB]
 let pf := valueTypePF (.fold B) z hf
 let F := valueType (.fold B)
 let guarded := app (appendEnv (pad (.fold B) z hf) _) (top pf)
 let opened := openingTerm B D z hb hd hp guarded (dd.weaken F)
 let body := tick (app (appendEnv (wireTerm (markedShape D B) z hp) _) opened)
 letIn f body

def predecessor {Γ : List Ty} (n : Checked Γ .nat) : Checked Γ .nat :=
 recur n (num 0) (lam trivial (lam trivial (var 1 rfl trivial)))

def selectList {Γ : List Ty} {A : Ty} (n : Checked Γ .nat)
    (xs : List (Checked Γ A)) (fallback : Checked Γ A) : Checked Γ A :=
 match xs with
 | [] => fallback
 | x::xs => ifZero n x (selectList (predecessor n) xs fallback)

/-- A single actual draw selects a not-pre-evaluated finite branch.
A build digit can be mapped to its finite representative index
by the simulation, without requiring target primitives to inspect
proofs or physical state codes. -/
def chooseMenu {Γ : List Ty} {A : Ty} (xs : List (Checked Γ A))
    (fallback : Checked Γ A) : Checked Γ A :=
 letIn draw (selectList (top trivial) (xs.map fun e=>e.weaken .nat) (fallback.weaken .nat))

#print axioms feedTerm
#print axioms bindArrow
#print axioms bindClosed
#print axioms bindFold
#print axioms openingTerm
#print axioms sealClosed
#print axioms sealFold
#print axioms chooseMenu
end Aperture.Graded.Port.DirectReader
