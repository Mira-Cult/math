import GradedClocks.Realization.CPS.Primitive
import ParameterFreeReadersPhysical.ChurchErase
import ParameterFreeReadersPhysical.ScopedAnnotation

namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.Port Aperture.Bridge Aperture.Pure.LazyCPS
set_option autoImplicit false
set_option linter.unusedSimpArgs false
local infixl:65 " @@" => IR.app
local infixr:55 " ⇒ " => Form.arr

/-- Deterministic fresh names from binder depth. These terms use
the actual Form annotations, including the stored numeral marker. -/
def numIRBody (d : Nat) : Nat→IR
  | 0 => .var (d+1) X
  | n+1 => .var d (X⇒X) @@ numIRBody d n


def numIR (d n : Nat) : IR :=
  .gen true (.lam d (X⇒X) (.lam (d+1) X (numIRBody d n)))

def succIR (d : Nat) : IR :=
  .lam d N (.gen true (.lam (d+1) (X⇒X) (.lam (d+2) X
    (.var (d+1) (X⇒X) @@ (.spec (.var d N) X @@ .var (d+1) (X⇒X) @@ .var (d+2) X)))))

/-- Actual generic homogeneous continuation loop, specialized by the
annotated accumulator form. The current nested let binds count,
base, step at names d,d+1,d+2. -/
def loopIR (A : Form) (d : Nat) : IR :=
  let Q := N⇒A⇒A
  let step := .lam (d+3) Q (.lam (d+4) N (.lam (d+5) A
    (.var (d+3) Q @@ (succIR (d+6) @@ .var (d+4) N) @@
      (.var (d+2) (N⇒A⇒A) @@ .var (d+4) N @@ .var (d+5) A))))
  let base := .lam (d+3) N (.lam (d+4) A (.var (d+4) A))
  .spec (.var d N) Q @@ step @@ base @@ numIR (d+3) 0 @@ .var (d+1) A

abbrev IRArg (n : Nat) := Fin n→Nat→IR

def irStepArgs {n : Nat} (xs : IRArg (n+1)) (base d : Nat) : IRArg (n+2) :=
  Fin.cases (fun _=>.var (base+d+3) N)
    (Fin.cases (fun _=>.var (base+d+2) N) (fun i k=>xs i.succ (d+4+k)))

/-- Primitive-recursive Church compiler in the actual annotated
intermediate language. base is the ambient naming depth; d is
the current additional number of binders. -/
def prIR {n : Nat} : PR n→IRArg n→Nat→Nat→IR
  | .zero,_,base,d => numIR (base+d) 0
  | .succ,xs,base,d => succIR (base+d) @@ xs 0 d
  | .proj i,xs,_,d => xs i d
  | .comp f as,xs,base,d => prIR f (fun i k=>prIR (as i) xs base k) base d
  | .recN b s,xs,base,d =>
    let D := base+d
    let step := .lam (D+2) N (.lam (D+3) N (prIR s (irStepArgs xs base d) (D+4) 0))
    (.lam D N ((.lam (D+1) N ((.lam (D+2) (N⇒N⇒N) (loopIR N D)) @@ step)) @@
      prIR b (fun i k=>xs i.succ k) base (d+1))) @@ xs 0 d

theorem namesAtSucc (n : Nat) : namesAt (n+1)=n::namesAt n := rfl

theorem findNameAt (d j : Nat) (h : j<d) :
    findName j (namesAt d)=some (d-1-j) := by
  have he := namesAtFind (n:=d) (i:=d-1-j) (by omega)
  rw [show d-1-(d-1-j)=j by omega] at he
  exact he

theorem eraseVarAt (d j : Nat) (a : Form) (h : j<d) :
    eraseCBV (namesAt d) (.var j a)=some (.var (d-1-j)) := by
  have he := namesAtFind (n:=d) (i:=d-1-j) (by omega)
  rw [show d-1-(d-1-j)=j by omega] at he
  simp [eraseCBV,he]

theorem numBodyForm (d n : Nat) : (numIRBody d n).form=X := by
  induction n with
  | zero=>rfl
  | succ n ih=>rfl

theorem numIRForm (d n : Nat) : (numIR d n).form=N := by
  simp [numIR,IR.form,numBodyForm,Form.numeral]

theorem succIRForm (d : Nat) : (succIR d).form=N⇒N := rfl

theorem loopIRForm (a : Form) (d : Nat) : (loopIR a d).form=a := rfl

theorem prIRForm {n : Nat} (p : PR n) :
    ∀ (xs : IRArg n) base d, (∀ i k, (xs i k).form=N) → (prIR p xs base d).form=N := by
  induction p with
  | zero => intros; exact numIRForm _ _
  | succ => intros; rfl
  | proj i => intro xs base d h; exact h _ _
  | comp f as ihf iha => intro xs base d h; exact ihf _ _ _ (fun i k=>iha i xs base k h)
  | recN b s ihb ihs => intros; rfl

theorem numBodyErase (d n : Nat) :
    eraseCBV (namesAt (d+2)) (numIRBody d n)=some (numeralBody n) := by
  induction n with
  | zero =>
    rw [numIRBody,eraseVarAt _ _ _ (by omega)]
    congr 2
    omega
  | succ n ih =>
    simp (disch := omega) [numIRBody,numeralBody,eraseCBV,findNameAt,ih,
      show d+2-1-d=1 by omega]

theorem numIRErase (d n : Nat) :
    eraseCBV (namesAt d) (numIR d n)=some (Aperture.Pure.LazyCPS.numeral n) := by
  simp [numIR,Aperture.Pure.LazyCPS.numeral,eraseCBV,← namesAtSucc,numBodyErase]

theorem succIRErase (d : Nat) :
    eraseCBV (namesAt d) (succIR d)=some succTerm := by
  simp (disch := omega) [succIR,succTerm,eraseCBV,← namesAtSucc,findNameAt,
    show d+3-1-d=2 by omega,show d+3-1-(d+1)=1 by omega,show d+3-1-(d+2)=0 by omega]

theorem loopIRErase (a : Form) (d : Nat) :
    eraseCBV (namesAt (d+3)) (loopIR a d)=some loopTerm := by
  simp (disch := omega) [loopIR,loopTerm,loopStep,loopBody,loopBase,eraseCBV,← namesAtSucc,
    findNameAt,succIRErase,numIRErase,
    show d+3-1-d=2 by omega,show d+3-1-(d+1)=1 by omega,
    show d+6-1-(d+3)=2 by omega,show d+6-1-(d+4)=1 by omega,
    show d+6-1-(d+5)=0 by omega,show d+6-1-(d+2)=3 by omega,
    show d+5-1-(d+4)=0 by omega]

def IRSyntaxRel {n : Nat} (base : Nat) (xs : IRArg n) (as : Arg n) : Prop :=
  ∀ i k, eraseCBV (namesAt (base+k)) (xs i k)=some (as i k)

theorem irStepArgsRel {n : Nat} {base d : Nat} {xs : IRArg (n+1)} {as : Arg (n+1)}
    (h : IRSyntaxRel base xs as) :
    IRSyntaxRel (base+d+4) (irStepArgs xs base d) (stepArgs as d) := by
  intro i k
  refine Fin.cases ?_ (fun i=>Fin.cases ?_ ?_ i) i
  · simp only [irStepArgs,stepArgs,Fin.cases_zero]
    rw [eraseVarAt _ _ _ (by omega)]
    congr 2; omega
  · simp only [irStepArgs,stepArgs,Fin.cases_succ,Fin.cases_zero]
    rw [eraseVarAt _ _ _ (by omega)]
    congr 2; omega
  · intro i
    simpa only [irStepArgs,stepArgs,Fin.cases_succ,Nat.add_assoc] using h i.succ (d+4+k)

theorem prIRErase {n : Nat} (p : PR n) :
    ∀ (base : Nat) (xs : IRArg n) (as : Arg n), IRSyntaxRel base xs as →
      ∀ d, eraseCBV (namesAt (base+d)) (prIR p xs base d)=some (prExpr p as d) := by
  induction p with
  | zero => intros; exact numIRErase _ _
  | succ =>
    intro base xs as h d
    simp [prIR,prExpr,eraseCBV,succIRErase,h 0 d]
  | proj i => intro base xs as h d; exact h _ _
  | comp f ps ihf ihps =>
    intro base xs as h d
    exact ihf base _ _ (fun i k=>ihps i base xs as h k) d
  | recN b s ihb ihs =>
    intro base xs as h d
    have hb := ihb base (fun i k=>xs i.succ k) (fun i k=>as i.succ k)
      (fun i k=>h i.succ k) (d+1)
    have hs := ihs (base+d+4) _ _ (irStepArgsRel (d:=d) h) 0
    simp only [Nat.add_zero] at hs
    rw [← Nat.add_assoc] at hb
    simp [prIR,prExpr,eraseCBV,← namesAtSucc,loopIRErase,h 0 d,hs,hb]

#print axioms prIRForm
#print axioms prIRErase
end ParameterFreeReaders.PhysicalPlacement
