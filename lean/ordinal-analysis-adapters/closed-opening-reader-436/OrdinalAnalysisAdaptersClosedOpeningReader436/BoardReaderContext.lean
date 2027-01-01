import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardReaderPort
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders Checked

/-- Close an open body by lambdas over the finite typed environment.
Lambdas are consumed in reverse context-list order. -/
def abstractType : List Ty → Ty → Ty
 | [], A => A
 | a::as, A => abstractType as (.arr a A)

def closeEnv (Γ : List Ty) {A : Ty} (pf : ∀ a∈Γ,a.parameterFree)
    (e : Checked Γ A) : Checked [] (abstractType Γ A) :=
 match Γ with
 | [] => e
 | a::as => closeEnv as (fun b hb=>pf b (List.mem_cons_of_mem a hb))
    (lam (pf a (List.mem_cons_self)) e)

inductive Args (Γ : List Ty) : List Ty → Type
 | nil : Args Γ []
 | cons {a : Ty} {as : List Ty} : Checked Γ a → Args Γ as → Args Γ (a::as)

def applyClosed {Γ Δ : List Ty} {A : Ty} (args : Args Γ Δ)
    (f : Checked Γ (abstractType Δ A)) : Checked Γ A :=
 match args with
 | .nil => f
 | .cons x xs => app (applyClosed xs f) x

def invoke {Γ Δ : List Ty} {A : Ty} (e : Checked Δ A)
    (pf : ∀ a∈Δ,a.parameterFree) (args : Args Γ Δ) : Checked Γ A :=
 applyClosed args (appendEnv (closeEnv Δ pf e) Γ)

def Args.append {Γ Δ E : List Ty} (x : Args Γ Δ) (y : Args Γ E) : Args Γ (Δ++E) :=
 match x with
 | .nil => y
 | .cons a as => .cons a (as.append y)

def Args.weaken {Γ Δ : List Ty} (x : Args Γ Δ) (A : Ty) : Args (A::Γ) Δ :=
 match x with
 | .nil => .nil
 | .cons a as => .cons (a.weaken A) (as.weaken A)

def entryTypes : Entry → List Ty
 | .dead => []
 | .port => [O,valueType Form.request]
 | .val A => [valueType A]

def poolTypes : List Entry → List Ty
 | [] => []
 | e::es => entryTypes e ++ poolTypes es

def defaultTypes (z : Nat) : List Ty := (List.range z).map Ty.var

def context (q : Plan) : List Ty := poolTypes q.pool ++ defaultTypes q.depth

theorem validFits {q : Plan} {m d : Nat} (h : q.valid m d) : q.goal.fits q.depth :=
 by
  simp only [Plan.valid, Bool.and_eq_true, and_assoc] at h
  exact (Form.checked.mp h.2.2.2.1).1

/-- A pool carries exactly its live semantic components. Inaccessible
physical cells retain their position, but contribute no term value. -/
inductive PoolArgs (Γ : List Ty) : List Entry → Type
 | nil : PoolArgs Γ []
 | dead {es : List Entry} : PoolArgs Γ es → PoolArgs Γ (.dead::es)
 | port {es : List Entry} : Checked Γ O → Checked Γ (valueType Form.request) →
    PoolArgs Γ es → PoolArgs Γ (.port::es)
 | val {a : Form} {es : List Entry} : Checked Γ (valueType a) →
    PoolArgs Γ es → PoolArgs Γ (.val a::es)

def PoolArgs.args {Γ : List Ty} {es : List Entry} (p : PoolArgs Γ es) :
    Args Γ (poolTypes es) :=
 match p with
 | .nil => .nil
 | .dead ps => ps.args
 | .port x f ps => .cons x (.cons f ps.args)
 | .val a ps => .cons a ps.args

def PoolArgs.weaken {Γ : List Ty} {es : List Entry} (p : PoolArgs Γ es) (A : Ty) :
    PoolArgs (A::Γ) es :=
 match p with
 | .nil => .nil
 | .dead ps => .dead (ps.weaken A)
 | .port x f ps => .port (x.weaken A) (f.weaken A) (ps.weaken A)
 | .val x ps => .val (x.weaken A) (ps.weaken A)

/-- Read a semantic pool component according to the actual offer test.
The port supplies the corresponding representation, never both
under one fictitious type. -/
def PoolArgs.pick {Γ : List Ty} {es : List Entry} (p : PoolArgs Γ es) (i : Nat) (A : Form) :
    Option (Checked Γ (valueType A)) :=
 match p,i with
 | .nil,_ => none
 | .dead _,0 => none
 | .dead ps,i+1 => ps.pick i A
 | .port x f _,0 => if h : A=.out then some (castType (congrArg valueType h.symm) x)
    else if h : A=Form.request then some (castType (congrArg valueType h.symm) f) else none
 | .port _ _ ps,i+1 => ps.pick i A
 | @PoolArgs.val _ b _ x _,0 =>
    if h : A=b then some (castType (congrArg valueType h.symm) x) else none
 | .val _ ps,i+1 => ps.pick i A

#print axioms closeEnv
#print axioms invoke
#print axioms PoolArgs.pick
end Aperture.Graded.Port.DirectReader
