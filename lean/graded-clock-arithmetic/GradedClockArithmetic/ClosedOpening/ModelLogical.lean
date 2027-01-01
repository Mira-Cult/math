import GradedClockArithmetic.ClosedOpening.Layers
import GradedClockArithmetic.CandidateSignature

/-! Model readback for the actual arithmetic predicates defining the
closed-opening logical relation. All quantifiers range over arbitrary
elements of the PRA model, not merely standard numerals. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.ModelLogical
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Arithmetic
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open L2Logic.ACA0.Context

variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
variable (B : Nat → M → Prop) {n k : Nat}

theorem composeEval (p : PR k) (gs : Fin k → PR n) (xs : Fin n → M) :
    eval (composeInputs p gs) xs = eval p (fun i => eval (gs i) xs) := by
  induction p with
  | zero | proj _ | succ | recN => simp only [composeInputs,Equations.zero,Equations.proj,Equations.comp]
  | comp f hs ih jh => simp only [composeInputs,Equations.comp,jh]

theorem liftModel (gs : Fin k → PR n) (xs : Fin n → M) (a : M) :
    (fun i => eval (liftPRInputs gs i) (Fin.cases a xs)) =
      Fin.cases a (fun i => eval (gs i) xs) := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rw [liftPRInputs,Fin.cases_zero,Equations.proj,Fin.cases_zero]; rfl
  · simp only [liftPRInputs,Fin.cases_succ,projectPR,Equations.comp,Equations.proj]

theorem mapModel (r : Relation k) (gs : Fin k → PR n) (xs : Fin n → M) :
    modelHolds B (r.mapPRInputs gs) xs ↔ modelHolds B r (fun i => eval (gs i) xs) := by
  induction r generalizing n with
  | check p | mem _ p => simp only [mapPRInputs,modelHolds,composeEval]
  | imp p q ih jh => simp only [mapPRInputs,modelHolds,ih,jh]
  | neg p ih => simp only [mapPRInputs,modelHolds,ih]
  | all p ih =>
    simp only [mapPRInputs,modelHolds,ih,liftModel]

omit [Aperture.PRA.Ops M] [Aperture.PRA.Model M] in
theorem argsEq (x y : M) : Logical.twoArgs x y = args2 x y := by
  funext i
  exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.elim0 k) j) i

theorem atTwo (r : Relation 2) (x y : PR n) (xs : Fin n → M) :
    modelHolds B (Logical.atTwo r x y) xs ↔
      modelHolds B r (args2 (eval x xs) (eval y xs)) := by
  rw [Logical.atTwo,mapModel]
  have e : (fun i => eval (Logical.twoArgs x y i) xs) = args2 (eval x xs) (eval y xs) := by
    funext i
    exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.elim0 k) j) i
  rw [e]

theorem raiseE (p : PR n) (a : M) (xs : Fin n → M) :
    eval (Logical.raise p) (Fin.cases a xs) = eval p xs :=
  liftPREval p xs a

theorem same (x y : PR n) (xs : Fin n → M) :
    modelHolds B (Logical.same x y) xs ↔ eval x xs = eval y xs :=
  eqModel B x y xs

def Rel (r : Relation 2) (x y : M) := modelHolds B r (args2 x y)

def Ready (T S : Relation 2) (r k : M) :=
  ∀ y, Rel B S y r → Rel B T y k

def Continue (T S : Relation 2) (u x r : M) :=
  ∀ k, Ready B T S r k → Rel B T x (consN u k)

theorem ready (T S : Relation 2) (r k : PR n) (xs : Fin n → M) :
    modelHolds B (Logical.ready T S r k) xs ↔ Ready B T S (eval r xs) (eval k xs) := by
  simp only [Logical.ready,modelHolds,atTwo,raiseE,Equations.proj,Fin.cases_zero,Ready,Rel]

theorem cont (T S : Relation 2) (u x r : PR n) (xs : Fin n → M) :
    modelHolds B (Logical.G T S u x r) xs ↔ Continue B T S (eval u xs) (eval x xs) (eval r xs) := by
  simp only [Logical.G,modelHolds,ready,atTwo,raiseE,Equations.proj,Fin.cases_zero,
    Continue,Rel,Logical.push,incE,pairE,consN]

theorem opening (T Q : Relation 2) (x r : M) :
    modelHolds B (Logical.opening T Q) (fun _ => pairN x r) ↔
      Continue B T Q (lit (Graded.Code.instr .opening)) x (S r) := by
  simp only [Logical.opening,cont,constE,oneE,Equations.proj,incE]
  change Continue B T Q _ (F (pairN x r)) (S (G (pairN x r))) ↔ _
  rw [fstPair,sndPair]

theorem sees (P : Relation 1) (i v : PR n) (xs : Fin n → M) :
    modelHolds B (Logical.sees P i v) xs ↔
    ∀ t, G (eval v xs) = S (pairN Z (pairN (eval i xs) t)) →
      modelHolds B P (fun _ => t) := by
  unfold Logical.sees
  simp only [modelHolds,same,oneE,raiseE,incE,pairE,Equations.zero,Equations.proj,
    Fin.cases_zero,mapModel]
  rfl

theorem ends (T : Relation 2) (v : M) :
    modelHolds B (Logical.ends T) (fun _ => v) ↔ v = lit (Graded.Code.box .endMark) ∨
      ∃ f, v = pairN (pairN (lit 2) f) Z ∧
        ∀ x k, Rel B T x (put 10 f k) := by
  unfold Logical.ends
  rw [modelHolds,modelHolds,same,modelEx]
  simp only [modelAnd,same,modelHolds,atTwo,Logical.gate,Logical.ask,Logical.push,
    pairE,constE,Equations.zero,Equations.proj,Fin.cases_zero,incE,
    Rel,put,consN]
  constructor
  · intro h
    by_cases e : v = lit (Graded.Code.box .endMark)
    · exact .inl e
    · exact .inr (h e)
  · rintro (e | e) h
    · exact False.elim (h e)
    · exact e

theorem arrow (T A C : Relation 2) (f r : M) :
    Rel B (Logical.arrow T A C) f r ↔
    ∀ x, Rel B A x r → Continue B T C (pairN (lit 3) f) x r := by
  simp only [Rel,Logical.arrow,modelHolds,atTwo,cont,Equations.proj,Fin.cases_zero,
    Logical.call,pairE,constE]
  rfl

theorem certified (n d : Nat) (a : Form) (x r : M) :
    Rel B (Layers.certified n d a) x r ↔
      ∃ w, at2 (Fold.certificatePR n d) (pairN r (pairN (lit (formEncode a)) x)) w = O := by
  simp only [Rel,Layers.certified,modelEx,modelHolds,twoE,pairE,constE,Equations.proj,
    Fin.cases_zero]
  rfl

#print axioms opening
#print axioms certified
end Aperture.Graded.Port.Numerical.ModelLogical
