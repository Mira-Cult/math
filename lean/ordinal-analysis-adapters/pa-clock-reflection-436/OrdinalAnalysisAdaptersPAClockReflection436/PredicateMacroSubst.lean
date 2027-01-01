import OrdinalAnalysisAdaptersPAClockReflection436.PredicateMacroTruth
/-! Direct numerical argument substitution and predicate insertion at
macro syntax level. No PR graph atom is recompiled as a composition. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.PredicateMacro
open Aperture.PRA
variable {M : Type} [Ops M]

def Arg.sub {n m : Nat} (a : Arg n) (f : Fin n→Arg m) : Arg m :=
  match a with
  | .var i=>f i
  | .zero=>.zero
  | .succ b=>.succ (b.sub f)

def Arg.up {n : Nat} (a : Arg n) : Arg (n+1) := a.sub (fun i=>.var i.succ)
def liftArgs {n m : Nat} (f : Fin n→Arg m) : Fin (n+1)→Arg (m+1) :=
  Fin.cases (.var 0) (fun i=>(f i).up)

def subst : {n m : Nat}→Macro n→(Fin n→Arg m)→Macro m
  | _,_,.check p args,f=>.check p (fun i=>(args i).sub f)
  | _,_,.mem a,f=>.mem (a.sub f)
  | _,_,.imp p q,f=>.imp (subst p f) (subst q f)
  | _,_,.neg p,f=>.neg (subst p f)
  | _,_,.all p,f=>.all (subst p (liftArgs f))

/-- Insert a predicate macro Q with one distinguished argument and p
explicit parameters into every mem of r; keep graph tests unchanged. -/
def insert {p : Nat} (Q : Macro (p+1)) : {n : Nat}→Macro n→(Fin p→Arg n)→Macro n
  | _,.check c a,_=>.check c a
  | _,.mem a,params=>subst Q (Fin.cases a params)
  | _,.imp r s,params=>.imp (insert Q r params) (insert Q s params)
  | _,.neg r,params=>.neg (insert Q r params)
  | _,.all r,params=>.all (insert Q r (fun i=>(params i).up))

theorem Arg.valSub {n m : Nat} (a : Arg n) (f : Fin n→Arg m) (xs : Fin m→M) :
    (a.sub f).val xs=a.val (fun i=>(f i).val xs) := by
  induction a with
  | var=>rfl
  | zero=>rfl
  | succ a ih=>rw [Arg.sub,Arg.val,Arg.val,ih]

theorem Arg.valUp {n : Nat} (a : Arg n) (x : M) (xs : Fin n→M) :
    a.up.val (Fin.cases x xs)=a.val xs := by
  rw [Arg.up,Arg.valSub]
  rfl

theorem liftVal {n m : Nat} (f : Fin n→Arg m) (x : M) (xs : Fin m→M) :
    (fun i=>(liftArgs f i).val (Fin.cases x xs))=Fin.cases x (fun i=>(f i).val xs) := by
  funext i
  refine Fin.cases rfl (fun j=>?_ ) i
  change (f j).up.val (Fin.cases x xs)=(f j).val xs
  exact Arg.valUp _ _ _

theorem holdsSub {n m : Nat} (r : Macro n) (f : Fin n→Arg m) (xs : Fin m→M) (B : M→Prop) :
    holds B (subst r f) xs ↔ holds B r (fun i=>(f i).val xs) := by
  induction r generalizing m with
  | check p args =>
    unfold subst holds
    simp only [Arg.valSub]
  | mem a=>simp only [subst,holds,Arg.valSub]
  | imp p q ih jh=>simp only [subst,holds,ih,jh]
  | neg p ih=>simp only [subst,holds,ih]
  | all p ih=>
    simp only [subst,holds,ih,liftVal]

theorem holdsInsert {n p : Nat} (r : Macro n) (Q : Macro (p+1))
    (params : Fin p→Arg n) (xs : Fin n→M) (B : M→Prop) :
    holds B (insert Q r params) xs ↔
    holds (fun a=>holds B Q (Fin.cases a (fun i=>(params i).val xs))) r xs := by
  induction r with
  | check=>rfl
  | mem a=>
    rw [insert,holdsSub,holds]
    have v : (fun i:Fin (p+1)=>(Fin.cases (motive:=fun _=>Arg _) a params i).val xs)=Fin.cases (a.val xs) (fun i=>(params i).val xs) := by
      funext i;exact Fin.cases rfl (fun _=>rfl) i
    rw [v]
  | imp r s ih jh=>simp only [insert,holds,ih,jh]
  | neg r ih=>simp only [insert,holds,ih]
  | all r ih=>simp only [insert,holds,ih,Arg.valUp]

#print axioms holdsInsert
end L2Logic.PredicateMacro
