import ArithmeticCoding.SmallExtraction
import ArithmeticCoding.Numeric
import L2Logic.RCA0Syntax
import L2Logic.Semantics
/-! Relative primitive-recursive compilation of the original named
arithmetic terms, with a finite lexical roster and Cantor-packed
assignments. The source variable convention is preserved exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace Ground.RelativeFrontend
open Aperture.Bridge Aperture.Batch Aperture.Code
open Ground.Small.Op
open PALogic.Spec.PA (Env)
abbrev SourceTerm := PALogic.Spec.PA.Term
abbrev Oracle := Nat→Nat
abbrev RTerm := Ground.Small.Term

def packedEnv : List Nat→Nat→Env
  | [],_,_=>0
  | x::xs,e,y=>if y=x then (decode e).1 else packedEnv xs (decode e).2 y

theorem packedExtend (Γ : List Nat) (e x v : Nat) :
    packedEnv (x::Γ) (encode v e) = (packedEnv Γ e).update x v := by
  funext y
  simp [packedEnv,Env.update,decoded]

def varCode (x : Nat) : List Nat→RTerm
  | []=>.zero
  | y::ys=>if x=y then left (.proj 0) else app (varCode x ys) (right (.proj 0))

theorem varCodeExact (x : Nat) (Γ : List Nat) (f : Oracle) (e : Nat) :
    val (varCode x Γ) f e=packedEnv Γ e x := by
  induction Γ generalizing e with
  | nil=>rfl
  | cons y ys ih=>
    by_cases h : x=y
    · simp only [varCode,packedEnv,h,ite_true]
      unfold val
      rw [evLeft]
      rfl
    · simp only [varCode,packedEnv,h,ite_false]
      unfold val
      rw [evApp,evRight]
      exact ih _

/-- The fixed ground multiplication program, with first argument as
iteration count. No general evaluator or proof search is used. -/
private def times : PR 2 := .recN .zero (add (.proj 0) (.proj 2))
private theorem runTimes (a b : Nat) : test times a b=a*b := by
  induction a with
  | zero=>change 0=0*b; simp
  | succ a ih=>
    change (add (.proj 0) (.proj 2) : PR 3).eval
      (cons (test times a b) (cons a (cons b Fin.elim0)))=_
    rw [runAdd]
    change test times a b+b=(a+1)*b
    rw [ih,Nat.add_mul]; simp

def termCode (Γ : List Nat) : SourceTerm→RTerm
  | .var x=>varCode x Γ
  | .zero=>.zero
  | .succ a=>app .succ (termCode Γ a)
  | .add a b=>app₂ (.embed plus) (termCode Γ b) (termCode Γ a)
  | .mul a b=>app₂ (.embed times) (termCode Γ a) (termCode Γ b)

theorem termCodeExact (Γ : List Nat) (t : SourceTerm) (f : Oracle) (e : Nat) :
    val (termCode Γ t) f e=t.eval (packedEnv Γ e) := by
  induction t with
  | var x=>exact varCodeExact x Γ f e
  | zero=>rfl
  | succ a ih=>
    change (app .succ (termCode Γ a)).eval f (cons e Fin.elim0)=_
    rw [evApp]
    change val (termCode Γ a) f e+1=_
    simp [PALogic.Spec.PA.Term.eval,ih]
  | add a b ih jh=>
    change (app₂ (.embed plus) (termCode Γ b) (termCode Γ a)).eval f (cons e Fin.elim0)=_
    rw [evApp₂,run,RPR.embed_eval]
    exact (runPlus _ _).trans (by rw [←val,←val,ih,jh]; rfl)
  | mul a b ih jh=>
    change (app₂ (.embed times) (termCode Γ a) (termCode Γ b)).eval f (cons e Fin.elim0)=_
    rw [evApp₂,run,RPR.embed_eval]
    exact (runTimes _ _).trans (by rw [←val,←val,ih,jh]; rfl)

def num (n : Nat) : RTerm := .embed (constant n)
theorem numExact (n : Nat) (f : Oracle) (e : Nat) : val (num n) f e=n := by
  rw [num,val,RPR.embed_eval,runConstant]

def oracleSets (f : Oracle) : L2Logic.L2.SetEnv :=
  fun X n=>f (encode X n)=0

def memCode (X : Nat) (t : RTerm) : RTerm :=
  app .ask (pair (num X) t)

theorem memCodeExact (X : Nat) (t : RTerm) (f : Oracle) (e : Nat) :
    val (memCode X t) f e=0 ↔ oracleSets f X (val t f e) := by
  unfold memCode val oracleSets
  rw [evApp,evPair,←val,numExact]
  rfl

#print axioms termCodeExact
#print axioms packedExtend
#print axioms memCodeExact
end Ground.RelativeFrontend
