import Mathlib.Computability.PartrecCode
import ArithmeticCoding.Primitive

/-! Executable compiler from the literal n-ary PR calculus to the
independently fixed partial-recursive machine syntax. Inputs are
right-associated Mathlib pairs ending in zero. -/
namespace Aperture.ComputabilityBridge
open Bridge
open Nat.Partrec.Code
abbrev Machine := Nat.Partrec.Code

def packArgs : (n : Nat) → (Fin n→Nat) → Nat
  | 0,_ => 0
  | n+1,f => Nat.pair (f 0) (packArgs n (fun i=>f i.succ))

def packCode : (n : Nat) → (Fin n→Machine) → Machine
  | 0,_ => .zero
  | n+1,f => .pair (f 0) (packCode n (fun i=>f i.succ))

def projection : (n : Nat) → Fin n → Machine
  | 0,i => i.elim0
  | n+1,i => Fin.cases .left (fun j=>.comp (projection n j) .right) i

theorem packArgsCons {n : Nat} (x : Nat) (f : Fin n→Nat) :
    packArgs (n+1) (Bridge.cons x f)=Nat.pair x (packArgs n f) := by rfl

theorem evalPair {f g : Machine} {x a b : Nat}
    (hf : eval f x=Part.some a) (hg : eval g x=Part.some b) :
    eval (.pair f g) x=Part.some (Nat.pair a b) := by
  change Nat.pair <$> eval f x <*> eval g x = _
  rw [hf,hg]
  simp [Seq.seq, Part.bind, Part.assert_pos]
theorem evalComp {f g : Machine} {x a b : Nat}
    (hg : eval g x=Part.some a) (hf : eval f a=Part.some b) :
    eval (.comp f g) x=Part.some b := by
  change eval g x >>= eval f = _
  rw [hg]
  change (Part.some a).bind (fun z : Nat => eval f z)=_
  rw [Part.bind_some]
  exact hf
theorem leftEval (a b : Nat) : eval .left (Nat.pair a b)=Part.some a := by
  change Part.some (Nat.unpair (Nat.pair a b)).1=_
  rw [Nat.unpair_pair]
theorem rightEval (a b : Nat) : eval .right (Nat.pair a b)=Part.some b := by
  change Part.some (Nat.unpair (Nat.pair a b)).2=_
  rw [Nat.unpair_pair]

theorem packCodeEval {n : Nat} (f : Fin n→Machine) (v : Fin n→Nat) (x : Nat)
    (h : ∀ i, eval (f i) x=Part.some (v i)) : eval (packCode n f) x=Part.some (packArgs n v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact evalPair (h 0) (ih (fun i=>f i.succ) (fun i=>v i.succ) (fun i=>h i.succ))

theorem projectionEval {n : Nat} (i : Fin n) (v : Fin n→Nat) :
    eval (projection n i) (packArgs n v)=Part.some (v i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · exact leftEval _ _
    · exact evalComp (rightEval _ _) (ih j _)

def stepInput : Machine :=
  .pair (.comp .right .right) (.pair (.comp .left .right) .left)
theorem stepInputEval (rest i r : Nat) :
    eval stepInput (Nat.pair rest (Nat.pair i r))=Part.some (Nat.pair r (Nat.pair i rest)) := by
  exact evalPair (evalComp (rightEval _ _) (rightEval _ _)) (evalPair (evalComp (rightEval _ _) (leftEval _ _)) (leftEval _ _))

def literalCompile : {n : Nat}→ PR n→Machine
  | _,.zero => .zero
  | _,.succ => .comp .succ .left
  | _, .proj i => projection _ i
  | _, .comp f xs => .comp (literalCompile f) (packCode _ (fun i=>literalCompile (xs i)))
  | _, .recN b f => .comp (.prec (literalCompile b) (.comp (literalCompile f) stepInput))
      (.pair .right .left)

theorem compileEval {n : Nat} (p : PR n) (v : Fin n→Nat) :
    eval (literalCompile p) (packArgs n v)=Part.some (p.eval v) := by
  induction p with
  | zero => rfl
  | succ => exact evalComp (leftEval _ _) rfl
  | proj i => exact projectionEval i v
  | comp f xs hf hxs =>
    exact evalComp (packCodeEval _ _ _ (fun i=>hxs i v)) (hf _)
  | @recN n b f hb hf =>
    let rest : Fin n→Nat := fun i=>v i.succ
    have aux (j : Nat) : eval (.prec (literalCompile b) (.comp (literalCompile f) stepInput))
        (Nat.pair (packArgs n rest) j)=Part.some (Nat.rec (b.eval rest)
        (fun i r=>f.eval (cons r (cons i rest))) j) := by
      induction j with
      | zero => rw [eval_prec_zero]; exact hb _
      | succ j ih =>
        rw [eval_prec_succ,ih]
        simp only [Part.bind_eq_bind,Part.bind_some]
        refine evalComp (stepInputEval _ _ _) ?_
        rw [←packArgsCons,←packArgsCons]
        exact hf _
    exact evalComp (evalPair (rightEval _ _) (leftEval _ _)) (aux _)
#print axioms compileEval
end Aperture.ComputabilityBridge
