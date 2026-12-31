import ArithmeticCodingMathlib.LiteralPRSound
import ArithmeticCoding.ProgramIndex
import Mathlib.Computability.Primrec.List

/-! Primitive-recursive construction of serialized literal PR syntax.
These lemmas concern the program generator, not uniform evaluation
of arbitrary PR programs. -/
namespace Aperture.ComputabilityBridge
open Bridge Batch KB Code
open Aperture.Graded.PrimitiveDescent.Index

theorem pairPrim : Primrec₂ encode := by
  apply (binaryPrim (pair (.proj 0) (.proj 1) : PR 2)).of_eq
  intro a b
  unfold test
  rw [runPair]
  rfl

theorem firstPrim : Primrec (fun a=> (decode a).1) :=
  (unaryPrim first).of_eq fun n=>runFirst n

theorem secondPrim : Primrec (fun a=> (decode a).2) :=
  (unaryPrim second).of_eq fun n=>runSecond n

theorem packPrim : Primrec pack := by
  have h : Primrec (fun l : List Nat=>l.foldr (fun a t=>encode a t+1) 0) :=
    Primrec.list_foldr Primrec.id (Primrec.const 0)
      (Primrec.to₂ (Primrec.succ.comp (pairPrim.comp
        (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))
  apply h.of_eq
  intro l
  induction l <;> simp_all [pack]

theorem constantSerial {n : Nat} (m : Nat) :
    serial (constant (n:=n) m)=serial (constant (n:=1) m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [constant,inc,one,serial,List.ofFn_succ,List.ofFn_zero,pack,ih]

def SyntaxPR {A : Type} [Primcodable A] {n : Nat} (f : A→PR n) : Prop :=
  Primrec fun a => serial (f a)

namespace SyntaxPR
variable {A : Type} [Primcodable A] {n m : Nat}
theorem const (p : PR n) : SyntaxPR (fun _ : A=>p) := Primrec.const _
theorem compose {f : A→PR m} {xs : Fin m→A→PR n}
    (hf : SyntaxPR f) (hx : ∀ i,SyntaxPR (xs i)) :
    SyntaxPR (fun a=>PR.comp (f a) (fun i=>xs i a)) := by
  unfold SyntaxPR at *
  simp only [serial]
  exact pairPrim.comp (Primrec.const 3) (pairPrim.comp (Primrec.const m)
    (pairPrim.comp hf (packPrim.comp (Primrec.list_ofFn hx))))
theorem recursion {f : A→PR n} {g : A→PR (n+2)}
    (hf : SyntaxPR f) (hg : SyntaxPR g) : SyntaxPR (fun a=>PR.recN (f a) (g a)) := by
  unfold SyntaxPR at *
  simp only [serial]
  exact pairPrim.comp (Primrec.const 4) (pairPrim.comp hf hg)
theorem numericalConstant {f : A→Nat} (h : Primrec f) :
    SyntaxPR (fun a=>constant (n:=n) (f a)) := by
  unfold SyntaxPR
  have hu : Primrec (unary compileN) := (unaryPrim compileN).of_eq fun a=>by
    unfold unary
    congr 1
    funext i
    exact Fin.cases rfl (fun k=>k.elim0) i
  have p : Primrec (fun a=>unary compileN (f a)) := hu.comp h
  exact p.of_eq fun a=>(compileSpec (f a)).trans (constantSerial (n:=n) (f a)).symm
theorem one {f : A→PR 1} {x : A→PR n} (hf : SyntaxPR f) (hx : SyntaxPR x) :
    SyntaxPR (fun a=>Code.one (f a) (x a)) := compose hf (fun _=>hx)
theorem two {f : A→PR 2} {x y : A→PR n} (hf : SyntaxPR f) (hx : SyntaxPR x) (hy : SyntaxPR y) :
    SyntaxPR (fun a=>Code.two (f a) (x a) (y a)) := by
  apply compose hf
  intro i
  refine Fin.cases hx (fun j=>Fin.cases hy (fun k=>k.elim0) j) i
theorem inc {x : A→PR n} (hx : SyntaxPR x) :
    SyntaxPR (fun a=>Code.inc (x a)) := one (const _) hx
theorem add {x y : A→PR n} (hx : SyntaxPR x) (hy : SyntaxPR y) :
    SyntaxPR (fun a=>Code.add (x a) (y a)) := two (const _) hy hx
theorem sub {x y : A→PR n} (hx : SyntaxPR x) (hy : SyntaxPR y) :
    SyntaxPR (fun a=>Code.sub (x a) (y a)) := two (const _) hy hx
theorem pair {x y : A→PR n} (hx : SyntaxPR x) (hy : SyntaxPR y) :
    SyntaxPR (fun a=>Code.pair (x a) (y a)) := add (one (const _) (add hx hy)) hy
theorem chooseZero {x y z : A→PR n} (hx : SyntaxPR x) (hy : SyntaxPR y) (hz : SyntaxPR z) :
    SyntaxPR (fun a=>Code.chooseZero (x a) (y a) (z a)) := by
  apply compose (const _)
  intro i
  refine Fin.cases hx (fun j=>Fin.cases hy (fun _=>hz) j) i
theorem eqIf {x y u v : A→PR n} (hx : SyntaxPR x) (hy : SyntaxPR y)
    (hu : SyntaxPR u) (hv : SyntaxPR v) :
    SyntaxPR (fun a=>Code.eqIf (x a) (y a) (u a) (v a)) := chooseZero (add (sub hx hy) (sub hy hx)) hu hv
theorem ltIf {x y u v : A→PR n} (hx : SyntaxPR x) (hy : SyntaxPR y)
    (hu : SyntaxPR u) (hv : SyntaxPR v) :
    SyntaxPR (fun a=>Code.ltIf (x a) (y a) (u a) (v a)) := chooseZero (sub hy hx) hv hu
theorem left {x : A→PR 1} (hx : SyntaxPR x) : SyntaxPR (fun a=>Code.one Code.first (x a)) := one (const _) hx
theorem right {x : A→PR 1} (hx : SyntaxPR x) : SyntaxPR (fun a=>Code.one Code.second (x a)) := one (const _) hx
theorem iterate {f : A→PR 1} (hf : SyntaxPR f) : SyntaxPR (fun a=>Code.iterate (f a)) :=
  recursion (const _) (one hf (const _))
end SyntaxPR
#print axioms packPrim
#print axioms SyntaxPR.compose
#print axioms SyntaxPR.numericalConstant
end Aperture.ComputabilityBridge
