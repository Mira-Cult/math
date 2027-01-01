import ArithmeticCodingMathlib.SyntaxPR
import ArithmeticCodingMathlib.ComputableListFold

/-! Total recursive generation of literal primitive-recursive syntax.
Only the emitter is recursive; this does not make the execution of
arbitrary PR programs uniformly primitive recursive. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace Aperture.ComputabilityBridge
open Bridge Code Batch KB
open Aperture.Graded.PrimitiveDescent.Index

def SyntaxC {A : Type} [Primcodable A] {n : Nat} (f : A→PR n) : Prop :=
  Computable (fun a=>serial (f a))

namespace GeneratedPR

def composeCode (m f : Nat) (xs : List Nat) := encode 3 (encode m (encode f (pack xs)))
theorem composeCodePrim : Primrec (fun p : Nat×Nat×List Nat=>composeCode p.1 p.2.1 p.2.2) :=
  pairPrim.comp (Primrec.const 3) (pairPrim.comp Primrec.fst
    (pairPrim.comp (Primrec.fst.comp Primrec.snd) (packPrim.comp (Primrec.snd.comp Primrec.snd))))

def oneCode (f x : Nat) := composeCode 1 f [x]
def twoCode (f x y : Nat) := composeCode 2 f [x,y]
def addCode (x y : Nat) := twoCode (serial plus) y x
def subCode (x y : Nat) := twoCode (serial minus) y x
def chooseCode (x y z : Nat) := composeCode 3 (serial (.recN (.proj (0 : Fin 2)) (.proj 3))) [x,y,z]
def eqIfCode (p : Nat×Nat×Nat×Nat) :=
  chooseCode (addCode (subCode p.1 p.2.1) (subCode p.2.1 p.1)) p.2.2.1 p.2.2.2

theorem oneCodePrim : Primrec₂ oneCode :=
  composeCodePrim.comp ((Primrec.const 1).pair (Primrec.fst.pair (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))
theorem twoCodePrim : Primrec (fun p : Nat×Nat×Nat=>twoCode p.1 p.2.1 p.2.2) :=
  composeCodePrim.comp ((Primrec.const 2).pair (Primrec.fst.pair
    (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])))))
theorem twoCodeSwapPrim (c : Nat) : Primrec₂ (fun x y=>twoCode c y x) := by
  have H : Primrec (fun p : Nat×Nat=>(c,p.2,p.1)) :=
    (Primrec.const c).pair (Primrec.snd.pair Primrec.fst)
  have K := Primrec.comp (f:=fun p:Nat×Nat×Nat=>twoCode p.1 p.2.1 p.2.2) twoCodePrim H
  exact K.of_eq fun _=>rfl

theorem addCodePrim : Primrec₂ addCode := twoCodeSwapPrim _
theorem subCodePrim : Primrec₂ subCode := twoCodeSwapPrim _
theorem chooseCodePrim : Primrec (fun p : Nat×Nat×Nat=>chooseCode p.1 p.2.1 p.2.2) :=
  composeCodePrim.comp ((Primrec.const 3).pair ((Primrec.const (serial (.recN (.proj (0 : Fin 2)) (.proj 3)))).pair
    (Primrec.list_cons.comp Primrec.fst (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))))))
theorem eqIfCodePrim : Primrec eqIfCode := by
  let T := Nat×Nat×Nat×Nat
  have a : Primrec (fun p:T=>p.1) := Primrec.fst
  have b : Primrec (fun p:T=>p.2.1) := Primrec.fst.comp Primrec.snd
  have c : Primrec (fun p:T=>p.2.2) := Primrec.snd.comp Primrec.snd
  have d₀ : Primrec (fun p:T=>subCode p.1 p.2.1) := subCodePrim.comp a b
  have d₁ : Primrec (fun p:T=>subCode p.2.1 p.1) := subCodePrim.comp b a
  have h : Primrec (fun p:T=>addCode (subCode p.1 p.2.1) (subCode p.2.1 p.1)) := addCodePrim.comp d₀ d₁
  have K := Primrec.comp (f:=fun p:Nat×Nat×Nat=>chooseCode p.1 p.2.1 p.2.2) chooseCodePrim (h.pair c)
  exact K.of_eq fun _=>rfl



theorem oneCodeExact {n : Nat} (f : PR 1) (x : PR n) : oneCode (serial f) (serial x)=serial (one f x) := rfl
theorem twoCodeExact {n : Nat} (f : PR 2) (x y : PR n) : twoCode (serial f) (serial x) (serial y)=serial (two f x y) := rfl
theorem subCodeExact {n : Nat} (x y : PR n) : subCode (serial x) (serial y)=serial (sub x y) := rfl
theorem addCodeExact {n : Nat} (x y : PR n) : addCode (serial x) (serial y)=serial (add x y) := rfl
theorem chooseCodeExact {n : Nat} (x y z : PR n) : chooseCode (serial x) (serial y) (serial z)=serial (chooseZero x y z) := rfl
theorem eqIfCodeExact {n : Nat} (x y u v : PR n) :
    eqIfCode (serial x,serial y,serial u,serial v)=serial (eqIf x y u v) := rfl

theorem computableListOfFn {A : Type} [Primcodable A] {n : Nat} (f : Fin n→A→Nat)
    (hf : ∀ i,Computable (f i)) : Computable (fun a=>List.ofFn (fun i=>f i a)) := by
  induction n with
  | zero=>exact Computable.const []
  | succ n ih=>
    exact (Primrec.list_cons.to_comp.comp (hf 0) (ih (fun i=>f i.succ) (fun i=>hf i.succ))).of_eq
      fun a=>by rw [List.ofFn_succ]

end GeneratedPR

namespace SyntaxC
open GeneratedPR
variable {A : Type} [Primcodable A] {n m : Nat}

theorem constant (p : PR n) : SyntaxC (fun _ : A=>p) := Computable.const _
theorem numericalConstant {f : A→Nat} (h : Computable f) :
    SyntaxC (fun a=>Code.constant (n:=n) (f a)) := by
  have H : SyntaxPR (fun t : Nat=>Code.constant (n:=n) t) :=
    SyntaxPR.numericalConstant Primrec.id
  exact H.to_comp.comp h

theorem compose {f : A→PR m} {xs : Fin m→A→PR n}
    (hf : SyntaxC f) (hx : ∀ i,SyntaxC (xs i)) :
    SyntaxC (fun a=>PR.comp (f a) (fun i=>xs i a)) := by
  unfold SyntaxC at hf hx ⊢
  simp only [serial]
  exact pairPrim.to_comp.comp (Computable.const 3) (pairPrim.to_comp.comp (Computable.const m)
    (pairPrim.to_comp.comp hf (packPrim.to_comp.comp (computableListOfFn (fun i a=>serial (xs i a)) hx))))

theorem recursion {f : A→PR n} {g : A→PR (n+2)}
    (hf : SyntaxC f) (hg : SyntaxC g) : SyntaxC (fun a=>PR.recN (f a) (g a)) :=
  pairPrim.to_comp.comp (Computable.const 4) (pairPrim.to_comp.comp hf hg)

theorem one {f : A→PR 1} {x : A→PR n} (hf : SyntaxC f) (hx : SyntaxC x) :
    SyntaxC (fun a=>Code.one (f a) (x a)) := compose hf (fun _=>hx)
theorem two {f : A→PR 2} {x y : A→PR n} (hf : SyntaxC f) (hx : SyntaxC x) (hy : SyntaxC y) :
    SyntaxC (fun a=>Code.two (f a) (x a) (y a)) := by
  apply compose hf
  intro i; refine Fin.cases hx (fun j=>Fin.cases hy (fun k=>k.elim0) j) i
theorem inc {x : A→PR n} (hx : SyntaxC x) : SyntaxC (fun a=>Code.inc (x a)) :=
  one (constant _) hx
theorem add {x y : A→PR n} (hx : SyntaxC x) (hy : SyntaxC y) :
    SyntaxC (fun a=>Code.add (x a) (y a)) := two (constant _) hy hx
theorem sub {x y : A→PR n} (hx : SyntaxC x) (hy : SyntaxC y) :
    SyntaxC (fun a=>Code.sub (x a) (y a)) := two (constant _) hy hx
theorem pair {x y : A→PR n} (hx : SyntaxC x) (hy : SyntaxC y) :
    SyntaxC (fun a=>Code.pair (x a) (y a)) := add (one (constant _) (add hx hy)) hy
theorem chooseZero {x y z : A→PR n} (hx : SyntaxC x) (hy : SyntaxC y) (hz : SyntaxC z) :
    SyntaxC (fun a=>Code.chooseZero (x a) (y a) (z a)) := by
  apply compose (constant _)
  intro i; refine Fin.cases hx (fun j=>Fin.cases hy (fun _=>hz) j) i
theorem eqIf {x y u v : A→PR n} (hx : SyntaxC x) (hy : SyntaxC y) (hu : SyntaxC u) (hv : SyntaxC v) :
    SyntaxC (fun a=>Code.eqIf (x a) (y a) (u a) (v a)) :=
  chooseZero (add (sub hx hy) (sub hy hx)) hu hv
theorem ltIf {x y u v : A→PR n} (hx : SyntaxC x) (hy : SyntaxC y) (hu : SyntaxC u) (hv : SyntaxC v) :
    SyntaxC (fun a=>Code.ltIf (x a) (y a) (u a) (v a)) :=
  chooseZero (sub hy hx) hv hu
end SyntaxC
#print axioms GeneratedPR.eqIfCodePrim
#print axioms SyntaxC.compose
end Aperture.ComputabilityBridge
