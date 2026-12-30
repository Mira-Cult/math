import FiniteOrderCollapsing.Structural.StagedOperatorBound
import GradedClocks.Internal.ApertureTierDirect

namespace StagedCanaries
open Aperture.Tier
open Aperture.Tier.Native
open Aperture.Pure (S)
def head : Nat → Ty
  | 0 => .var 0
  | j+1 => .app j 0 .ground

def operandFor : Nat → Ty → Ty
  | 0,a => a
  | j+1,a => rename (Alias.gap j 0) a

theorem specializeHead (j : Nat) (a : Ty) :
    inst j 0 (operandFor j a) (head j) = a := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [head,operandFor,Alias.applyInst,true_and,ite_true,Scan.plugAt,Native.instGround]
    change inst j 0 .ground (rename (Alias.gap j 0) a) = a
    exact Alias.drop j 0 .ground a
def arrSelf (a : Ty) := Ty.arr a a
def polyTy (j : Nat) := Ty.all j (arrSelf (head j))
def polyId : S := .lam (.var 0)
def selfApply : S := .app polyId polyId

def polyTyping (g j : Nat) (Γ : List Ty) : CBV g Γ polyId (polyTy j) :=
  .gen trivial (.lam (.var rfl))

def atType (g j : Nat) (hj : j ≤ g) (Γ : List Ty) (a : Ty) :
    CBV g Γ polyId (arrSelf a) := by
  simpa only [polyTy,arrSelf,Scan.instArr,specializeHead] using
    (CBV.spec (operandFor j a) hj (polyTyping g j Γ))

def selfTyping (g j : Nat) (hj : j ≤ g) (Γ : List Ty) :
    CBV g Γ selfApply (polyTy j) :=
  .app (atType g j hj Γ (polyTy j)) (polyTyping g j Γ)

def wrap (m : S) := S.app selfApply m
def wrapTyping {g j m a Γ} (hj : j ≤ g) (dm : CBV g Γ m a) :
    CBV g Γ (wrap m) a := by
  apply CBV.app ?_ dm
  simpa only [polyTy,arrSelf,Scan.instArr,specializeHead] using
    (CBV.spec (operandFor j a) hj (selfTyping g j hj Γ))

def drawAt (g : Nat) (Γ : List Ty) (a : Ty) :
    CBV g Γ .draw (arrSelf (arrSelf a)) := by
  simpa [Aperture.Tier.N,arrSelf,Scan.instArr,inst,splice] using
    (CBV.spec a (Nat.zero_le g) (CBV.draw (Γ := Γ) (g := g)))

def rep : S := .lam (.lam (.app (.app .draw (.var 1)) (.var 0)))
def repeatTyping (g j : Nat) (Γ : List Ty) :
    CBV g Γ rep (.all j (arrSelf (arrSelf (head j)))) :=
  .gen trivial (.lam (.lam (.app
    (.app (drawAt g _ (head j)) (.var rfl)) (.var rfl))))

def repeatAt (g j : Nat) (hj : j ≤ g) (Γ : List Ty) (a : Ty) :
    CBV g Γ rep (arrSelf (arrSelf a)) := by
  simpa only [arrSelf,Scan.instArr,specializeHead] using
    (CBV.spec (operandFor j a) hj (repeatTyping g j Γ))

def touch : S := .lam (.app (.app .draw (.lam (.var 0))) (.var 0))
def touchTyping (g : Nat) (Γ : List Ty) (a : Ty) : Native.CBV g Γ touch (arrSelf a) :=
  .lam (.app (.app (drawAt g _ a) (.lam (.var rfl))) (.var rfl))

def nest (f x : S) : S := .app (.app (.app rep rep) f) x

/-- Self-instantiation of the query-controlled functional iterator itself,
not just of identity; valid at every finite binder kind with an arbitrary
actual input type a, which can itself be the polymorphic type polyTy j. -/
def nestTyping {g j Γ a f x} (hj : j ≤ g)
    (df : Native.CBV g Γ f (arrSelf a)) (dx : Native.CBV g Γ x a) :
    Native.CBV g Γ (nest f x) a :=
  .app (.app (.app (repeatAt g j hj Γ (arrSelf a)) (repeatAt g j hj Γ a)) df) dx

def closedExample : S := nest touch selfApply

def exampleTyping (g j : Nat) (hj : j ≤ g) :
    Native.CBV g [] closedExample (polyTy j) :=
  nestTyping hj (touchTyping g [] (polyTy j)) (selfTyping g j hj [])


open FiniteTrace
open StagedOperatorBound
abbrev d := exampleTyping 0 0 (by decide)
def rootCost := StructuralMajorant.assign closedExample
-- Actual impredicative self-application, not a fabricated path or order code.
example : OperatorCertificate.admitted 0 (OperatorCertificate.costSize (OperatorCertificate.extract d)) (OperatorCertificate.extract d) = true := by decide +kernel
example : StructuralMajorant.checked rootCost [(0,43),(5,0)] = true := by decide +kernel
example : StructuralMajorant.compareChecked rootCost [(0,43),(4,0),(5,0)] [(0,43),(5,0)] = some .lt := by decide +kernel
example : StructuralMajorant.checked rootCost [(0,44),(5,0)] = false := by decide +kernel
example : StagedBH.legal spec 0 (boundSource d) = true := by decide +kernel

def path1 : List (Nat × Nat) := [(0,43),(0,0),(0,0),(1,29),(1,0)]
def path2 : List (Nat × Nat) := [(0,43),(0,0),(0,0),(2,33),(1,0)]
example : StructuralMajorant.checked rootCost path1 = true := by decide +kernel
example : StructuralMajorant.checked rootCost path2 = true := by decide +kernel
example : (assignSource d path1).map (fun t => t.supports.length) = some 1 := by decide +kernel
example : (assignSource d path2).map (fun t => t.supports.length) = some 2 := by decide +kernel
example : (do let a ← assignSource d path1; let b ← assignSource d path2; return StagedBH.compare spec a b) = some .lt := by decide +kernel
example : (do let t ← assignSource d path2; return StagedBH.compare spec t (boundSource d)) = some .lt := by decide +kernel
#eval (boundSource d).stage
#eval (boundSource d).supports.length
end StagedCanaries
