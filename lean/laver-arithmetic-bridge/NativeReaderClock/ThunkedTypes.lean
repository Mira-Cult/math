import GradedClocks.Internal.ApertureTierRuns
import GradedClocks.Internal.ApertureTierAlias
set_option autoImplicit false
namespace NativeQuery.NativeReaderClock
open Aperture.Tier
open Aperture.Tier.Native
open Aperture.Pure (S ValueForm)

/-- Type of a native Church numeral after preserving its suspended
universal body by a pure dummy application. The dummy has the existing
ordinary, unthunked N type. -/
def thunkCN : Ty := .all 0 (.arr N (.arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0))))
def dummy : S := .lam (.lam (.var 0))
def thunkDraw : S := .app (.lam (.lam (.var 1))) .draw

def dummyTyped (g : Nat) (Γ : List Ty) : CBV g Γ dummy N :=
  .gen trivial (.lam (.lam (.var rfl)))

def thunkNumTyped (g : Nat) (Γ : List Ty) :
    CBV g Γ (.lam (.lam (.var 1))) (.arr N thunkCN) := by
  apply CBV.lam
  unfold thunkCN
  apply CBV.gen (j:=0) (m:=.lam (.var 1)) trivial
  apply CBV.lam
  let bod := Ty.arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0))
  have h : CBV g (N::(N::Γ).map (rename (bump 0))) (.var 1) N := .var rfl
  exact CBV.spec (j:=0) (a:=bod) (.var 0) (Nat.zero_le g) h

def thunkDrawTyped (g : Nat) (Γ : List Ty) : CBV g Γ thunkDraw thunkCN :=
  .app (thunkNumTyped g Γ) .draw

/-- Exact generalized type abstraction becomes a value regardless of
whether the original universal body performs further observations. -/
def thunkGenTyped {g j : Nat} {Γ : List Ty} {m : S} {a : Ty}
    (d : CBV g (N::Γ.map (rename (bump j))) m a) :
    CBV g Γ (.lam m) (.all j (.arr N a)) :=
  .gen trivial (.lam d)

/-- Type instantiation forces its suspended body using the already typed
pure dummy; this introduces no draw. -/
def thunkSpecTyped {g j : Nat} {Γ : List Ty} {m : S} {a x : Ty}
    (hj : j≤g) (d : CBV g Γ m (.all j (.arr N a))) :
    CBV g Γ (.app m dummy) (inst j 0 x a) := by
  have h := CBV.spec (j:=j) x hj d
  rw [Scan.instArr,instN] at h
  exact .app h (dummyTyped g Γ)

def thunkAskTyped {g : Nat} {Γ : List Ty} {m : S} {a : Ty}
    (d : CBV g Γ m (.arr thunkCN a)) : CBV g Γ (.app m thunkDraw) a :=
  .app d (thunkDrawTyped g Γ)

#print axioms thunkNumTyped
#print axioms thunkDrawTyped
#print axioms thunkGenTyped
#print axioms thunkSpecTyped
#print axioms thunkAskTyped
end NativeQuery.NativeReaderClock
