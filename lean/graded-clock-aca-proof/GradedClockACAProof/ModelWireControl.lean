import GradedClockACAProof.ModelControl
import GradedClockArithmetic.ClosedOpening.ModelGap

/-! Exact paid Wire rules at fixed actual stencils. The selected digit
has its literal child-stencil budget; all other digits are illegal. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Aperture.Graded.Port.Numerical.ModelWireControl
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge
open Aperture.Graded Aperture.Graded.Raw
open Aperture.Graded.ArrowFloor.Arithmetic Aperture.Graded.ArrowFloor.Model
open ModelControl
open scoped Aperture.PRA.Packed
variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
variable {n d : Nat} {T : M → M → Prop}

def wireOp (w : Stencil 0) (z dir : M) : M :=
  pairN (lit 7) (pairN (lit (stencilEncode w)) (pairN z dir))

theorem wireRule (C : Physical.BoardClosed n d T) (w : Stencil 0) (x k z dir : M)
    (p : pays T (Physical.wireAction d x k z dir (lit (decisionCode (Raw.decide w)+1)))) :
    T x (consN (wireOp w z dir) k) := by
  apply C
  intro a
  change pays T (at2 (boardNextPR n d) (pairN x (put 7
    (pairN (lit (stencilEncode w)) (pairN z dir)) k)) a)
  rw [Physical.wire,ModelBuild.wireDecision]
  split
  · exact p
  · rw [Physical.wireAction,condZ]
    intro b k e
    exact False.elim (Equations.nz _ e.symm)

theorem blankT (C : Physical.BoardClosed n d T) (h : Nat) (x k z dir : M)
    (p : T (guardBox (lit d) (gapAt z) (flip dir) x) k) :
    T x (consN (wireOp ⟨h,.blank,Nat.zero_le _⟩ z dir) k) := by
  apply wireRule C
  change pays T (Physical.wireAction d x k z dir (S (lit (Aperture.Batch.encode 0 0))))
  rw [litPair]
  change pays T (Physical.wireAction d x k z dir (consN (lit 0) (lit 0)))
  rw [Physical.wireAction,condNZ (show consN (lit 0:M) (lit 0) ≠ Z from Equations.nz _),headCons,condLit]
  exact paysOut p

theorem hitT (C : Physical.BoardClosed n d T) (h : Nat) (x k z dir : M)
    (p : pays T (ArrowFloor.Arithmetic.hit (lit d) Z x k z dir)) :
    T x (consN (wireOp ⟨h,.hit 0,Nat.zero_le _⟩ z dir) k) := by
  apply wireRule C
  change pays T (Physical.wireAction d x k z dir (S (lit (Aperture.Batch.encode 1 0))))
  rw [litPair]
  change pays T (Physical.wireAction d x k z dir (consN (lit 1) (lit 0)))
  simp (config:={decide:=true}) only [Physical.wireAction,condNZ (show consN (lit 1:M) (lit 0) ≠ Z from Equations.nz _),headCons,tailCons,condLit,eqvLit,ite_true]
  exact p

def arrowFrame (u v : Stencil 0) (z dir x : M) : M :=
  frame 5 (pairN (lit (stencilEncode u)) (pairN (lit (stencilEncode v)) (pairN z (pairN dir x))))

def pairFrame (u : Stencil 0) (z dir x : M) : M :=
  frame 6 (pairN (lit (stencilEncode u)) (pairN z (pairN dir x)))

theorem arrowT (C : Physical.BoardClosed n d T) (u v : Wire 0) (h : Nat)
    (fit : (Wire.arr u v).height ≤ h) (x k z dir : M)
    (p : T (protect (lit d) (arrowFrame ⟨h-1,u,by simp [Wire.height] at fit; omega⟩
      ⟨h-1,v,by simp [Wire.height] at fit; omega⟩ z dir x)) k) :
    T x (consN (wireOp ⟨h,.arr u v,fit⟩ z dir) k) := by
  apply wireRule C
  let us : Stencil 0 := ⟨h-1,u,by simp [Wire.height] at fit; omega⟩
  let vs : Stencil 0 := ⟨h-1,v,by simp [Wire.height] at fit; omega⟩
  change pays T (Physical.wireAction d x k z dir (S (lit
    (Aperture.Batch.encode 2 (Aperture.Batch.encode (stencilEncode us) (stencilEncode vs))))))
  rw [litPair,litPair]
  change pays T (Physical.wireAction d x k z dir
    (consN (lit 2) (pairN (lit (stencilEncode us)) (lit (stencilEncode vs)))))
  simp (config:={decide:=true}) only [Physical.wireAction,
    condNZ (show consN (lit 2:M) (pairN (lit (stencilEncode us)) (lit (stencilEncode vs))) ≠ Z from Equations.nz _),
    headCons,tailCons,condLit,eqvLit,ite_true,ite_false,fstPair,sndPair]
  exact paysOut p

theorem pairT (C : Physical.BoardClosed n d T) (u : Wire 0) (h : Nat)
    (fit : (Wire.pair u).height ≤ h) (x k z dir : M)
    (p : T (protect (lit d) (pairFrame ⟨h-1,u,by simp [Wire.height] at fit; omega⟩ z dir x)) k) :
    T x (consN (wireOp ⟨h,.pair u,fit⟩ z dir) k) := by
  apply wireRule C
  let us : Stencil 0 := ⟨h-1,u,by simp [Wire.height] at fit; omega⟩
  change pays T (Physical.wireAction d x k z dir (S (lit
    (Aperture.Batch.encode 3 (stencilEncode us)))))
  rw [litPair]
  change pays T (Physical.wireAction d x k z dir (consN (lit 3) (lit (stencilEncode us))))
  simp (config:={decide:=true}) only [Physical.wireAction,
    condNZ (show consN (lit 3:M) (lit (stencilEncode us)) ≠ Z from Equations.nz _),
    headCons,tailCons,condLit,eqvLit,ite_true,ite_false]
  exact paysOut p

theorem callArrowT (C : Physical.BoardClosed n d T) (u v : Stencil 0) (z dir f x k : M)
    (p : T x (consN (wireOp u z (flip dir))
      (put 3 (protect (lit d) f) (consN (wireOp v z dir) k)))) :
    T x (put 3 (arrowFrame u v z dir f) k) := by
  apply C
  intro a
  rw [callStep,call,arrowFrame,frameTag,frameArgs]
  simp (config:={decide:=true}) only [eqvLit,ite_false,ite_true]
  rw [arrowCall,fstPair,sndPair,fstPair,sndPair,fstPair,sndPair,fstPair,sndPair]
  exact paysOut p

theorem openPairT (C : Physical.BoardClosed n d T) (u : Stencil 0) (z dir f k : M)
    (p : T (protect (lit d) f) (put 4 Z (consN (wireOp u (S z) dir) k))) :
    T (pairFrame u z dir f) (put 4 Z k) := by
  apply C
  intro a
  rw [openingStep,ArrowFloor.Arithmetic.opening,pairFrame,frameTag,frameArgs]
  simp (config:={decide:=true}) only [eqvLit,ite_false,ite_true,fstPair,sndPair]
  exact paysOut p

#print axioms arrowT
#print axioms callArrowT
#print axioms openPairT
end Aperture.Graded.Port.Numerical.ModelWireControl
