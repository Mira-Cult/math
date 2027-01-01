import GradedClockACAProof.ModelGuard

/-! Native numerical folds, using full arithmetic induction in the
model on the actual loop counter. The induction applies to every
reply, standard or nonstandard. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.ModelNumber
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Arithmetic Aperture.Graded.ArrowFloor.Model
open Aperture.Graded.ArrowFloor.Candidate
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open ModelValue ModelLogical ModelControl ModelGuard
open scoped Aperture.PRA.Packed

variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
variable {B : Nat → M → Prop} {n d : Nat} {Q : Relation 2}

/-- Inputs: counter, step function and ground age. -/
def loopFormula (T A : Relation 2) : Relation 3 :=
  .all (.imp (Logical.atTwo A (.proj 0) (.proj 3))
    (Logical.G T A (pair (constant 8) (pair (.proj 1) (.proj 2))) (.proj 0) (.proj 3)))

theorem loopRead (B : Nat → M → Prop) (T A : Relation 2) (i f r : M) :
    modelHolds B (loopFormula T A) (args3 i f r) ↔
      ∀ x,Rel B A x r → ModelValue.Good (Rel B T) (fun y=>Rel B A y r) (pairN (lit 8) (pairN i f)) x := by
  simp only [loopFormula,modelHolds,ModelLogical.atTwo,ModelLogical.cont,
    Equations.proj,pairE,constE]
  rfl

theorem allLoop (I : FullInduction B) (C : Physical.BoardClosed n d (Rel B Q))
    (A : Relation 2) (f r : M)
    (step : ∀ x,Rel B A x r →
      ModelValue.Good (Rel B Q) (fun y=>Rel B A y r) (pairN (lit 3) (protect (lit d) f)) x) :
    ∀ i x,Rel B A x r → ModelValue.Good (Rel B Q) (fun y=>Rel B A y r) (pairN (lit 8) (pairN i f)) x := by
  have eq (i : M) : Fin.cases i (args2 f r) = args3 i f r := rfl
  have run : ∀ i, modelHolds B (loopFormula Q A) (Fin.cases i (args2 f r)) := by
    apply I
    · rw [eq,loopRead]
      intro x hx k hk
      exact loopZero C _ _ _ (hk _ hx)
    · intro i h
      rw [eq,loopRead] at h ⊢
      intro x hx k hk
      apply loopSucc C
      apply step x hx
      intro y hy
      exact h y hy k hk
  intro i
  have h := run i
  rw [eq,loopRead] at h
  exact h

def atomSlot (Y : Nat) : Relation 2 := Logical.sees (Logical.slot Y) .zero (.proj 0)

theorem atomSlotRead (B : Nat → M → Prop) (Y : Nat) (x r : M) :
    Rel B (atomSlot Y) x r ↔ Sees (B Y) Z x := by
  unfold Rel atomSlot
  rw [ModelLogical.sees]
  simp only [Equations.proj,Equations.zero,Logical.slot,modelHolds]
  rfl

theorem iteratorValue (I : FullInduction B) (C : Physical.BoardClosed n d (Rel B Q))
    (Y : Nat) (r i f : M)
    (h : Value B (Rel B Q) n d (fun _=>Y) (.arr (.slot 0) (.slot 0)) f r) :
    Value B (Rel B Q) n d (fun _=>Y) (.arr (.slot 0) (.slot 0))
      (frame 8 (pairN i f)) r := by
  have hf := protectValue C (.arr (.slot 0) (.slot 0)) (by trivial) (fun _=>Y) r f h
  have step : ∀ x,Rel B (atomSlot Y) x r →
      ModelValue.Good (Rel B Q) (fun y=>Rel B (atomSlot Y) y r) (pairN (lit 3) (protect (lit d) f)) x := by
    intro x hx k hk
    apply hf x ((atomSlotRead B Y x r).mp hx)
    intro y hy
    exact hk _ ((atomSlotRead B Y y r).mpr hy)
  intro x hx k hk
  change Rel B Q x (put 3 (frame 8 (pairN i f)) k)
  apply C
  intro a
  rw [callStep,call,frameTag,frameArgs]
  simp (config:={decide:=true}) only [eqvLit,ite_false,ite_true,condLit]
  apply paysOut
  apply allLoop I C (atomSlot Y) f r step i x ((atomSlotRead B Y x r).mpr hx)
  intro y hy
  exact hk _ ((atomSlotRead B Y y r).mp hy)

theorem numberBodyValue (I : FullInduction B) (C : Physical.BoardClosed n d (Rel B Q))
    (Y : Nat) (r i flag : M) :
    Value B (Rel B Q) n d (fun _=>Y) Fold.numberBody (frame 7 (pairN i flag)) r := by
  intro f hf k hk
  change Rel B Q f (put 3 (frame 7 (pairN i flag)) k)
  apply C
  intro a
  rw [callStep,call,frameTag,frameArgs]
  simp (config:={decide:=true}) only [eqvLit,ite_false,ite_true,condLit,fstPair]
  exact paysOut (hk _ (protectValue C (.arr (.slot 0) (.slot 0)) (by trivial)
    (fun _=>Y) r _ (iteratorValue I C Y r i f hf)))

theorem numberOpening (I : FullInduction B) (C : Physical.BoardClosed n d (Rel B Q))
    (r i : M) :
    Value B (Rel B Q) n d (fun _=>0) (.closed Fold.numberBody) (frame 7 (pairN i O)) r := by
  intro Y k hk
  rw [openingCode]
  change Rel B Q (frame 7 (pairN i O)) (put 4 Z k)
  apply C
  intro a
  rw [openingStep,ArrowFloor.Arithmetic.opening,frameTag,frameArgs]
  simp (config:={decide:=true}) only [eqvLit,ite_false,ite_true,sndPair,fstPair,O,condS]
  exact paysOut (hk _ (protectValue C Fold.numberBody (by trivial) (fun _=>Y)
    (S r) _ (numberBodyValue I C Y (S r) i Z)))

#print axioms allLoop
#print axioms numberOpening
end Aperture.Graded.Port.Numerical.ModelNumber
