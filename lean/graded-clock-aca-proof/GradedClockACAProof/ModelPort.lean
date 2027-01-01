import GradedClockACAProof.ModelGuard

/-! The two live root port interfaces. A gate is valid only when the
entire arbitrary-model answer continuation is valid. The actual
protected numeral certificate and typed guard/call/Observe rules
establish this without an answer roster. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.ModelPort
open Aperture.PRA Aperture.PRA.Packed
open Aperture.Graded.ArrowFloor.Arithmetic Aperture.Graded.ArrowFloor.Model
open ModelValue ModelControl ModelGuard

variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
variable {B : Nat → M → Prop} {T : M → M → Prop} {n d : Nat}

theorem numeralSupported (d : Nat) : Supported d Form.numeral := by
  change Fold.bodyOK d Fold.numberBody
  simp [Fold.bodyOK,Fold.numberBody,Form.plain,Form.fits,Form.heightCode]; omega

theorem numberValue (U : Nat → Nat) (r a : M) :
    Value B T n d U Form.numeral (protect (lit d) (frame 7 (pairN a O))) r :=
  FoldModel.protectedNumber n d r a

theorem askAnswerT (C : Physical.BoardClosed n d T) (U : Nat → Nat) (f x k : M)
    (hf : Value B T n d U (.arr Form.numeral .out) f Z) :
    T x (put 10 f k) := by
  have guard := protectValue C (.arr Form.numeral .out) ⟨numeralSupported d,trivial⟩ U Z f hf
  apply Physical.askT C
  intro a
  apply guard _ (numberValue U Z a)
  intro y hy
  exact observeT C y k hy

/-- This is exactly the numerical answer premise at a live Ask,
not merely the cone predicate of the question itself. -/
theorem askChildren (C : Physical.BoardClosed n d T) (U : Nat → Nat) (f : M)
    (hf : Value B T n d U (.arr Form.numeral .out) f Z) :
    ∀ a k, T (protect (lit d) (frame 7 (pairN a O)))
      (put 3 (protect (lit d) f) (put 9 Z k)) := by
  have guard := protectValue C (.arr Form.numeral .out) ⟨numeralSupported d,trivial⟩ U Z f hf
  intro a k
  apply guard _ (numberValue U Z a)
  intro y hy
  exact observeT C y k hy

theorem endLiteral : (lit (Graded.Code.box .endMark) : M) = frame 1 Z := by
  change lit (Graded.Code.box .endMark) = pairN (pairN (lit 1) (lit 0)) (lit 0)
  rw [←litPair,←litPair,Graded.Code.box,Graded.Code.frame]

theorem carriedPayload {u v : M} (eq : consN Z (pairN Z u) = consN Z (pairN Z v)) : u = v := by
  have h := congrArg (fun x=>G (tail x)) eq
  rw [tailCons,tailCons,sndPair,sndPair] at h
  exact h

theorem dotOut (U : Nat → Nat) :
    Value B T n d U .out (dot : M) Z := by
  intro v e
  rw [dotEq,frame,sndPair] at e
  have eq := carriedPayload e
  exact .inl (eq.symm.trans endLiteral.symm)

theorem signalOut (C : Physical.BoardClosed n d T) (U : Nat → Nat) (f : M)
    (hf : Value B T n d U (.arr Form.numeral .out) f Z) :
    Value B T n d U .out (signal f) Z := by
  intro v e
  rw [signal,frame,sndPair] at e
  have eq := carriedPayload e
  exact .inr ⟨f,eq.symm,fun x k=>askAnswerT C U f x k hf⟩

theorem dotRequest (C : Physical.BoardClosed n d T) (U : Nat → Nat) :
    Value B T n d U Form.request (dot : M) Z := by
  intro x hx k hk
  change T x (put 3 dot k)
  apply C
  intro a
  rw [callStep,dotEq,call,frameTag,frameArgs]
  simp (config:={decide:=true}) only [eqvLit,ite_false,condLit]
  exact paysOut (hk _ (protectValue C .out trivial U Z _ (signalOut C U x hx)))

#print axioms askChildren
#print axioms dotRequest
end Aperture.Graded.Port.Numerical.ModelPort
