import NativeReaderClock.PureShapeDialogue
set_option autoImplicit false
set_option maxHeartbeats 250000
namespace NativeQuery.NativeReaderClock
open NativeQuery.NativeAnnotationErasure
open NativeLongAsk.OrderTraversalShape.S
open Aperture.Pure (S liftRen)
open Aperture

def translateShape : Sh→Sh
  | .var i=>.var i
  | .lam b=>.lam (translateShape b)
  | .app f x=>.app (translateShape f) (translateShape x)
  | .gen b=>.lam ((translateShape b).ren (·+1))
  | .spec f=>.app (translateShape f) (decode dummy)
  | .ask f=>.app (translateShape f) (decode thunkDraw)

theorem dummyClosed : ClosedAt 0 (decode dummy) := by simp [decode,dummy,ClosedAt]
-- The binder count follows directly from the fixed closed expression.
theorem thunkDrawClosed : ClosedAt 0 (decode thunkDraw) := by
  simp [decode,thunkDraw,rawDraw,ClosedAt]

theorem translateRen (t : Sh) (r : Nat→Nat) :
    translateShape (t.ren r)=(translateShape t).ren r := by
  induction t generalizing r with
  | var=>rfl
  | lam b ih=>simp only [Shape.ren,translateShape,ih]
  | app f x ihf ihx=>simp only [Shape.ren,translateShape,ihf,ihx]
  | gen b ih=>simp only [Shape.ren,translateShape,ih,renComp]; rfl
  | spec f ih=>simp only [Shape.ren,translateShape,ih,renClosedZero dummyClosed]
  | ask f ih=>simp only [Shape.ren,translateShape,ih,renClosedZero thunkDrawClosed]

theorem translateSub (t : Sh) (σ : Nat→Sh) :
    translateShape (t.sub σ)=(translateShape t).sub (translateShape ∘ σ) := by
  induction t generalizing σ with
  | var=>rfl
  | lam b ih=>
    simp only [Shape.sub,translateShape,ih]
    congr
    funext i
    cases i with
    | zero=>rfl
    | succ i=>exact translateRen _ _
  | app f x ihf ihx=>simp only [Shape.sub,translateShape,ihf,ihx]
  | gen b ih=>simp only [Shape.sub,translateShape,ih,subLift]
  | spec f ih=>simp only [Shape.sub,translateShape,ih,subClosedZero dummyClosed]
  | ask f ih=>simp only [Shape.sub,translateShape,ih,subClosedZero thunkDrawClosed]

theorem translatePlug (b a : Sh) :
    translateShape (plug b a)=plug (translateShape b) (translateShape a) := by
  unfold plug
  rw [translateSub]
  congr; funext i; cases i <;> rfl

theorem decodeLower (t : Sh) (r : Nat→Nat) :
    decode (lower t r)=(translateShape t).ren r := by
  induction t generalizing r with
  | var=>rfl
  | lam b ih=>simp only [lower,decode,translateShape,Shape.ren,ih]; rfl
  | app f x ihf ihx=>simp only [lower,decode,translateShape,Shape.ren,ihf,ihx]
  | gen b ih=>simp only [lower,decode,translateShape,Shape.ren,ih,renComp]; rfl
  | spec f ih=>simp only [lower,decode,translateShape,Shape.ren,ih,renClosedZero dummyClosed]
  | ask f ih=>simp only [lower,decode,translateShape,Shape.ren,ih,renClosedZero thunkDrawClosed]

theorem translateValue {t : Sh} (h : Value t) : Value (translateShape t) := by cases h <;> exact .lam _

theorem translateIterate (f x : Sh) (n : Nat) :
    translateShape (iterate f n x)=iterate (translateShape f) n (translateShape x) := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>simp only [iterate,ih,translateShape]

theorem translateChurch (n : Nat) : translateShape (rawChurch n)=rawChurch n := by
  simp only [rawChurch,translateShape,translateIterate]

theorem translateNum (n : Nat) : translateShape (num n)=.lam ((rawChurch n).ren (·+1)) := by
  rw [nativeNumExact,translateShape,translateChurch]

theorem translateSilentStep {t u : Sh} (h : Step t none u) : Step (translateShape t) none (translateShape u) := by
  generalize h₀ : (none : Option Nat)=o at h
  induction h with
  | beta hv=>rw [translatePlug]; exact .beta (translateValue hv)
  | typeBeta b=>
    change Step (.app (.lam ((translateShape b).ren (·+1))) (decode dummy)) none (translateShape b)
    have e : plug ((translateShape b).ren (·+1)) (decode dummy)=translateShape b := plugLift _ _
    have hstep := Step.beta (b:=(translateShape b).ren (·+1)) (a:=decode dummy) (.lam _)
    rw [e] at hstep
    exact hstep
  | reply=>contradiction
  | appL _ ih=>exact .appL (ih h₀)
  | appR hv _ ih=>exact .appR (translateValue hv) (ih h₀)
  | spec _ ih=>exact .appL (ih h₀)
  | ask _ ih=>exact .appL (ih h₀)

theorem thunkReply (n : Nat) :
    ∃ u,Step (decode thunkDraw) (some n) u ∧ Silent u (translateShape (num n)) := by
  refine ⟨.app (.lam (.lam (.var 1))) (.app (.lam (.spec (.var 0))) (num n)),?_,?_⟩
  · exact .appR (.lam _) (.reply n (.lam _))
  · rw [translateNum]
    apply Silent.trans ((drawAfter n).appR (.lam (.lam (.var 1))))
    exact .next (.beta (.lam _)) (.refl _)

theorem translateReply {t u : Sh} {n : Nat} (h : Step t (some n) u) :
    ∃ v,Step (translateShape t) (some n) v ∧ Silent v (translateShape u) := by
  generalize h₀ : (some n : Option Nat)=o at h
  induction h with
  | beta=>contradiction
  | typeBeta=>contradiction
  | reply m hv=>
    have e : m=n := Option.some.inj h₀.symm
    subst m
    obtain ⟨v,h,s⟩:=thunkReply n
    exact ⟨_,.appR (translateValue hv) h,s.appR (translateValue hv)⟩
  | appL _ ih=>
    obtain ⟨v,h,s⟩:=ih h₀
    exact ⟨_,.appL h,s.appL _⟩
  | appR hv _ ih=>
    obtain ⟨v,h,s⟩:=ih h₀
    exact ⟨_,.appR (translateValue hv) h,s.appR (translateValue hv)⟩
  | spec _ ih=>
    obtain ⟨v,h,s⟩:=ih h₀
    exact ⟨_,.appL h,s.appL _⟩
  | ask _ ih=>
    obtain ⟨v,h,s⟩:=ih h₀
    exact ⟨_,.appL h,s.appL _⟩

theorem translateDialogue {t : Sh} {T : Tree Nat} (h : Dialogue t T) : Dialogue (translateShape t) T := by
  induction h with
  | leaf h=>exact .leaf (translateValue h)
  | silent e _ ih=>exact .silent (translateSilentStep e) ih
  | reply h _ ih=>
    let e := fun n=>Classical.choose (translateReply (h n))
    exact .reply (fun n=>(Classical.choose_spec (translateReply (h n))).1)
      (fun n=>dialogueSilent (Classical.choose_spec (translateReply (h n))).2 (ih n))

#print axioms translateSilentStep
#print axioms translateReply
#print axioms translateDialogue
end NativeQuery.NativeReaderClock
