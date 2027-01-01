import NativeReaderClock.ThunkShapeSimulation
import NativeSelectionLaws
import NativeTerminalTrace
import OrderCPSReductions
set_option autoImplicit false
namespace NativeQuery.NativeReaderClock
open NativeQuery.NativeAnnotationErasure
open NativeLongAsk.OrderTraversalShape.S
open NativeLongAsk.OrderCPS (eraseSelected)
open NativeLongAsk (Term Selected CN Kind)
open Aperture

def quote : Sh→Term
  | .var i=>.var i
  | .lam b=>.lam CN (quote b)
  | .app f x=>.app (quote f) (quote x)
  | .gen b=>.gen .star (quote b)
  | .spec f=>.spec (quote f) CN
  | .ask f=>.ask (quote f)

theorem shapeQuote (t : Sh) : shape (quote t)=t := by
  induction t <;> simp_all [quote,shape]

theorem stepDet {t u v : Sh} {o : Option Nat} (h : Step t o u) (k : Step t o v) : u=v := by
  obtain ⟨a,ha,ea⟩:=liftStep h (quote t) (shapeQuote t)
  obtain ⟨b,hb,eb⟩:=liftStep k (quote t) (shapeQuote t)
  rw [←ea,←eb,NativeQuery.NativeTerminalTrace.selectedDet ha hb]

theorem modeConflict {t u v : Sh} {n : Nat} (h : Step t none u) (k : Step t (some n) v) : False := by
  obtain ⟨a,ha,_⟩:=liftStep h (quote t) (shapeQuote t)
  obtain ⟨b,hb,_⟩:=liftStep k (quote t) (shapeQuote t)
  have e := (NativeLongAsk.mode_selected ha).symm.trans (NativeLongAsk.mode_selected hb)
  change (1 : Nat)=2 at e; omega

theorem valueNoStep {t u : Sh} {o : Option Nat} (h : Value t) (k : Step t o u) : False := by cases h <;> cases k

theorem dialogueConsumeSilent {t u : Sh} {T : Tree Nat}
    (h : Dialogue t T) (k : Step t none u) : Dialogue u T := by
  cases h with
  | leaf h=>exact False.elim (valueNoStep h k)
  | silent e h=>exact (stepDet e k) ▸ h
  | reply h _=>exact False.elim (modeConflict k (h 0))

theorem dialogueConsumeSilents {t u : Sh} {T : Tree Nat}
    (h : Dialogue t T) (k : Silent t u) : Dialogue u T := by
  induction k with
  | refl=>exact h
  | next e _ ih=>exact ih (dialogueConsumeSilent h e)

theorem dialogueConsumeReply {t u : Sh} {T : Tree Nat} {n : Nat}
    (h : Dialogue t T) (k : Step t (some n) u) :
    ∃ f : Nat→Tree Nat,T=.node f ∧ Dialogue u (f n) := by
  cases h with
  | leaf h=>exact False.elim (valueNoStep h k)
  | silent e _=>exact False.elim (modeConflict e k)
  | reply e d=>exact ⟨_,rfl,(stepDet (e n) k) ▸ d n⟩

def ShapeStepRel (u t : Sh) : Prop := ∃ o,Step t o u

theorem dialogueAccessible {t : Sh} {T : Tree Nat} (h : Dialogue t T) : Acc ShapeStepRel t := by
  induction h with
  | leaf h=>exact Acc.intro _ (fun u ⟨o,k⟩=>False.elim (valueNoStep h k))
  | silent e _ ih=>
    apply Acc.intro
    rintro u ⟨o,k⟩
    cases o with
    | none=>exact (stepDet e k) ▸ ih
    | some n=>exact False.elim (modeConflict e k)
  | reply e _ ih=>
    apply Acc.intro
    rintro u ⟨o,k⟩
    cases o with
    | none=>exact False.elim (modeConflict k (e 0))
    | some n=>exact (stepDet (e n) k) ▸ ih n

theorem silentAfterPath {a b c : Sh} (h : Silent b c)
    (p : Relation.TransGen ShapeStepRel b a) : Relation.TransGen ShapeStepRel c a := by
  induction h with
  | refl=>exact p
  | next e _ ih=>exact ih ((Relation.TransGen.single ⟨none,e⟩).trans p)

def nativeRep (t : Term) : Sh := translateShape (shape t)

theorem nativeStepPath {t u : Term} {o : Option Nat} (h : Selected t o u) :
    Relation.TransGen ShapeStepRel (nativeRep u) (nativeRep t) := by
  have h' := eraseSelected h
  cases o with
  | none=>exact .single ⟨none,translateSilentStep h'⟩
  | some n=>
    obtain ⟨v,e,s⟩:=translateReply h'
    exact silentAfterPath s (.single ⟨some n,e⟩)

theorem nativeAccessible {t : Term} {T : Tree Nat} (h : Dialogue (nativeRep t) T) :
    Acc (fun u t : Term=>∃ o,Selected t o u) t :=
  Subrelation.accessible (fun h=>nativeStepPath h.choose_spec)
    (InvImage.accessible nativeRep (dialogueAccessible h).transGen)

theorem consumeNativeSilent {t u : Term} {T : Tree Nat}
    (d : Dialogue (nativeRep t) T) (h : NativeLazyReceipt.Silent t u) :
    Dialogue (nativeRep u) T := by
  induction h with
  | refl=>exact d
  | step e _ ih=>exact ih (dialogueConsumeSilent d (translateSilentStep (eraseSelected e)))

theorem consumeNativeReply {t u : Term} {T : Tree Nat} {n : Nat}
    (d : Dialogue (nativeRep t) T) (h : Selected t (some n) u) :
    ∃ f : Nat→Tree Nat,T=.node f ∧ Dialogue (nativeRep u) (f n) := by
  obtain ⟨v,e,s⟩:=translateReply (eraseSelected h)
  obtain ⟨f,he,hd⟩:=dialogueConsumeReply d e
  exact ⟨f,he,dialogueConsumeSilents hd s⟩

#print axioms nativeAccessible
#print axioms consumeNativeReply
end NativeQuery.NativeReaderClock
