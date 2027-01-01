import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardGuardTheorem
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

theorem guardSame (A : Form) (z r s : Nat) (Q R : SlotBank) (l : Link) (dir : Bool)
    (ha : A.fits z) (hg : AgeMatch l dir r s)
    (hs : ∀ i,i<z→AgeMatch l dir i i ∧ Q i=R i) :
    GuardShape A A r s Q R l dir := by
  induction A generalizing z r s Q R l dir with
  | out => exact hg
  | slot i => exact hs i (of_decide_eq_true ha)
  | arr a b ia ib =>
    obtain ⟨h₁,h₂⟩:=(Bool.and_eq_true _ _).mp ha
    exact ⟨ia z r s Q R l dir h₁ hg hs,ib z r s Q R l dir h₂ hg hs⟩
  | closed b ih =>
    intro T hT
    apply ih 1 (r+1) (s+1) (extendSlots T Q) (extendSlots T R) (.lift none l) dir ha hg.lift
    intro i hi
    have e : i=0 := by omega
    subst i
    exact ⟨AgeMatch.zero l dir,rfl⟩
  | fold b ih =>
    intro T hT
    apply ih 1 (r+1) (s+1) (extendSlots T Q) (extendSlots T R) (.lift none l) dir
      ((Bool.and_eq_true _ _).mp ha).1 hg.lift
    intro i hi
    have e : i=0 := by omega
    subst i
    exact ⟨AgeMatch.zero l dir,rfl⟩

theorem guardIdentity (A : Form) (z r : Nat) (Q : SlotBank) (dir : Bool) (h : A.fits z) :
    GuardShape A A r r Q Q (.shift 0) dir :=
  guardSame A z r r Q Q (.shift 0) dir h (AgeMatch.identity dir r)
    (fun i _=>⟨AgeMatch.identity dir i,rfl⟩)

theorem guardRaise (A : Form) (z r : Nat) (Q : SlotBank) (T : Cell→Value→Prop) (h : A.fits z) :
    GuardShape A A.raise r (r+1) Q (extendSlots T Q) (.shift 1) false := by
  induction A generalizing z r Q T with
  | out => exact AgeMatch.shift r 1
  | slot i => exact ⟨AgeMatch.shift i 1,rfl⟩
  | arr a b ia ib =>
    obtain ⟨h₁,h₂⟩:=(Bool.and_eq_true _ _).mp h
    exact ⟨ia z r Q T h₁,ib z r Q T h₂⟩
  | closed b =>
    intro U hU
    apply guardSame b 1 (r+1) (r+1+1) (extendSlots U Q) (extendSlots U (extendSlots T Q))
      (.lift none (.shift 1)) false h (AgeMatch.shift r 1).lift
    intro i hi
    have ei : i=0 := by omega
    subst i
    exact ⟨AgeMatch.zero _ _,rfl⟩
  | fold b =>
    intro U hU
    apply guardSame b 1 (r+1) (r+1+1) (extendSlots U Q) (extendSlots U (extendSlots T Q))
      (.lift none (.shift 1)) false ((Bool.and_eq_true _ _).mp h).1 (AgeMatch.shift r 1).lift
    intro i hi
    have ei : i=0 := by omega
    subst i
    exact ⟨AgeMatch.zero _ _,rfl⟩

theorem padRaise (A : Form) : padRaw A.raise=padRaw A := by
  induction A with
  | out | slot | closed | fold => rfl
  | arr a b ia ib => simp [Form.raise,padRaw,ia,ib]

theorem padValueRaise (A : Form) (e : List Value) (v : Value) :
    padValue A.raise e v=padValue A e v := by
  cases A <;> simp [Form.raise,padValue,padRaise]

theorem relatedWrap {m d : Nat} {op : ParameterFreeReaders.Op} {A : Form} {r z : Nat}
    {Q : SlotBank} {x : Cell} {v : Value}
    (h : A.fits z) (hq : ∀ i,Stable (Q i)) (hr : Related m d op A r Q x v)
    (e : List Value) :
    Related m d op A r Q (wrap d x) (padValue A e v) :=
  (guardBoth m d op A A r r Q Q (.shift 0) false hq hq (guardIdentity A z r Q false h)).1 d x v e hr

theorem relatedRaise {m d : Nat} {op : ParameterFreeReaders.Op} {A : Form} {r z : Nat}
    {Q : SlotBank} {T : Cell→Value→Prop} {x : Cell} {v : Value}
    (h : A.fits z) (hq : ∀ i,Stable (Q i)) (hT : Stable T)
    (hr : Related m d op A r Q x v) (e : List Value) :
    Related m d op A.raise (r+1) (extendSlots T Q) (.guard d (.shift 1) false x)
       (padValue A.raise e v) := by
  rw [padValueRaise]
  exact (guardBoth m d op A A.raise r (r+1) Q (extendSlots T Q) (.shift 1) false hq
    (stableExtend hT hq) (guardRaise A z r Q T h)).1 d x v e hr

#print axioms relatedWrap
#print axioms relatedRaise
end Aperture.Graded.Port.DirectReader
