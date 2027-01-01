import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardGroundObservation
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

theorem linkInverse (l : Link) (r : Bool) (c i j : Nat) :
    l.get r c i=some j ↔ l.get (!r) c j=some i := by
  induction l generalizing i j with
  | shift n =>
    cases r <;> simp [Link.get] <;> omega
  | lift p l ih =>
    cases i <;> cases j <;> simp [Link.get,ih]

/-- A matched pair of lookup ages may be deleted, but if either
has an inverse image, it is exactly the other. -/
def AgeMatch (l : Link) (dir : Bool) (i j : Nat) : Prop :=
  (∀ k,l.get dir 0 k=some j→k=i) ∧
  (∀ k,l.get (!dir) 0 k=some i→k=j)

theorem AgeMatch.flip {l : Link} {d : Bool} {i j} (h : AgeMatch l d i j) :
    AgeMatch l (!d) j i := ⟨h.2,by simpa using h.1⟩

theorem AgeMatch.zero (l : Link) (d : Bool) : AgeMatch (.lift none l) d 0 0 := by
  constructor <;> intro k hk <;> cases k
  · rfl
  · simp [Link.get] at hk
  · rfl
  · simp [Link.get] at hk

theorem AgeMatch.lift {l : Link} {d : Bool} {i j} (h : AgeMatch l d i j) :
    AgeMatch (.lift none l) d (i+1) (j+1) := by
  constructor <;> intro k hk <;> cases k
  · simp [Link.get] at hk
  · simp [Link.get] at hk
    simp [h.1 _ hk]
  · simp [Link.get] at hk
  · simp [Link.get] at hk
    simp [h.2 _ hk]

theorem AgeMatch.identity (dir : Bool) (i : Nat) : AgeMatch (.shift 0) dir i i := by
  cases dir <;> simp [AgeMatch,Link.get]

theorem AgeMatch.shift (i j : Nat) : AgeMatch (.shift j) false i (i+j) := by
  constructor
  · intro k h
    simp [Link.get] at h
    omega
  · intro k h
    simp [Link.get] at h
    omega

theorem relatedGroundGuard {m d : Nat} {op : ParameterFreeReaders.Op} {Q R : SlotBank}
    {x : Cell} {v : Value} {i j h} {l : Link} {dir : Bool}
    (hm : AgeMatch l dir i j) (hr : Related m d op .out i Q x v) :
    Related m d op .out j R (.guard h l dir x) v := by
  intro u hu
  obtain ⟨k,hk,he⟩:=atomGuardZero hu
  rw [hm.1 k he] at hk
  exact hr _ hk

theorem relatedSlotGuard {m d : Nat} {op : ParameterFreeReaders.Op} {Q R : SlotBank}
    {x : Cell} {v : Value} {i j h r s} {l : Link} {dir : Bool}
    (hm : AgeMatch l dir i j) (he : Q i=R j)
    (hr : Related m d op (.slot i) r Q x v) :
    Related m d op (.slot j) s R (.guard h l dir x) v := by
  intro u hu
  obtain ⟨k,hk,hg⟩:=atomGuardZero hu
  rw [hm.1 k hg] at hk
  exact he ▸ hr _ hk

#print axioms relatedGroundGuard
#print axioms relatedSlotGuard
end Aperture.Graded.Port.DirectReader
