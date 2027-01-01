import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardWireRaw
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

def bodyRaw (t : Term) : Term := match t with | .lam b=>b | _=>.num 0
def wireConfig {A : Form} (w : WireShape A) (v : Value) (e : List Value) : Config :=
  .call (.lam (bodyRaw (wireRaw w)) e) v .done

theorem wireRawLambda {A : Form} (w : WireShape A) :
    wireRaw w=.lam (bodyRaw (wireRaw w)) := by cases w <;> rfl

theorem wireBlankCore {m d : Nat} {op : ParameterFreeReaders.Op} {S : Cell→Value→Prop}
    (stable : Stable S) (A : Form) (x : Cell) (v : Value) (e : List Value)
    (h z : Nat) (dir : Bool)
    (hr : S (.guard d (gap z) (!dir) x) v) :
    LocalSim m d op S (.run x [.wire ⟨h,.blank,by simp [Raw.Wire.height]⟩ z dir])
      (wireConfig (.blank A) v e) := by
  apply LocalSim.quiet (.step rfl (.refl _) : QuietPath op (wireConfig (.blank A) v e)
    (.eval (rawTick (.var 0)) (v::e) .done))
  apply localPay stable
  intro a ha
  change LocalSim m d op S (.run (.guard d (gap z) (!dir) x) []) (.eval (.var 0) (v::e) .done)
  intro hp hc
  rw [physicalTreeReturn,←totalReaderAcc hc,totalReaderVar op (v::e) 0 v rfl]
  exact ⟨v,hr,.refl _⟩

theorem wireHitCore {m d : Nat} {op : ParameterFreeReaders.Op} {S : Cell→Value→Prop}
    (stable : Stable S) (A : Form) (x : Cell) (v : Value) (e : List Value)
    (h : Nat) (dir : Bool)
    (hr : ∀ y,step (board m d) x [] 0 (.wire ⟨h,.hit 0,by simp [Raw.Wire.height]⟩ 0 dir)
      =.run y []→S y (padValue A (v::e) v))
    (terminal : ∃ y,step (board m d) x [] 0 (.wire ⟨h,.hit 0,by simp [Raw.Wire.height]⟩ 0 dir)
      =.run y [] ∨ step (board m d) x [] 0 (.wire ⟨h,.hit 0,by simp [Raw.Wire.height]⟩ 0 dir)=.blocked) :
    LocalSim m d op S (.run x [.wire ⟨h,.hit 0,by simp [Raw.Wire.height]⟩ 0 dir])
      (wireConfig (.marked A) v e) := by
  apply LocalSim.quiet (.step rfl (.refl _) : QuietPath op (wireConfig (.marked A) v e)
    (.eval (rawTick (.app (padRaw A) (.var 0))) (v::e) .done))
  apply localPay stable
  intro a ha
  have same : step (board m d) x [] a (.wire ⟨h,.hit 0,by simp [Raw.Wire.height]⟩ 0 dir)=
      step (board m d) x [] 0 (.wire ⟨h,.hit 0,by simp [Raw.Wire.height]⟩ 0 dir) := rfl
  obtain ⟨y,hy⟩:=terminal
  rcases hy with hy|hy
  · rw [same,hy]
    intro hp hc
    rw [physicalTreeReturn,padApplyTree,totalReaderVar op (v::e) 0 v rfl]
    exact ⟨_,hr y hy,.refl _⟩
  · rw [same,hy]
    exact localBlocked

theorem wireMarkedForward {m d : Nat} {op : ParameterFreeReaders.Op} {D : Form}
    {z r : Nat} {Q R : SlotBank} (hD : D.fits z) (stable : ∀ i,Stable (R i))
    (hs : Q 0=Related m d op D r R) (x : Cell) (v : Value) (e : List Value)
    (h : Nat) (hr : Related m d op (.slot 0) (r+1) Q x v) :
    LocalSim m d op (Related m d op D r R)
      (.run x [.wire ⟨h,.hit 0,by simp [Raw.Wire.height]⟩ 0 false])
      (wireConfig (.marked D) v e) := by
  apply wireHitCore (relatedStable m d op D r R stable)
  · intro y hy
    change hit d 0 false 0 x []=.run y [] at hy
    cases ha : atom (wrap d x) with
    | none => simp [hit,ha] at hy
    | some w =>
      obtain ⟨c,i,u⟩:=w
      by_cases he : c=0 ∧ i=0
      · obtain ⟨rfl,rfl⟩:=he
        by_cases hu : saved u=true
        · simp [hit,ha,hu] at hy
          subst y
          have hh := hr u ((wrapZero d x 0 u).mp ha)
          rw [hs] at hh
          exact relatedWrap hD stable hh (v::e)
        · simp [hit,ha,hu] at hy
      · cases c <;> cases i <;> simp_all [hit] <;> exact ⟨x,trivial⟩
  · change ∃ y,hit d 0 false 0 x []=.run y [] ∨ hit d 0 false 0 x []=.blocked
    cases ha : atom (wrap d x) with
    | none => exact ⟨x,.inr (by simp [hit,ha])⟩
    | some w =>
      obtain ⟨c,i,u⟩:=w
      by_cases he : c=0 ∧ i=0
      · obtain ⟨rfl,rfl⟩:=he
        by_cases hu : saved u=true
        · exact ⟨.guard d (.shift 0) false u,.inl (by simp [hit,ha,hu])⟩
        · exact ⟨x,.inr (by simp [hit,ha,hu])⟩
      · cases c <;> cases i <;> simp_all [hit] <;> exact ⟨x,trivial⟩

theorem wireMarkedReverse {m d : Nat} {op : ParameterFreeReaders.Op} {D : Form}
    {z r : Nat} {Q R : SlotBank} (hD : D.fits z) (stable : ∀ i,Stable (R i))
    (stableQ : ∀ i,Stable (Q i)) (hs : Q 0=Related m d op D r R)
    (x : Cell) (v : Value) (e : List Value) (h : Nat) (hr : Related m d op D r R x v) :
    LocalSim m d op (Related m d op (.slot 0) (r+1) Q)
      (.run x [.wire ⟨h,.hit 0,by simp [Raw.Wire.height]⟩ 0 true])
      (wireConfig (.marked D) v e) := by
  apply wireHitCore (relatedStable m d op (.slot 0) (r+1) Q stableQ)
  · intro y hy
    change State.run (wrap d (.tag 0 0 (.guard d (.shift 0) true x))) []=.run y [] at hy
    cases hy
    intro u hu
    have e' := (wrapZero d _ 0 u).mp hu
    simp [atom] at e'
    subst u
    rw [hs]
    exact (guardBoth m d op D D r r R R (.shift 0) true stable stable
      (guardIdentity D z r R true hD)).1 d x v (v::e) hr
  · exact ⟨_,.inl rfl⟩

#print axioms wireMarkedForward
#print axioms wireMarkedReverse
end Aperture.Graded.Port.DirectReader
