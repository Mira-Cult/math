import GradedClocks.Internal.ClockFrameNormalize
set_option autoImplicit false
namespace Aperture.Graded.RoleContext.PrivateFrames

theorem dotArgumentReady {x : V} {k : List I}
 (hg : StateGood (.run x (.call .dot::k))) : GateReady x := by
 cases hg with
 | run hx hk hp =>
    cases hk with
    | call _ nd _ => exact False.elim (nd rfl)
 | call c hx hf cp cl arg hdot hk hp =>
    cases hf
    obtain ⟨h,m,r,y,rfl,hh⟩:=hdot rfl
    exact ⟨h,m,r,y,rfl,hh,hx⟩
 | askSecond n hf hk hp =>
    obtain ⟨h,m,r,y,hd,hh,hf⟩:=hf
    cases hd

theorem Birth.ready {x f : V} {u k : List I} {n : Nat}
 (h : Birth x u f n) (hg : StateGood (.run x (u++k))) : GateReady f := by
 induction h with
 | here => exact dotArgumentReady hg
 | next a ho e h ih => exact ih (frameStepGood a ho e hg)

/-- Raw birth reached inside the local call stage following a literal
numeric reply to the gate. -/
def GateBirth (f g : V) (a : Nat) : Prop :=
 ∃ n, Birth (wrap 4 (.num a true)) [.call (wrap 4 f)] g n

theorem gateBirthReady {f g : V} {a : Nat} (hf : GateReady f) (h : GateBirth f g a) : GateReady g := by
 obtain ⟨n,hn⟩:=h
 exact hn.ready (k:=[.observe]) (.askFirst a hf (.nil _) trivial)

theorem gateBirthNormalize {f f' g : V} {a : Nat} (hf : GateReady f) (hf' : GateReady f')
 (hm : BoxMatch NormRel f f') (h : GateBirth f g a) :
 ∃ g', GateBirth f' g' (normCount a) ∧ GateReady g' ∧ BoxMatch NormRel g g' := by
 obtain ⟨n,hn⟩:=h
 obtain ⟨g',m,hgm,hmatch⟩:=hn.normalize (k:=[.observe]) (l:=[.observe])
   (.guard (.num (show NormRel a (normCount a) from rfl) true)) (.call (.guard hm) .nil)
   (.askFirst a hf (.nil _) trivial) (.askFirst (normCount a) hf' (.nil _) trivial)
 exact ⟨g',⟨m,hgm⟩,gateBirthReady hf' ⟨m,hgm⟩,hmatch⟩

#print axioms Birth.ready
#print axioms gateBirthNormalize
end Aperture.Graded.RoleContext.PrivateFrames
