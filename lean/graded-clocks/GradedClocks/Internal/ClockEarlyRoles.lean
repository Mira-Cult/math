import GradedClocks.Internal.ClockEarlySafety
import GradedClocks.Internal.ClockRoleExecution
set_option autoImplicit false
namespace Aperture.Graded.RoleContext

theorem earlyDotGood (x : V) (k : List I)
    (hs : StateGood (.run x (.call .dot::k))) :
    StateGood (.run (wrap 4 (.tag 0 0 (.gate x))) [.observe]) := by
  cases hs with
  | run hx hk hp =>
    cases hk with
    | call _ nd _ => exact False.elim (nd rfl)
  | call c hx hf cp cl arg hdot hk hp =>
    cases hf
    obtain ⟨h,m,r,y,rfl,hh⟩:=hdot rfl
    exact normalFree (goodWrap (.tagGate _ _ _ rfl hh hx)) (.observe (.nil _)) trivial
  | askSecond n hf hk hp =>
    obtain ⟨h,m,r,y,hd,hh,hf⟩:=hf
    cases hd

theorem earlyStepGood (x : V) (k : List I) (o : I) (a : Nat)
    (hs : StateGood (.run x (o::k))) : StateGood (Early.step (clock 0 4) x k a o) := by
  cases o with
  | call f =>
    cases f <;> try exact stepGood x k _ a hs
    simp only [Early.step]
    split
    · exact stepGood x k _ a hs
    · exact earlyDotGood x k hs
  | _ => exact stepGood x k _ a hs

inductive EarlyReach : State Nat Nat → State Nat Nat → Prop
 | refl (s) : EarlyReach s s
 | next {s t : State Nat Nat} {x : V} {k : List I} {o : I}
     (p : EarlyReach s (.run x (o::k))) (a : Nat)
     (e : Early.step (clock 0 4) x k a o=t) : EarlyReach s t

theorem EarlyReach.good {s t : State Nat Nat} (p : EarlyReach s t) (h : StateGood s) :
 StateGood t := by
 induction p with
 | refl => exact h
 | next p a e ih => exact e ▸ earlyStepGood _ _ _ _ ih

theorem earlyLoopOutside {p n : Nat} {x f : V} {k : List I}
    (h : EarlyReach (step (clock 0 4) .dot [] p .launch) (.run x (.loop n f::k))) :
    Full outside x ∧ Full outside f := by
  have hg := h.good (launchGood p)
  cases hg with
  | run hx hk hp => cases hk with
    | loop hf hb hk => exact ⟨hx,hf⟩

theorem earlyLoopBarriers {p n : Nat} {x f : V} {k : List I}
    (h : EarlyReach (step (clock 0 4) .dot [] p .launch) (.run x (.loop n f::k))) :
    Barrier 0 x ∧ Barrier 1 f := by
  have hg := h.good (launchGood p)
  cases hg with
  | run hx hk hp => cases hk with
    | loop hf hb hk => exact ⟨hp.1,hb⟩
#print axioms earlyStepGood
#print axioms earlyLoopOutside
#print axioms earlyLoopBarriers
end Aperture.Graded.RoleContext
