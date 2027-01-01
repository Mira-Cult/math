import GradedClocks.ClosedOpening.Board
import GradedClocks.ClosedOpening.Relabel

/-! Closed-interface restriction: Projection. -/


set_option autoImplicit false
namespace Aperture.Graded.Port
open Aperture.Graded.Raw
variable {i j k n m d r p z : Nat}

def forget : Relabel Plan (Stencil 0) Nat Nat := ⟨Plan.fuel,Stencil.h⟩

def template (q : Plan) (d : Nat) : Action Nat Nat → Action Nat Nat
  | .pick i => .pick i
  | .bind _ => .bind (q.fuel-1)
  | .feed _ _ => .feed (q.fuel-1) (q.fuel-1)
  | .seal _ _ => .seal (q.fuel-1) d
  | .replay _ => .replay (q.fuel-1)

theorem shape (q : Plan) (d l a : Nat) :
    template q d ((clock 0 d).select q.fuel l a) = (clock 0 d).select q.fuel l a := by
  cases h : q.fuel with
  | zero => rfl
  | succ k =>
    rcases show a%5=0 ∨ a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 by omega with t|t|t|t|t <;>
      simp [clock,template,h,t]

theorem Plan.bound {q v : Plan} (h : q.childBind = some v) : v.fuel = q.fuel - 1 := by
  unfold childBind at h
  split at h <;> cases h <;> rfl

theorem Plan.chosen {q : Plan} {l x : Nat} {raw : Action Nat Nat} {v : Move}
    (h : q.choice n d l x raw = some v) :
    forget.move v = template q d raw := by
  cases raw with
  | pick =>
    simp only [choice] at h
    split at h <;> cases h <;> rfl
  | bind =>
    cases e : q.childBind with
    | none => simp [choice,e] at h
    | some w =>
      simp [choice,e] at h
      obtain ⟨_,rfl⟩ := h
      exact congrArg Action.bind (Plan.bound e)
  | feed =>
    simp only [choice] at h
    split at h <;> cases h <;> rfl
  | «seal» =>
    cases e : (Form.get d (d+1) x).1.body with
    | none => simp [choice,e] at h
    | some b =>
      simp only [choice,e,Option.bind,bind] at h
      split at h
      · split at h <;> cases h <;> rfl
      · contradiction
  | replay =>
    cases e : (Form.get d (d+1) x).1.body with
    | none => simp [choice,e] at h
    | some b =>
      simp only [choice,e,Option.bind,bind] at h
      split at h <;> cases h <;> rfl

theorem agreesBuild {q : Plan} {l a : Nat} {v : Move}
    (e : q.build n d l a = some v) :
    (clock 0 d).select q.fuel l a = forget.move ((board n d).select q l a) := by
  simp only [board,e,Option.getD]
  unfold Plan.build at e
  simp only at e
  split at e
  · exact ((Plan.chosen e).trans (shape ..)).symm
  · contradiction

#print axioms agreesBuild

end Aperture.Graded.Port


set_option autoImplicit false
namespace Aperture.Graded.Port
open Aperture.Graded.Raw
variable {i j k n m d r p z : Nat}

theorem wireMove (w : Stencil 0) : forget.wire (Raw.decide w) = eraseW (Raw.decide w) := by
  cases Raw.decide w <;> rfl

def forced (a : Nat) : Frame → Nat
  | .wire w _ _ => wireCode w
  | _ => a

theorem unchanged {a : Nat} {op : Frame} (h : legalDigit a op) : forced a op = a := by
  cases op <;> simp_all [legalDigit,forced]

theorem forward (n d : Nat) (x : Cell) (k : List Frame) (a : Nat) (op : Frame) :
    forget.state (step (board n d) x k a op) =
      step (clock 0 d) (forget.box x) (k.map forget.frame) (forced a op) (forget.frame op) ∨
    step (board n d) x k a op = .blocked := by
  cases op with
  | build q l =>
    cases e : q.build n d l.length a with
    | none => exact .inr (Option.some.inj (refuse a x k e))
    | some v => exact .inl (forget.same rfl _ x k (agreesBuild e))
  | wire w z r =>
    left
    apply forget.same rfl
    exact (wireChoice d w).trans (wireMove w).symm
  | _ => exact .inl (forget.same rfl _ x k (by first | exact True.intro | rfl))

theorem shadow {s t : Position} {w : List Nat} (h : play n d s w = some t) :
    ∃ u, Arrow.play (clock 0 d) (forget.state s) w = some u ∧
      (forget.state t = u ∨ t = .blocked) := by
  induction w generalizing s with
  | nil => cases h; exact ⟨_,rfl,.inl rfl⟩
  | cons a w ih =>
    obtain _ | ⟨x,_|⟨op,k⟩⟩ := s <;> try contradiction
    by_cases e : legalDigit a op
    · simp [play,next,e] at h
      rcases forward n d x k a op with f|b
      · rw [unchanged e] at f
        simp only [Relabel.state,List.map_cons,Arrow.play,← f]
        exact ih h
      · rw [b] at h
        cases w with
        | nil => cases h; exact ⟨_,rfl,.inr rfl⟩
        | cons => contradiction
    · simp [play,next,e] at h

theorem original {w : List Nat} (h : accepts n d w) :
    (Arrow.play (clock 0 d) start w).isSome := by
  simp only [accepts,legal,Bool.or_eq_true,Bool.and_eq_true,Option.isSome_iff_exists] at h ⊢
  rcases h with ⟨s,e⟩|⟨_,s,e⟩
  · obtain ⟨t,f,_⟩ := Arrow.shadow _ _ _ _ e
    exact ⟨t,f⟩
  · obtain ⟨t,f,_⟩ := shadow e
    exact ⟨t,f⟩

#print axioms forward
#print axioms original

end Aperture.Graded.Port


set_option autoImplicit false
namespace Aperture.Graded.Port
open Aperture.Graded.Raw
variable {i j k n m d r p z : Nat}

namespace Plan
theorem relax {q : Plan} (r : n ≤ m) (h : q.valid n d) : q.valid m d := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at h ⊢
  refine ⟨⟨⟨h.1.1.1,Form.relax r h.1.1.2⟩,h.1.2⟩,fun v hv => ?_⟩
  have e := h.2 v hv
  cases v with
  | val b =>
    simp only [Entry.check,Bool.and_eq_true] at e ⊢
    exact ⟨Form.relax r e.1,e.2⟩
  | _ => exact e

theorem sealRelax {q : Plan} {f a b : Form} (r : n ≤ m) (h : q.canSeal n d f a b) :
    q.canSeal m d f a b := by
  simp only [canSeal,Bool.and_eq_true] at h ⊢
  exact ⟨⟨Form.relax r h.1.1,h.1.2⟩,h.2⟩

theorem choiceRelax {q : Plan} {l x : Nat} {raw : Action Nat Nat} {v : Move}
    (r : n ≤ m) (h : q.choice n d l x raw = some v) :
    q.choice m d l x raw = some v := by
  cases raw with
  | pick => exact h
  | bind =>
    cases e : q.childBind with
    | none => simp [choice,e] at h
    | some w =>
      simp [choice,e] at h ⊢
      exact ⟨relax r h.1,h.2⟩
  | feed =>
    simp [choice] at h ⊢
    exact ⟨⟨relax r h.1.1,relax r h.1.2⟩,h.2⟩
  | «seal» =>
    cases e : (Form.get d (d+1) x).1.body with
    | none => simp [choice,e] at h
    | some b =>
      simp only [choice,e,Option.bind,bind,Bool.and_eq_true] at h ⊢
      split at h
      · rename_i ok
        rw [ite_eq_left ⟨relax r ok.1,sealRelax r ok.2⟩]
        exact h
      · contradiction
  | replay =>
    cases e : (Form.get d (d+1) x).1.body with
    | none => simp [choice,e] at h
    | some b =>
      simp [choice,e] at h ⊢
      exact ⟨⟨relax r h.1.1,h.1.2⟩,h.2⟩

theorem buildRelax {q : Plan} {l a : Nat} {v : Move}
    (r : n ≤ m) (h : q.build n d l a = some v) : q.build m d l a = some v := by
  simp only [build] at h ⊢
  split at h
  · rename_i ok
    simp only [enabled,Bool.and_eq_true] at ok ⊢
    rw [ite_eq_left ⟨ok.1,⟨relax r ok.2.1,ok.2.2⟩⟩]
    exact choiceRelax r h
  · contradiction
end Plan

theorem rise (r : n ≤ m) (x : Cell) (k : List Frame) (a : Nat) (op : Frame) :
    step (board n d) x k a op = step (board m d) x k a op ∨
    step (board n d) x k a op = .blocked := by
  cases op with
  | build q l =>
    cases h : q.build n d l.length a with
    | none => exact .inr (Option.some.inj (refuse a x k h))
    | some v =>
      left
      simp only [step,board,h,Plan.buildRelax r h]
  | loop i => cases i <;> exact .inl rfl
  | _ => exact .inl rfl

theorem more {s : Position} {w : List Nat} (r : n ≤ m)
    (h : (play n d s w).isSome) : (play m d s w).isSome := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    obtain _ | ⟨x,_|⟨op,k⟩⟩ := s <;> try contradiction
    by_cases e : legalDigit a op
    · simp only [play,next,e,ite_true,Option.bind] at h ⊢
      rcases rise (d:=d) r x k a op with f|b
      · rw [← f]
        exact ih h
      · rw [b] at h
        cases w with
        | nil => rfl
        | cons => contradiction
    · simp [play,next,e] at h

theorem included {w : List Nat} (r : n ≤ m) (h : accepts n d w) : accepts m d w := by
  simp only [accepts,legal,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  rcases h with e | ⟨l,e⟩
  · exact .inl e
  · exact .inr ⟨Nat.lt_of_lt_of_le l r,more r e⟩

#print axioms included

end Aperture.Graded.Port
