import GentzenSocketTethers

/-! Invert the 29 instruction forms, retaining the same arithmetic level at every step. -/
namespace Gentzen.Reducer.Mix.Output
open Z3Source
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000
set_option pp.proofs false

variable {c : Ctx} {L R I J K : List Fm} {a b : Fm} {w : World} {n : Nat}

variable {A B : List Pf} {a : Stamp}

theorem backwards (h : push a A = some B) (z : Stack n B) : Stack n A := by
  cases a with
  | id a => exact leaf (.id a) h z
  | botL => exact leaf (.botL) h z
  | wkL a =>
    cases A with
    | nil => cases h
    | cons p A => exact oneUp (p:=p) (fun c => c) (fun _ => rfl) (.wkL a p) (by intro c g; simp [infer,g]) h z
  | wkR a =>
    cases A with
    | nil => cases h
    | cons p A => exact oneUp (p:=p) (fun c => c) (fun _ => rfl) (.wkR a p) (by intro c g; simp [infer,g]) h z
  | ctrL =>
    cases A with
    | nil => cases h
    | cons p A => exact oneUp (p:=p) (fun c => c) (fun _ => rfl) (.ctrL p) (by intro c g; simp [infer,g]) h z
  | ctrR =>
    cases A with
    | nil => cases h
    | cons p A => exact oneUp (p:=p) (fun c => c) (fun _ => rfl) (.ctrR p) (by intro c g; simp [infer,g]) h z
  | unfocusL k =>
    cases A with
    | nil => cases h
    | cons p A => exact oneUp (p:=p) (fun c => c) (fun _ => rfl) (.unfocusL k p) (by intro c g; simp [infer,g]) h z
  | unfocusR k =>
    cases A with
    | nil => cases h
    | cons p A => exact oneUp (p:=p) (fun c => c) (fun _ => rfl) (.unfocusR k p) (by intro c g; simp [infer,g]) h z
  | cut a =>
    rcases A with _ | ⟨q,(_ | ⟨p,A⟩)⟩
    · cases h
    · cases h
    exact twoUp (p:=p) (q:=q) (.cut a p q) (by intro c g; simp [infer,g])
      (by intro c g; cases e : infer c p <;> simp [infer,e,g]) h z
  | negL =>
    cases A with
    | nil => cases h
    | cons p A => exact oneUp (p:=p) (fun c => c) (fun _ => rfl) (.negL p) (by intro c g; simp [infer,g]) h z
  | negR =>
    cases A with
    | nil => cases h
    | cons p A => exact oneUp (p:=p) (fun c => c) (fun _ => rfl) (.negR p) (by intro c g; simp [infer,g]) h z
  | impL =>
    rcases A with _ | ⟨q,(_ | ⟨p,A⟩)⟩
    · cases h
    · cases h
    exact twoUp (p:=p) (q:=q) (.impL p q) (by intro c g; simp [infer,g])
      (by intro c g; cases e : infer c p <;> simp [infer,e,g]) h z
  | impR =>
    cases A with
    | nil => cases h
    | cons p A => exact oneUp (p:=p) (fun c => c) (fun _ => rfl) (.impR p) (by intro c g; simp [infer,g]) h z
  | andL1 b =>
    cases A with
    | nil => cases h
    | cons p A => exact oneUp (p:=p) (fun c => c) (fun _ => rfl) (.andL1 b p) (by intro c g; simp [infer,g]) h z
  | andL2 a =>
    cases A with
    | nil => cases h
    | cons p A => exact oneUp (p:=p) (fun c => c) (fun _ => rfl) (.andL2 a p) (by intro c g; simp [infer,g]) h z
  | andR =>
    rcases A with _ | ⟨q,(_ | ⟨p,A⟩)⟩
    · cases h
    · cases h
    exact twoUp (p:=p) (q:=q) (.andR p q) (by intro c g; simp [infer,g])
      (by intro c g; cases e : infer c p <;> simp [infer,e,g]) h z
  | orL =>
    rcases A with _ | ⟨q,(_ | ⟨p,A⟩)⟩
    · cases h
    · cases h
    exact twoUp (p:=p) (q:=q) (.orL p q) (by intro c g; simp [infer,g])
      (by intro c g; cases e : infer c p <;> simp [infer,e,g]) h z
  | orR1 b =>
    cases A with
    | nil => cases h
    | cons p A => exact oneUp (p:=p) (fun c => c) (fun _ => rfl) (.orR1 b p) (by intro c g; simp [infer,g]) h z
  | orR2 a =>
    cases A with
    | nil => cases h
    | cons p A => exact oneUp (p:=p) (fun c => c) (fun _ => rfl) (.orR2 a p) (by intro c g; simp [infer,g]) h z
  | allL s body w =>
    cases A with
    | nil => cases h
    | cons p A => exact oneUp (p:=p) (fun c => c) (fun _ => rfl) (.allL s body w p) (by intro c g; simp [infer,g]) h z
  | allR s body side =>
    cases A with
    | nil => cases h
    | cons p A => exact oneUp (p:=p) (fun c => Ctx.push c s) (fun c => Ctx.push_length c s) (.allR s body side p) (by intro c g; simp [infer,g]) h z
  | exR s body w =>
    cases A with
    | nil => cases h
    | cons p A => exact oneUp (p:=p) (fun c => c) (fun _ => rfl) (.exR s body w p) (by intro c g; simp [infer,g]) h z
  | exL s body side =>
    cases A with
    | nil => cases h
    | cons p A => exact oneUp (p:=p) (fun c => Ctx.push c s) (fun c => Ctx.push_length c s) (.exL s body side p) (by intro c g; simp [infer,g]) h z
  | comp elem phi => exact leaf (.comp elem phi) h z
  | ext elem => exact leaf (.ext elem) h z
  | ind phi => exact leaf (.ind phi) h z
  | eqRefl s t => exact leaf (.eqRefl s t) h z
  | eqSubst s t1 t2 phi => exact leaf (.eqSubst s t1 t2 phi) h z
  | pa ax => exact leaf (.pa ax) h z

theorem before {xs : List Stamp} (e : exec xs A = some B) (z : Stack n B) : Stack n A := by
  induction xs generalizing A with
  | nil => simp only [exec,Option.some.injEq] at e; exact e.symm ▸ z
  | cons a xs ih =>
    rw [exec] at e
    obtain ⟨C,h,w⟩ := Option.bind_eq_some_iff.mp e
    exact backwards h (ih w)

end Gentzen.Reducer.Mix.Output

#print axioms Gentzen.Reducer.Mix.Output.backwards
#print axioms Gentzen.Reducer.Mix.Output.before
