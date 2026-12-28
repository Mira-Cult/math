import GradedClocks.Internal.ApertureContinuation

namespace Aperture.Pure
open Syntax (Proper Argument normalize)

variable {Γ Δ : List Proper} {ρ : Env} {r : Nat → Nat} {a b : Proper} {m : S}

structure Slot (Δ : List Proper) (t : T) (a : Proper) where
  index : Nat
  term : t = .var index
  lookup : Δ[index]? = some a

def Maps (Γ Δ : List Proper) (ρ : Env) :=
  ∀ {i : Nat} {a}, Γ[i]? = some a → Slot Δ (ρ i) (V a)

def Maps.rename (d : Maps Γ Δ ρ) {Θ} (h : Ren Δ Θ r) : Maps Γ Θ (ren r ∘ ρ) := by
  intro i a e
  let j := d e
  exact ⟨r j.index, congrArg (ren r) j.term,h j.lookup⟩

def Maps.body (d : Maps Γ Δ ρ) :
    Maps (a::Γ) (.arr (V b) .ground::V a::Δ) (bodyEnv ρ) := by
  intro i u e
  cases i with
  | zero =>
    have eq : a = u := Option.some.inj e
    subst u
    exact ⟨1,rfl,rfl⟩
  | succ i =>
    let j := d (i := i) e
    exact ⟨j.index+2, congrArg twice j.term,j.lookup⟩

def Maps.bumped (d : Maps Γ Δ ρ) (op : Bool) :
    Maps (Γ.map (bump op)) (Δ.map (bump op)) ρ := by
  intro i u e
  rw [List.getElem?_map] at e
  cases g : Γ[i]? with
  | none => simp [g] at e
  | some a =>
    rw [g] at e
    have eq : bump op a = u := Option.some.inj e
    subst u
    let j := d g
    exact ⟨j.index,j.term, by rw [List.getElem?_map,j.lookup]; simp [bump,vWeak]⟩

def imageOf (ρ : Env) : S → T
  | .var i => ρ i
  | .lam u => closure u ρ
  | _ => .z

theorem compileValue (v : ValueForm m) (ρ k) :
    compile m ρ k = plug k (imageOf ρ m) := by
  cases m <;> first | rfl | contradiction

structure Typed (Γ : List Proper) (m : S) (a : Proper) where
  code : ∀ {Δ ρ k}, Maps Γ Δ ρ → Accept Δ (V a) k → Deriv Δ (compile m ρ k) .ground
  value : ∀ {Δ ρ}, Maps Γ Δ ρ → ValueForm m → Deriv Δ (imageOf ρ m) (V a)

def fromValue (v : ValueForm m)
    (d : ∀ {Δ ρ}, Maps Γ Δ ρ → Deriv Δ (imageOf ρ m) (V a)) : Typed Γ m a :=
  ⟨fun h k => by rw [compileValue v]; exact Accept.run k (d h),fun h _ => d h⟩

def atInstance (x : Argument) {t} (d : Deriv Δ t (V (.all x.operator a))) :
    Deriv Δ t (V (normalize x a)) := by
  rw [vNorm]
  apply Deriv.spec
  cases x <;> exact d

def CBV.typed {Γ m a} (d : CBV Γ m a) : Typed Γ m a := by
  match d with
  | .var e =>
    refine fromValue (by trivial) ?_
    intro Δ ρ h
    let j := h e
    rw [imageOf,j.term]
    exact .var j.lookup
  | .lam u =>
    refine fromValue (by trivial) ?_
    intro Δ ρ h
    exact .lam (.lam (u.typed.code (Maps.body h) (acceptCall (.var (i := 0) rfl))))
  | .app f x =>
    refine ⟨?_, fun _ v => False.elim v⟩
    intro Δ ρ k h cont
    apply f.typed.code (k := argK _ ρ k) h
    intro Θ r hr v hv
    rw [renArg,plugArg]
    exact x.typed.code (Maps.rename h hr) (acceptApply hv (Accept.rename cont hr))
  | .draw =>
    refine ⟨?_, fun _ v => False.elim v⟩
    intro Δ ρ k _ cont
    exact .q (.lam (Accept.run (Accept.rename cont (r := Nat.succ) (fun e => e)) (typedNum Δ)))
  | .gen v u =>
    apply fromValue v
    intro Δ ρ h
    exact .gen (u.typed.value (Maps.bumped h _) v)
  | .spec x u =>
    refine ⟨?_, fun h v => atInstance x (u.typed.value h v)⟩
    intro Δ ρ k h cont
    apply u.typed.code h
    intro Θ r hr v hv
    exact cont hr (atInstance x hv)

def typedSeed (d : CBV [] m a) : Deriv [] (seed m) .ground := by
  apply d.typed.code
  · intro i b e; simp at e
  · intro Δ r h v hv; exact .z

end Aperture.Pure
