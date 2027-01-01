import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalDeltaRows
/-! One shared context for successive abstraction. A context equality
transport changes only de Bruijn index types, not term syntax. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary

theorem bindCtx_append (xs ys Γ : List Ty) : bindCtx (xs++ys) Γ=bindCtx ys (bindCtx xs Γ) := by
  induction xs generalizing Γ with
  | nil=>rfl
  | cons x xs ih=>exact ih (x::Γ)

def Pack.recontext {Γ Δ xs : List Ty} (h : Γ=Δ) (p : Pack Γ xs) : Pack Δ xs := h ▸ p

theorem Pack.recontext_den {Γ Δ xs : List Ty} (h : Γ=Δ) (p : Pack Γ xs)
    (f : Nat→Nat) (ρ : DEnv Δ) :
    (p.recontext h).den f ρ=p.den f (h.symm ▸ ρ) := by cases h; rfl

theorem bindEnv_append {Γ : List Ty} (xs ys : List Ty) (ρ : DEnv Γ)
    (v : Values xs) (w : Values ys) :
    ((bindCtx_append xs ys Γ) ▸ (bindEnv (xs++ys) ρ (v.append w)) : DEnv (bindCtx ys (bindCtx xs Γ))) =
      (fun {_} i=>bindEnv ys (bindEnv xs ρ v) w i) := by
  induction xs generalizing Γ with
  | nil=>cases v; rfl
  | cons x xs ih=>
    cases v with
    | cons a as=>exact ih (extendD ρ a) as

theorem Pack.abstract_append_den {Γ : List Ty} (xs ys zs : List Ty)
    (p : Pack (bindCtx ys (bindCtx xs Γ)) zs) (f : Nat→Nat) (ρ : DEnv Γ)
    (v : Values xs) (w : Values ys) :
    Values.call (xs++ys) zs
      ((Pack.abstract (xs++ys) Γ (p.recontext (bindCtx_append xs ys Γ).symm)).den f ρ) (v.append w)=
      p.den f (bindEnv ys (bindEnv xs ρ v) w) := by
  rw [Pack.abstract_den,Pack.recontext_den]
  have h:=bindEnv_append xs ys ρ v w
  change p.den f (show DEnv (bindCtx ys (bindCtx xs Γ)) from (bindCtx_append xs ys Γ) ▸ (bindEnv (xs++ys) ρ (v.append w)))=_
  rw [h]

#print axioms Pack.abstract_append_den
end Ground.Elementary
