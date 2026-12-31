import ParameterFreeReaders.Execution

namespace ParameterFreeReaders

/-- Underlying System-F type assignment without the parameter-free
syntactic restriction. Used only as an ambient semantic target for
expanding acyclic named types. -/
inductive RawTyped : List Ty → Term → Ty → Prop where
  | var {Γ i a} : Γ[i]? = some a → RawTyped Γ (.var i) a
  | num {Γ n} : RawTyped Γ (.num n) .nat
  | lam {Γ a b t} : RawTyped (a::Γ) t b → RawTyped Γ (.lam t) (.arr a b)
  | app {Γ a b f x} : RawTyped Γ f (.arr a b) → RawTyped Γ x a → RawTyped Γ (.app f x) b
  | gen {Γ a t} : RawTyped (Γ.map (Ty.rename Nat.succ)) t a → RawTyped Γ (.gen t) (.all a)
  | spec {Γ a b t} : RawTyped Γ t (.all b) → RawTyped Γ (.spec t) (b.instantiate a)
  | draw {Γ} : RawTyped Γ .draw .nat
  | recur {Γ a n z s} : RawTyped Γ n .nat → RawTyped Γ z a →
      RawTyped Γ s (.arr .nat (.arr a a)) → RawTyped Γ (.recur n z s) a
  | prim {Γ c t u} : RawTyped Γ t .nat → RawTyped Γ u .nat → RawTyped Γ (.prim c t u) .nat

theorem Typed.raw {Γ t a} (h : Typed Γ t a) : RawTyped Γ t a := by
  induction h with
  | var lookup _ => exact .var lookup
  | num => exact .num
  | lam _ _ ih => exact .lam ih
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | gen _ _ ih => exact .gen ih
  | spec _ _ _ ih => exact .spec ih
  | draw => exact .draw
  | recur _ _ _ ih₁ ih₂ ih₃ => exact .recur ih₁ ih₂ ih₃
  | prim _ _ ih₁ ih₂ => exact .prim ih₁ ih₂

/-- The same candidate proof in the ambient logic handles the full
erased System-F grammar. This deliberately makes no object-theory
claim at the impredicative universal. -/
theorem rawFundamental {Γ t a} (h : RawTyped Γ t a) (op : Op)
    (ρ : Assignment) (e : List Value) (he : EnvGood op ρ Γ e) :
    Comp op (interp op a ρ) t e := by
  induction h generalizing ρ e with
  | var lookup =>
    obtain ⟨v,hv,hval⟩ := he _ _ lookup
    exact Continuation.lookupVar hv hval
  | num => exact Continuation.numeral _
  | lam ht ih =>
    apply Continuation.lambda
    intro v hv
    exact ih ρ (v::e) (envCons he hv)
  | app hf hx ihf ihx =>
    exact Continuation.application (ihf ρ e he) (ihx ρ e he)
  | gen ht ih =>
    apply Continuation.generalize
    intro C
    exact ih (extend C ρ) e (envLift he C)
  | spec ht ih =>
    rw [interp_instantiate]
    exact Continuation.specialize _ (ih ρ e he)
  | draw => exact Continuation.draw
  | recur hn hz hs ihn ihz ihs =>
    exact Continuation.recursion (ihn ρ e he) (ihz ρ e he) (ihs ρ e he)
  | prim ht hu iht ihu =>
    exact Continuation.primitive (iht ρ e he) (ihu ρ e he)

theorem rawReader_accessible {t a} (h : RawTyped [] t a) (op : Op) :
    Acc (Step op) (.eval t [] .done) := by
  have he : EnvGood op (fun _ => numerals) [] [] := by
    intro i b hb
    simp at hb
  exact rawFundamental h op _ _ he .done (doneGood op _)

theorem rawReader_history_wf {t a} (h : RawTyped [] t a) (op : Op) :
    WellFounded (fun x y : LegalHistory op t => KB x.val y.val) :=
  History.kb_wellFounded labelStepDet (edgeAcc (rawReader_accessible h op))

#print axioms rawFundamental
#print axioms rawReader_history_wf

end ParameterFreeReaders
