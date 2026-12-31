import ParameterFreeReaders.AliasBank

namespace ParameterFreeReaders

def NamedTy.Valid (D : List NamedTy) (a : NamedTy) : Prop :=
  a.general ∧ a.namesBelow D.length

/-- Positive local/general grammar, with outermost named-type conversions.
Conversions are typing rules and introduce no extra evaluation event. -/
inductive PositiveTyped (D : List NamedTy) : List NamedTy → Term → NamedTy → Prop where
  | var {Γ i a} : Γ[i]? = some a → a.Valid D → PositiveTyped D Γ (.var i) a
  | num {Γ n} : PositiveTyped D Γ (.num n) .nat
  | lam {Γ a b t} : a.localType → a.Valid D → PositiveTyped D (a::Γ) t b →
      PositiveTyped D Γ (.lam t) (.arr a b)
  | app {Γ a b f x} : PositiveTyped D Γ f (.arr a b) → PositiveTyped D Γ x a →
      PositiveTyped D Γ (.app f x) b
  | gen {Γ a t} : PositiveTyped D (Γ.map (NamedTy.rename Nat.succ)) t a →
      PositiveTyped D Γ (.gen t) (.all a)
  | spec {Γ a b t} : a.localType → a.Valid D → (b.instantiate a).Valid D →
      PositiveTyped D Γ t (.all b) → PositiveTyped D Γ (.spec t) (b.instantiate a)
  | draw {Γ} : PositiveTyped D Γ .draw .nat
  | recur {Γ a n z s} : a.localType → a.Valid D →
      PositiveTyped D Γ n .nat → PositiveTyped D Γ z a →
      PositiveTyped D Γ s (.arr .nat (.arr a a)) → PositiveTyped D Γ (.recur n z s) a
  | prim {Γ c t u} : PositiveTyped D Γ t .nat → PositiveTyped D Γ u .nat →
      PositiveTyped D Γ (.prim c t u) .nat
  | fold {Γ t i A} : D[i]? = some A → PositiveTyped D Γ t A →
      PositiveTyped D Γ t (.named i)
  | unfold {Γ t i A} : D[i]? = some A → PositiveTyped D Γ t (.named i) →
      PositiveTyped D Γ t A

theorem PositiveTyped.expand {D E Γ t a} (bank : Declarations D E)
    (h : PositiveTyped D Γ t a) :
    RawTyped (Γ.map (NamedTy.expand (aliasGet E))) t (a.expand (aliasGet E)) := by
  induction h with
  | var lookup _ =>
    apply RawTyped.var
    simp [List.getElem?_map,lookup]
  | num => exact .num
  | lam _ _ _ ih => exact .lam ih
  | app _ _ ihf ihx => exact .app ihf ihx
  | gen _ ih =>
    apply RawTyped.gen
    simpa only [List.map_map,Function.comp_def,NamedTy.expand_rename _ bank.closed] using ih
  | spec _ _ _ _ ih =>
    rw [NamedTy.expand_instantiate _ bank.closed]
    exact .spec ih
  | draw => exact .draw
  | recur _ _ _ _ _ ihn ihz ihs => exact .recur ihn ihz ihs
  | prim _ _ iht ihu => exact .prim iht ihu
  | fold lookup _ ih =>
    rw [bank.lookup_eq lookup] at ih
    exact ih
  | unfold lookup _ ih =>
    rw [bank.lookup_eq lookup]
    exact ih

/-- Ambient Lean accessibility of the positive grammar, without any
assumption of termination or a chosen semantic alias interpretation.
The finite syntactic declarations determine their expansion. -/
theorem positiveReader_accessible {D t a} (bank : Acyclic D)
    (h : PositiveTyped D [] t a) (op : Op) : Acc (Step op) (.eval t [] .done) := by
  obtain ⟨E,he⟩ := bank.resolve
  exact rawReader_accessible (h.expand he) op

theorem positiveReader_history_wf {D t a} (bank : Acyclic D)
    (h : PositiveTyped D [] t a) (op : Op) :
    WellFounded (fun x y : LegalHistory op t => KB x.val y.val) :=
  History.kb_wellFounded labelStepDet (edgeAcc (positiveReader_accessible bank h op))

#print axioms PositiveTyped.expand
#print axioms positiveReader_accessible
#print axioms positiveReader_history_wf

end ParameterFreeReaders
