import OrdinalAnalysisAdaptersAggregate436.EvaluationFuel
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
def Address.asExponent : Address → Option (List Address)
  | .expNil => some []
  | .expCons a b => (asExponent b).map (a::·)
  | _ => none

theorem Address.asExponentExact (xs : List Address) :
  (Address.exponent xs).asExponent=some xs := by
  induction xs <;> simp_all [Address.exponent,Address.asExponent]

theorem Address.asExponentSound {a : Address} {xs : List Address}
    (h : a.asExponent=some xs) : a=Address.exponent xs := by
  induction a generalizing xs <;> simp [Address.asExponent] at h
  · subst xs; rfl
  · rename_i a b ia ib
    cases hh : b.asExponent with
    | none => simp [hh] at h
    | some ys =>
      simp [hh] at h
      subst xs
      rw [ib hh]
      rfl

/-- The same finite fuel bounds evaluation at indexed positions and
the nested admission proof. No test of actual well-foundedness. -/
def admitFuel : Nat → Value → Address → Bool
  | 0,_,_ => false
  | n+1,v,a =>
    match v,a with
    | .one,.unit => true
    | .add x _,.left u => admitFuel n x u
    | .add _ y,.right u => admitFuel n y u
    | .product x y,.product u v => admitFuel n y u && admitFuel n x v
    | .exp x,u =>
      match u.asExponent with
      | none => false
      | some xs => decide (xs.Pairwise (fun a b=>Address.before a b=false)) &&
          xs.all (admitFuel n x)
    | .indexed f,.indexed k u =>
      match runFuel n (.app f (numeral k)) with
      | none => false
      | some v => admitFuel n v u
    | _,_ => false

theorem admitFuelSound {n : Nat} {v : Value} {a : Address}
    (h : admitFuel n v a=true) : Admits v a := by
  induction n generalizing v a with
  | zero => simp [admitFuel] at h
  | succ n ih =>
    cases v with
    | exp x =>
      unfold admitFuel at h
      cases hh : a.asExponent with
      | none => simp [hh] at h
      | some xs =>
        simp [hh] at h
        rw [Address.asExponentSound hh]
        exact .exponent (fun u hu=>ih (h.2 u hu)) h.1
    | indexed f =>
      cases a <;> simp [admitFuel] at h
      rename_i k u
      cases hr : runFuel n (.app f (numeral k)) with
      | none => simp [hr] at h
      | some v =>
        simp [hr] at h
        exact .indexed (runFuelSound hr) (ih h)
    | _ =>
      cases a <;> simp [admitFuel] at h
      all_goals first | exact .one | exact .left (ih h) | exact .right (ih h) | exact .product (ih h.1) (ih h.2)

theorem Admits.fuelComplete {v : Value} {a : Address} (h : Admits v a) :
    ∃ m,∀ n≥m,admitFuel n v a=true := by
  induction h with
  | one => exact ⟨1,fun n hn=>by cases n <;> simp_all [admitFuel]⟩
  | left _ ih =>
    obtain ⟨m,hm⟩:=ih
    exact ⟨m+1,fun n hn=>by cases n with | zero=>omega | succ n=>exact hm n (by omega)⟩
  | right _ ih =>
    obtain ⟨m,hm⟩:=ih
    exact ⟨m+1,fun n hn=>by cases n with | zero=>omega | succ n=>exact hm n (by omega)⟩
  | product _ _ ih₁ ih₂ =>
    obtain ⟨m₁,hm₁⟩ := ih₁
    obtain ⟨m₂,hm₂⟩ := ih₂
    refine ⟨max m₁ m₂+1,?_⟩
    intro n hn
    cases n with
    | zero=>omega
    | succ n=>simp [admitFuel,hm₁ n (by omega),hm₂ n (by omega)]
  | exponent hv hs ih =>
    rename_i a xs
    have hb : ∃ m,∀ n≥m,∀ x∈xs,admitFuel n a x=true := by
      clear hs hv
      induction xs with
      | nil => exact ⟨0,by simp⟩
      | cons x xs il =>
        obtain ⟨m,hm⟩ := ih x (by simp)
        obtain ⟨k,hk⟩ := il (fun y hy=>ih y (by simp [hy]))
        refine ⟨max m k,?_⟩
        intro n hn y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact hm n (by omega)
        · exact hk n (by omega) y hy
    obtain ⟨m,hm⟩ := hb
    refine ⟨m+1,?_⟩
    intro n hn
    cases n with
    | zero=>omega
    | succ n =>
      change (match (Address.exponent xs).asExponent with | none=>false | some ys=>decide (ys.Pairwise (fun a b=>Address.before a b=false)) && ys.all (admitFuel n a))=true
      rw [Address.asExponentExact]
      simp [hs]
      exact hm n (by omega)
  | indexed hr ha ih =>
    obtain ⟨m,hm⟩ := hr.fuelComplete
    obtain ⟨k,hk⟩ := ih
    refine ⟨max m k+1,?_⟩
    intro n hn
    cases n with
    | zero=>omega
    | succ n=>simp [admitFuel,hm n (by omega),hk n (by omega)]

theorem admitFuelExact {v : Value} {a : Address} :
    Admits v a ↔ ∃ n,admitFuel n v a=true :=
  ⟨fun h=>let ⟨m,hm⟩ := h.fuelComplete; ⟨m,hm m (Nat.le_refl _)⟩,
    fun ⟨_,h⟩=>admitFuelSound h⟩

#print axioms admitFuelExact
end NativeLongAsk.OrderSemantic