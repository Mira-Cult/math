import ParameterFreeReaders.ParameterFreeAliases
import ParameterFreeReaders.ChronologicalLevel

namespace ParameterFreeReaders

/-- An ordinary erased typing derivation equipped with a finite roster
of its concrete type annotations. The roster is only a source object:
the execution term itself is unchanged. -/
inductive RosterTyped (P : List Ty) : List Ty → Term → Ty → Prop where
  | var {Γ i a} : Γ[i]?=some a → a∈P → RosterTyped P Γ (.var i) a
  | num {Γ n} : RosterTyped P Γ (.num n) .nat
  | lam {Γ a b t} : a∈P → RosterTyped P (a::Γ) t b → RosterTyped P Γ (.lam t) (.arr a b)
  | app {Γ a b f x} : RosterTyped P Γ f (.arr a b) → RosterTyped P Γ x a →
      RosterTyped P Γ (.app f x) b
  | gen {Γ a t} : .all a∈P → RosterTyped P (Γ.map (Ty.rename Nat.succ)) t a →
      RosterTyped P Γ (.gen t) (.all a)
  | spec {Γ a b t} : a∈P → .all b∈P → b.instantiate a∈P → RosterTyped P Γ t (.all b) →
      RosterTyped P Γ (.spec t) (b.instantiate a)
  | draw {Γ} : RosterTyped P Γ .draw .nat
  | recur {Γ a n z s} : a∈P → RosterTyped P Γ n .nat → RosterTyped P Γ z a →
      RosterTyped P Γ s (.arr .nat (.arr a a)) → RosterTyped P Γ (.recur n z s) a
  | prim {Γ c t u} : RosterTyped P Γ t .nat → RosterTyped P Γ u .nat →
      RosterTyped P Γ (.prim c t u) .nat

theorem RosterTyped.mono {P Q Γ t a} (h : RosterTyped P Γ t a)
    (hPQ : ∀ a∈P,a∈Q) : RosterTyped Q Γ t a := by
  induction h with
  | var h ha => exact .var h (hPQ _ ha)
  | num => exact .num
  | lam ha h ih => exact .lam (hPQ _ ha) ih
  | app h₁ h₂ i₁ i₂ => exact .app i₁ i₂
  | gen ha h ih => exact .gen (hPQ _ ha) ih
  | spec ha hb hc h ih => exact .spec (hPQ _ ha) (hPQ _ hb) (hPQ _ hc) ih
  | draw => exact .draw
  | recur ha hn hz hs i₁ i₂ i₃ => exact .recur (hPQ _ ha) i₁ i₂ i₃
  | prim ht hu it iu => exact .prim it iu

/-- Every admitted parameter-free derivation has a finite roster of
actual annotations, all of which are parameter-free. -/
theorem Typed.roster {Γ t a} (h : Typed Γ t a) :
    ∃ P : List Ty, (∀ a∈P,a.parameterFree) ∧ RosterTyped P Γ t a := by
  induction h with
  | @var Γ i a hl hp =>
    exact ⟨[a],fun b hb=>by have he := List.mem_singleton.mp hb; subst b; exact hp,
      .var hl (List.mem_singleton.mpr rfl)⟩
  | num => exact ⟨[],fun a h=>False.elim (by cases h),.num⟩
  | @lam Γ a b t hp ht ih =>
    obtain ⟨P,hP,d⟩ := ih
    refine ⟨a::P,?_,.lam (by simp) (d.mono (fun a h=>List.mem_cons_of_mem _ h))⟩
    intro b hb
    rcases List.mem_cons.mp hb with he|he
    · subst b; exact hp
    · exact hP _ he
  | app hf hx if' ix =>
    obtain ⟨P,hP,dP⟩ := if'
    obtain ⟨Q,hQ,dQ⟩ := ix
    refine ⟨P++Q,?_,.app (dP.mono (fun a h=>List.mem_append.mpr (Or.inl h)))
      (dQ.mono (fun a h=>List.mem_append.mpr (Or.inr h)))⟩
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact hP a h
    · exact hQ a h
  | @gen Γ a t hc ht ih =>
    obtain ⟨P,hP,dP⟩ := ih
    refine ⟨.all a::P,?_,.gen (by simp) (dP.mono (fun a h=>List.mem_cons_of_mem _ h))⟩
    intro b hb
    rcases List.mem_cons.mp hb with h|h
    · subst b; exact ⟨hc,ht.parameterFree⟩
    · exact hP _ h
  | @spec Γ a b t ha hb ht ih =>
    obtain ⟨P,hP,dP⟩ := ih
    refine ⟨a::Ty.all b::b.instantiate a::P,?_,
      .spec (by simp) (by simp) (by simp) (dP.mono (fun a h=>by simp [h]))⟩
    intro u hu
    simp only [List.mem_cons] at hu
    rcases hu with rfl|rfl|rfl|h
    · exact ha
    · exact ht.parameterFree
    · exact hb
    · exact hP u h
  | draw => exact ⟨[],fun a h=>False.elim (by cases h),.draw⟩
  | @recur Γ a n z s hn hz hs i₁ i₂ i₃ =>
    obtain ⟨P,hP,dP⟩ := i₁
    obtain ⟨Q,hQ,dQ⟩ := i₂
    obtain ⟨R,hR,dR⟩ := i₃
    refine ⟨a::P++Q++R,?_,
      .recur (by simp) (dP.mono (fun a h=>by simp [h]))
        (dQ.mono (fun a h=>by simp [h])) (dR.mono (fun a h=>by simp [h]))⟩
    intro u hu
    simp only [List.mem_cons,List.mem_append] at hu
    rcases hu with ((rfl|h)|h)|h
    · exact hz.parameterFree
    · exact hP u h
    · exact hQ u h
    · exact hR u h
  | prim ht hu it iu =>
    obtain ⟨P,hP,dP⟩ := it
    obtain ⟨Q,hQ,dQ⟩ := iu
    refine ⟨P++Q,?_,.prim (dP.mono (fun a h=>List.mem_append.mpr (Or.inl h)))
      (dQ.mono (fun a h=>List.mem_append.mpr (Or.inr h)))⟩
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact hP _ h
    · exact hQ _ h

/-- The ordered naming of closed universals embeds the actual
parameter-free derivation. Every type used as an argument or
accumulator becomes local, and gen/spec use the exact fold/unfold
declaration. No extra runtime instruction is introduced. -/
theorem RosterTyped.toPositive {P Γ t a} (h : RosterTyped P Γ t a)
    (hP : ∀ a∈P,a.parameterFree) (hΓ : ∀ a∈Γ,a.parameterFree) :
    PositiveTyped (namedBank (aliasPool P)) (Γ.map (Ty.localize (aliasPool P))) t
      (a.localize (aliasPool P)) := by
  let E := aliasPool P
  let D := namedBank E
  have hD : D.length=E.length := by simp [D,namedBank]
  have hR := aliasPoolRoster P hP
  have valid (a : Ty) (ha : a∈P) : (a.localize E).Valid D :=
    Ty.localizeValid E D hD a (aliasPoolCovers P ha)
  have universalLookup (a : Ty) (ha : .all a∈P) :
      D[E.idxOf (.all a)]?=some (.all (a.localize E)) :=
    hR.lookupUniversal a (aliasPoolCovers P ha _ (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))))
  induction h with
  | @var Γ i a hl ha => exact .var (by simp [List.getElem?_map,hl]) (valid a ha)
  | num => exact .num
  | @lam Γ a b t ha ht ih =>
    exact .lam (Ty.localizeLocal E a) (valid a ha) (ih (fun u hu=>by
      rcases List.mem_cons.mp hu with rfl|hu
      · exact hP _ ha
      · exact hΓ _ hu))
  | app hf hx i₁ i₂ => exact .app (i₁ hΓ) (i₂ hΓ)
  | @gen Γ a t ha ht ih =>
    have hc : ∀ u∈Γ.map (Ty.rename Nat.succ),u.parameterFree := by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      exact v.pfRename (hΓ v hv) Nat.succ
    have hen : (Γ.map (Ty.rename Nat.succ)).map (Ty.localize E)=
        (Γ.map (Ty.localize E)).map (NamedTy.rename Nat.succ) := by
      rw [List.map_map,List.map_map]
      apply List.map_congr_left
      intro u hu
      exact Ty.localizeRename _ _ (hΓ _ hu) _
    exact .fold (universalLookup a ha) (.gen (by rw [←hen]; exact ih hc))
  | @spec Γ a b t ha hb hc ht ih =>
    have hbody : b.parameterFree := (hP _ hb).2
    have he := Ty.localizeInstantiate E a b hbody
    rw [he]
    apply PositiveTyped.spec (Ty.localizeLocal E a) (valid a ha)
    · rw [←he]
      exact valid _ hc
    · exact .unfold (universalLookup b hb) (ih hΓ)
  | draw => exact .draw
  | recur ha hn hz hs i₁ i₂ i₃ =>
    exact .recur (Ty.localizeLocal E _) (valid _ ha) (i₁ hΓ) (i₂ hΓ) (i₃ hΓ)
  | prim ht hu i₁ i₂ => exact .prim (i₁ hΓ) (i₂ hΓ)

/-- Parameter-free readers are a sublanguage of the positive
named-reader grammar, with exactly the same runtime term. -/
theorem Typed.positiveEmbedding {t a} (h : Typed [] t a) :
    ∃ D A, Acyclic D ∧ PositiveTyped D [] t A := by
  obtain ⟨P,hP,hd⟩ := h.roster
  exact ⟨_,_,(aliasPoolRoster P hP).bankAcyclic,hd.toPositive hP (fun _ h=>False.elim (by cases h))⟩

theorem LevelTyped.roster {m Γ t a} (h : LevelTyped m Γ t a) :
    ∃ P : List Ty, (∀ a∈P,AtLevel m a) ∧ RosterTyped P Γ t a := by
  induction h with
  | @var Γ i a hl hp =>
    exact ⟨[a],fun b hb=>by have he := List.mem_singleton.mp hb; subst b; exact hp,
      .var hl (List.mem_singleton.mpr rfl)⟩
  | num => exact ⟨[],fun a h=>False.elim (by cases h),.num⟩
  | @lam Γ a b t hp ht ih =>
    obtain ⟨P,hP,d⟩ := ih
    refine ⟨a::P,?_,.lam (by simp) (d.mono (fun a h=>List.mem_cons_of_mem _ h))⟩
    intro b hb
    rcases List.mem_cons.mp hb with he|he
    · subst b; exact hp
    · exact hP _ he
  | app hf hx if' ix =>
    obtain ⟨P,hP,dP⟩ := if'
    obtain ⟨Q,hQ,dQ⟩ := ix
    refine ⟨P++Q,?_,.app (dP.mono (fun a h=>List.mem_append.mpr (Or.inl h)))
      (dQ.mono (fun a h=>List.mem_append.mpr (Or.inr h)))⟩
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact hP a h
    · exact hQ a h
  | @gen Γ a t hc hl ht ih =>
    obtain ⟨P,hP,dP⟩ := ih
    refine ⟨.all a::P,?_,.gen (by simp) (dP.mono (fun a h=>List.mem_cons_of_mem _ h))⟩
    intro b hb
    rcases List.mem_cons.mp hb with h|h
    · subst b; exact ⟨⟨hc,ht.atLevel.1⟩,hl⟩
    · exact hP _ h
  | @spec Γ a b t ha hb ht ih =>
    obtain ⟨P,hP,dP⟩ := ih
    refine ⟨a::Ty.all b::b.instantiate a::P,?_,
      .spec (by simp) (by simp) (by simp) (dP.mono (fun a h=>by simp [h]))⟩
    intro u hu
    simp only [List.mem_cons] at hu
    rcases hu with rfl|rfl|rfl|h
    · exact ha
    · exact ht.atLevel
    · exact hb
    · exact hP u h
  | draw => exact ⟨[],fun a h=>False.elim (by cases h),.draw⟩
  | @recur Γ a n z s hn hz hs i₁ i₂ i₃ =>
    obtain ⟨P,hP,dP⟩ := i₁
    obtain ⟨Q,hQ,dQ⟩ := i₂
    obtain ⟨R,hR,dR⟩ := i₃
    refine ⟨a::P++Q++R,?_,
      .recur (by simp) (dP.mono (fun a h=>by simp [h]))
        (dQ.mono (fun a h=>by simp [h])) (dR.mono (fun a h=>by simp [h]))⟩
    intro u hu
    simp only [List.mem_cons,List.mem_append] at hu
    rcases hu with ((rfl|h)|h)|h
    · exact hz.atLevel
    · exact hP u h
    · exact hQ u h
    · exact hR u h
  | prim ht hu it iu =>
    obtain ⟨P,hP,dP⟩ := it
    obtain ⟨Q,hQ,dQ⟩ := iu
    refine ⟨P++Q,?_,.prim (dP.mono (fun a h=>List.mem_append.mpr (Or.inl h)))
      (dQ.mono (fun a h=>List.mem_append.mpr (Or.inr h)))⟩
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact hP _ h
    · exact hQ _ h

/-- At finite typing level m the actual declaration bank has a
strict dependency grading in 1,...,m. Thus aliases at the same grade
can be represented by one tagged inductive row. -/
theorem LevelTyped.positiveEmbedding {m t a} (h : LevelTyped m [] t a) :
    ∃ D A, ∃ grade : Nat → Nat, Acyclic D ∧ PositiveTyped D [] t A ∧
      ∀ i U,D[i]?=some U → 0<grade i ∧ grade i≤m ∧
        ∀ j∈U.references,grade j<grade i := by
  obtain ⟨P,hP,hd⟩ := h.roster
  have hp' : ∀ a∈P,a.parameterFree := fun a ha=>(hP a ha).1
  exact ⟨_,_,aliasLevel (aliasPool P),(aliasPoolRoster P hp').bankAcyclic,
    hd.toPositive hp' (fun _ h=>False.elim (by cases h)),
    aliasPoolLevel P hp' m (fun a ha=>(hP a ha).2)⟩

#print axioms LevelTyped.positiveEmbedding
#print axioms Typed.roster
#print axioms RosterTyped.toPositive
#print axioms Typed.positiveEmbedding

end ParameterFreeReaders
