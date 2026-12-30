import CollapsingOrdinals.StagedBH
/-! A pointwise trace decoration does not change the staged order. The
finite trace comparator may inspect the undecorated trace and its finite
incidence callbacks, not the extra certificate identity. -/
namespace StagedBH
universe u v
variable {A : Type u} {B : Type v}
def mapTerm (f : A → B) : Term A → Term B
  | .omega s n => .omega s n
  | .psi s t xs => .psi s (f t) (listMap xs)
where
  listMap : List (Term A) → List (Term B)
    | [] => []
    | x::xs => mapTerm f x :: listMap xs

theorem mapList (f : A → B) (xs : List (Term A)) : mapTerm.listMap f xs = xs.map (mapTerm f) := by
  induction xs <;> simp_all [mapTerm.listMap]
@[simp] theorem mapOmega (f : A → B) (s n : Nat) :
    mapTerm f (.omega s n) = .omega s n := rfl
@[simp] theorem mapPsi (f : A → B) (s : Nat) (t : A) (xs : List (Term A)) :
    mapTerm f (.psi s t xs) = .psi s (f t) (xs.map (mapTerm f)) := by simp [mapTerm,mapList]
@[simp] theorem mapStage (f : A → B) (a : Term A) : (mapTerm f a).stage = a.stage := by cases a <;> simp [Term.stage]

theorem incidenceMap (f : A → B)
    (cmpA : Term A → Term A → Ordering) (cmpB : Term B → Term B → Ordering)
    (h : ∀ a b, cmpB (mapTerm f a) (mapTerm f b)=cmpA a b)
    (xs ys : List (Term A)) :
    incidenceCmp cmpB (xs.map (mapTerm f)) (ys.map (mapTerm f)) = incidenceCmp cmpA xs ys := by
  funext i j
  simp only [incidenceCmp,List.getElem?_map]
  cases xs[i]? <;> cases ys[j]? <;> simp [h]

theorem compareMapFuel (aSpec : TraceSpec A) (bSpec : TraceSpec B) (f : A → B)
    (hc : ∀ t u cross, bSpec.cmp (f t) (f u) cross = aSpec.cmp t u cross) :
    ∀ n a b, cmpFuel bSpec n (mapTerm f a) (mapTerm f b)=cmpFuel aSpec n a b := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a b
    cases a <;> cases b <;> simp only [cmpFuel,mapOmega,mapPsi,Term.stage]
    rename_i s t xs q u ys
    rw [List.any_map,List.any_map]
    have h1 : ys.any ((fun y => cmpFuel bSpec n (.psi s (f t) (xs.map (mapTerm f))) y != .gt) ∘ mapTerm f) =
        ys.any (fun y => cmpFuel aSpec n (.psi s t xs) y != .gt) := by
      apply listAnyCongr
      intro y _
      change (cmpFuel bSpec n (.psi s (f t) (xs.map (mapTerm f))) (mapTerm f y) != .gt) = _
      rw [← mapPsi, ih]
    have h2 : xs.any ((fun x => cmpFuel bSpec n (.psi q (f u) (ys.map (mapTerm f))) x != .gt) ∘ mapTerm f) =
        xs.any (fun x => cmpFuel aSpec n (.psi q u ys) x != .gt) := by
      apply listAnyCongr
      intro x _
      change (cmpFuel bSpec n (.psi q (f u) (ys.map (mapTerm f))) (mapTerm f x) != .gt) = _
      rw [← mapPsi, ih]
    rw [h1,h2,incidenceMap f _ _ ih,hc]

theorem compareMap (aSpec : TraceSpec A) (bSpec : TraceSpec B) (f : A → B)
    (hc : ∀ t u cross, bSpec.cmp (f t) (f u) cross = aSpec.cmp t u cross)
    (a b : Term A) : compare bSpec (mapTerm f a) (mapTerm f b) = compare aSpec a b := by
  let n := max (a.size+b.size) ((mapTerm f a).size+(mapTerm f b).size)
  have hl : a.size+b.size≤n := Nat.le_max_left _ _
  have hr : (mapTerm f a).size+(mapTerm f b).size≤n := Nat.le_max_right _ _
  unfold compare fuelFor
  calc
    _ = cmpFuel bSpec n (mapTerm f a) (mapTerm f b) := cmpFuelStable bSpec _ n _ _ (Nat.le_add_right _ _) hr
    _ = cmpFuel aSpec n a b := compareMapFuel aSpec bSpec f hc _ _ _
    _ = _ := cmpFuelStable aSpec n _ _ _ hl (Nat.le_add_right _ _)

theorem strictIncMap (aSpec : TraceSpec A) (bSpec : TraceSpec B) (f : A → B)
    (hc : ∀ t u cross, bSpec.cmp (f t) (f u) cross = aSpec.cmp t u cross) : ∀ xs,
    strictInc bSpec (xs.map (mapTerm f)) = strictInc aSpec xs := by
  intro xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      simp only [List.map_cons,strictInc,compareMap aSpec bSpec f hc]
      rw [←List.map_cons,ih]

theorem legalMap (aSpec : TraceSpec A) (bSpec : TraceSpec B) (f : A → B)
    (hc : ∀ t u cross, bSpec.cmp (f t) (f u) cross = aSpec.cmp t u cross)
    (hl : ∀ g s t n, aSpec.legal g s t n=true → bSpec.legal g s (f t) n=true) :
    ∀ a g, legal aSpec g a=true → legal bSpec g (mapTerm f a)=true := by
  suffices aux : ∀ n a g, a.size≤n → legal aSpec g a=true → legal bSpec g (mapTerm f a)=true from
    fun a g h => aux _ a g (Nat.le_refl _) h
  intro n
  induction n with
  | zero => intro a g h _; have hp:=Term.sizePos a; omega
  | succ n ih =>
    intro a g ha h
    cases a with
    | omega s i => simp
    | psi s t xs =>
      rw [psiLegalEquation] at h
      rw [mapPsi,psiLegalEquation,List.length_map,strictIncMap aSpec bSpec f hc]
      simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h ⊢
      refine ⟨⟨hl g s t xs.length h.1.1,?_⟩,h.2⟩
      intro b hb
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hb
      have hsmall:=Term.supportSmaller (.psi s t xs) x hx
      exact ⟨(mapStage f x).symm ▸ (h.1.2 x hx).1,ih x g (by omega) (h.1.2 x hx).2⟩

#print axioms compareMap
#print axioms legalMap
end StagedBH
