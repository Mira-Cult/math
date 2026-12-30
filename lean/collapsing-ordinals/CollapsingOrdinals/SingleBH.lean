import CollapsingOrdinals.StagedBH
/-! The intrinsic finite-weight single BH construction. No arithmetic
calculus, typed source language or theory checker is imported. -/
namespace SingleBH
open StagedBH

structure Config (Label : Type) where
  weight : Label → Nat
  legal : Nat → Label → Nat → Bool
  cmp : Label → Label → (Nat → Nat → Ordering) → Ordering
  atCut : ∀ {g h a n}, weight a ≤ h → legal g a n = true → legal h a n = true

namespace Config
variable {Label : Type} (K : Config Label)
local notation "Term" => StagedBH.Term Label

def traceCmp (a b : Label) (cross : Nat → Nat → Ordering) : Ordering :=
  match natCmp (K.weight a) (K.weight b) with
  | .lt => .lt
  | .gt => .gt
  | .eq => K.cmp a b cross

def spec : TraceSpec Label := ⟨fun g _ a n => K.legal g a n, traceCmp K⟩

def valid (g : Nat) (t : Term) : Bool := (t.stage == 0) && StagedBH.legal (spec K) g t

def compare := StagedBH.compare (spec K)

def bounded (n : Nat) : Term → Prop
  | .omega _ _ => True
  | .psi _ a xs => K.weight a ≤ n ∧ boundedList n xs
where
  boundedList (n : Nat) : List Term → Prop
    | [] => True
    | a::as => bounded n a ∧ boundedList n as

private theorem boundedList_iff (n : Nat) (xs : List Term) :
    bounded.boundedList K n xs ↔ ∀ x ∈ xs, bounded K n x := by
  induction xs with
  | nil => simp [bounded.boundedList]
  | cons a as ih => simp [bounded.boundedList,ih]

theorem boundedPsi (n s : Nat) (a : Label) (xs : List Term) :
    bounded K n (.psi s a xs) ↔ K.weight a ≤ n ∧ ∀ x ∈ xs, bounded K n x := by
  simp [bounded,boundedList_iff]

theorem validStage {g : Nat} {a : Term} (h : valid K g a = true) : a.stage = 0 := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem validSupport {g : Nat} {a b : Term} (h : valid K g a = true) (hb : b ∈ a.supports) : valid K g b = true := by
  have hstage' := validStage K h
  simp only [valid, Bool.and_eq_true] at h
  obtain ⟨hstage,hlegal⟩ := h
  have hblegal := StagedBH.supportLegal (spec K) hlegal hb
  cases a with
  | omega s i => simp [StagedBH.Term.supports] at hb
  | psi s t xs =>
    simp only [StagedBH.Term.stage] at hstage'
    subst s
    rw [StagedBH.psiLegalEquation] at hlegal
    have hbs : b.stage ≤ 0 := by
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hlegal
      exact (hlegal.1.2 b hb).1
    have hb0 : b.stage = 0 := Nat.eq_zero_of_le_zero hbs
    simp [valid,hb0,hblegal]

/-- Key cutoff K lemma: a newly admitted operator can never introduce an
ordinal below an old term. No well-foundedness assumption is used. -/
theorem cutoff : ∀ n a b g h, valid K g a = true → valid K h b = true →
    bounded K n a → ¬ bounded K n b → compare K a b = .lt ∧ compare K b a = .gt := by
  intro n
  have aux : ∀ k a b g h, a.size+b.size ≤ k → valid K g a = true → valid K h b = true →
      bounded K n a → ¬ bounded K n b → compare K a b = .lt ∧ compare K b a = .gt := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro a b g h hk ha hb ha' hb'
      have sa := validStage K ha
      have sb := validStage K hb
      cases b with
      | omega s j => exact False.elim (hb' (by trivial))
      | psi s t ys =>
        simp only [StagedBH.Term.stage] at sb; subst s
        cases a with
        | omega s i =>
          simp only [StagedBH.Term.stage] at sa; subst s
          exact ⟨StagedBH.omegaBelowPsi' (spec K) 0 i t ys, StagedBH.psiAboveOmega (spec K) 0 i t ys⟩
        | psi s u xs =>
          simp only [StagedBH.Term.stage] at sa; subst s
          rw [boundedPsi] at ha' hb'
          have smallerX : ∀ x ∈ xs, compare K x (.psi 0 t ys) = .lt ∧ compare K (.psi 0 t ys) x = .gt := by
            intro x hx
            have sm := StagedBH.Term.supportSmaller (.psi 0 u xs) x hx
            exact ih _ (by omega) x _ g h (Nat.le_refl _) (validSupport K ha hx) hb (ha'.2 x hx) (by rwa [boundedPsi])
          have noX : xs.any (fun x => compare K (.psi 0 t ys) x != .gt) = false := by
            simp only [List.any_eq_false]
            intro x hx; simp [(smallerX x hx).2]
          by_cases someY : ∃ y ∈ ys, ¬ bounded K n y
          · obtain ⟨y,hy,hy'⟩ := someY
            have sm := StagedBH.Term.supportSmaller (.psi 0 t ys) y hy
            have small := ih _ (by omega) (.psi 0 u xs) y g h (Nat.le_refl _) ha (validSupport K hb hy) (by rwa [boundedPsi]) hy'
            have yesY : ys.any (fun y => compare K (.psi 0 u xs) y != .gt) = true := by
              rw [List.any_eq_true]; exact ⟨y,hy,by simp [small.1]⟩
            unfold compare at *
            rw [StagedBH.psiEquation,StagedBH.psiEquation]
            simp [yesY,noX]
          · have wt : n < K.weight t := by
              apply Nat.lt_of_not_ge
              intro hn
              apply hb'
              refine ⟨hn,?_⟩
              intro y hy
              exact Classical.byContradiction (fun hh => someY ⟨y,hy,hh⟩)
            have wu : K.weight u < K.weight t := Nat.lt_of_le_of_lt ha'.1 wt
            cases e : ys.any (fun y => compare K (.psi 0 u xs) y != .gt) <;>
              unfold compare at * <;> rw [StagedBH.psiEquation,StagedBH.psiEquation] <;>
              rw [e,noX] <;> simp [spec,traceCmp,natCmp_lt wu,natCmp_gt wu]
  intro a b g h
  exact aux _ a b g h (Nat.le_refl _)

/-- The cutoff K is not supplied by the user: it is a computed property of the term. -/
def level : Term → Nat
  | .omega _ _ => 0
  | .psi _ a xs => max (K.weight a) (levelList xs)
where
  levelList : List Term → Nat
    | [] => 0
    | x::xs => max (level x) (levelList xs)

private theorem levelList_iff (n : Nat) (xs : List Term)
    (H : ∀ x ∈ xs, bounded K n x ↔ level K x ≤ n) :
    (∀ x ∈ xs, bounded K n x) ↔ level.levelList K xs ≤ n := by
  induction xs with
  | nil => simp [level.levelList]
  | cons x xs ih =>
    simp only [List.mem_cons,forall_eq_or_imp,level.levelList,Nat.max_le]
    exact and_congr (H x (by simp)) (ih (fun y hy => H y (by simp [hy])))

theorem levelBound : ∀ a n, bounded K n a ↔ level K a ≤ n := by
  have aux : ∀ k a n, a.size ≤ k → (bounded K n a ↔ level K a ≤ n) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro a n hk
      cases a with
      | omega s j => simp [bounded,level]
      | psi s t xs =>
        rw [boundedPsi]
        simp only [level,Nat.max_le]
        apply and_congr Iff.rfl
        apply levelList_iff K
        intro x hx
        have sm := StagedBH.Term.supportSmaller (.psi s t xs) x hx
        exact ih _ (by omega) x n (Nat.le_refl _)
  intro a n
  exact aux _ a n (Nat.le_refl _)

/-- The global order is well-founded if each finite-operator BH order is.
This uses literal initial segments rather than arbitrary directed embeddings. -/
theorem unionWF (g : Nat)
    (localWF : ∀ n, WellFounded (fun a b : {t : Term // valid K g t = true ∧ bounded K n t} => compare K a.val b.val = .lt)) :
    WellFounded (fun a b : {t : Term // valid K g t = true} => compare K a.val b.val = .lt) := by
  apply WellFounded.intro
  intro a
  let n := level K a.val
  have aa : bounded K n a.val := (levelBound K a.val n).mpr (Nat.le_refl _)
  have lift : ∀ x : {t : Term // valid K g t = true ∧ bounded K n t},
      Acc (fun a b : {t : Term // valid K g t = true ∧ bounded K n t} => compare K a.val b.val = .lt) x →
      Acc (fun a b : {t : Term // valid K g t = true} => compare K a.val b.val = .lt) ⟨x.val,x.property.1⟩ := by
    intro x h
    induction h with
    | intro x hx ih =>
      constructor
      intro y hy
      have byn : bounded K n y.val := by
        apply Classical.byContradiction
        intro no
        have hh := (cutoff K n x.val y.val g g x.property.1 y.property x.property.2 no).2
        change compare K y.val x.val = .lt at hy
        rw [hh] at hy; contradiction
      exact ih ⟨y.val, y.property,byn⟩ hy
  exact lift ⟨a.val,a.property,aa⟩ ((localWF n).apply _)

/-- All the finite grades admitted by a bounded K term fit in the same cut. -/
theorem gradeAtCut : ∀ a g n, bounded K n a → valid K g a = true → valid K n a = true := by
  have aux : ∀ k a g n, a.size ≤ k → bounded K n a → valid K g a = true → valid K n a = true := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro a g n hk hbound hv
      have st := validStage K hv
      cases a with
      | omega s j => simp only [StagedBH.Term.stage] at st; subst s; rfl
      | psi s t xs =>
        simp only [StagedBH.Term.stage] at st; subst s
        rw [boundedPsi] at hbound
        simp only [valid, StagedBH.Term.stage, beq_self_eq_true, Bool.true_and] at hv ⊢
        rw [StagedBH.psiLegalEquation] at hv ⊢
        simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hv ⊢
        refine ⟨⟨K.atCut hbound.1 hv.1.1,?_⟩,hv.2⟩
        intro x hx
        have sm := StagedBH.Term.supportSmaller (.psi 0 t xs) x hx
        have old := hv.1.2 x hx
        have stx : x.stage = 0 := Nat.eq_zero_of_le_zero old.1
        have vx : valid K g x = true := by simp [valid,stx,old.2]
        have new := ih _ (by omega) x g n (Nat.le_refl _) (hbound.2 x hx) vx
        exact ⟨old.1,by simpa [valid,stx] using new⟩
  intro a g n
  exact aux _ a g n (Nat.le_refl _)

def validMaster (a : Term) : Bool := valid K (level K a) a

theorem masterIff (a : Term) : validMaster K a = true ↔ ∃ g, valid K g a = true := by
  constructor
  · intro h; exact ⟨level K a,h⟩
  · rintro ⟨g,h⟩
    exact gradeAtCut K a g _ ((levelBound K a _).mpr (Nat.le_refl _)) h

theorem masterCutIff (a : Term) (n : Nat) (h : bounded K n a) :
    validMaster K a = true ↔ valid K n a = true := by
  constructor
  · intro hm; exact gradeAtCut K a _ n h hm
  · intro hn; exact (masterIff K a).mpr ⟨n,hn⟩

/-- The master order is a single syntax calibrated at the finite cuts of grade n. -/
theorem masterWF
    (localWF : ∀ n, WellFounded (fun a b : {t : Term // valid K n t = true ∧ bounded K n t} => compare K a.val b.val = .lt)) :
    WellFounded (fun a b : {t : Term // validMaster K t = true} => compare K a.val b.val = .lt) := by
  constructor
  intro a
  let n := level K a.val
  have abound : bounded K n a.val := (levelBound K a.val n).mpr (Nat.le_refl _)
  have av : valid K n a.val = true := (masterCutIff K a.val n abound).mp a.property
  have lift : ∀ x : {t : Term // valid K n t = true ∧ bounded K n t},
      Acc (fun a b : {t : Term // valid K n t = true ∧ bounded K n t} => compare K a.val b.val = .lt) x →
      Acc (fun a b : {t : Term // validMaster K t = true} => compare K a.val b.val = .lt) ⟨x.val,(masterIff K x.val).mpr ⟨n,x.property.1⟩⟩ := by
    intro x h
    induction h with
    | intro x hx ih =>
      constructor
      intro y hy
      have ycut : bounded K n y.val := by
        apply Classical.byContradiction
        intro no
        have hc := (cutoff K n x.val y.val n (level K y.val) x.property.1 y.property x.property.2 no).2
        change compare K y.val x.val = .lt at hy
        rw [hc] at hy; contradiction
      have yv := (masterCutIff K y.val n ycut).mp y.property
      exact ih ⟨y.val,yv,ycut⟩ hy
  exact lift ⟨a.val,av,abound⟩ ((localWF n).apply _)

#print axioms cutoff
#print axioms unionWF
#print axioms masterCutIff
#print axioms masterWF
end Config
end SingleBH
