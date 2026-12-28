import ProofPlans.Core

/-! Share only exact proof obligations, never occurrences of proof execution.
The plan tree is unchanged. The user supplies one dependent proof for each
first-occurrence goal; evidence is expanded back into every original hole. -/
namespace ProofPlans
universe u v
variable {G : Type u} (P : G → Type v)

def uniqueFrom [DecidableEq G] (seen : List G) : List G → List G
  | [] => []
  | a :: xs =>
      if a ∈ seen then uniqueFrom seen xs
      else a :: uniqueFrom (a :: seen) xs

def unique [DecidableEq G] (xs : List G) : List G := uniqueFrom [] xs

theorem mem_uniqueFrom [DecidableEq G] (g : G) (seen xs : List G) :
    g ∈ uniqueFrom seen xs ↔ g ∈ xs ∧ g ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [uniqueFrom]
  | cons a xs ih =>
    by_cases ha : a ∈ seen
    · by_cases e : g = a
      · subst g; simp [uniqueFrom,ha,ih]
      · simp [uniqueFrom,ha,ih,e]
    · by_cases e : g = a
      · subst g; simp [uniqueFrom,ha,ih]
      · simp [uniqueFrom,ha,ih,e]

theorem mem_unique [DecidableEq G] (g : G) (xs : List G) :
    g ∈ unique xs ↔ g ∈ xs := by simp [unique,mem_uniqueFrom]

theorem nodup_uniqueFrom [DecidableEq G] (seen xs : List G) :
    (uniqueFrom seen xs).Nodup := by
  induction xs generalizing seen with
  | nil => simp [uniqueFrom]
  | cons a xs ih =>
    by_cases h : a ∈ seen
    · simpa [uniqueFrom,h] using ih seen
    · simp only [uniqueFrom,h,ite_false,List.nodup_cons]
      exact ⟨fun m => (mem_uniqueFrom a (a::seen) xs).1 m |>.2 (by simp),
        ih (a::seen)⟩

theorem nodup_unique [DecidableEq G] (xs : List G) : (unique xs).Nodup :=
  nodup_uniqueFrom [] xs

theorem sublist_uniqueFrom [DecidableEq G] (seen xs : List G) :
    (uniqueFrom seen xs).Sublist xs := by
  induction xs generalizing seen with
  | nil => exact .slnil
  | cons a xs ih =>
    by_cases h : a ∈ seen
    · simpa [uniqueFrom,h] using (ih seen).cons a
    · simpa [uniqueFrom,h] using (ih (a::seen)).cons_cons a

theorem sublist_unique [DecidableEq G] (xs : List G) : (unique xs).Sublist xs :=
  sublist_uniqueFrom [] xs

/-- Stable display indices are assigned in first-occurrence order. -/
def names (n : Nat) : List G → List (Nat × G)
  | [] => []
  | g :: gs => (n,g) :: names (n+1) gs

/-- Retrieve a proof of the full exact goal. This uses DecidableEq, not a
possibly unsound string hash or merely printed formula comparison. -/
def Evidence.lookup [DecidableEq G] (g : G) :
    (gs : List G) → g ∈ gs → Evidence P gs → P g
  | [], h, _ => False.elim (by simp at h)
  | a::gs, h, e =>
      if eq : g = a then eq.symm ▸ e.1
      else Evidence.lookup g gs (by
        rcases List.mem_cons.mp h with he | ht
        · exact False.elim (eq he)
        · exact ht) e.2

/-- Recreate a dependent tuple for every requested occurrence from any
    proof bank containing the full exact goals. -/
def Evidence.expand [DecidableEq G] (bank : List G) :
    (gs : List G) → (∀ g ∈ gs, g ∈ bank) → Evidence P bank → Evidence P gs
  | [], _, _ => PUnit.unit
  | g::gs, h, e =>
      (Evidence.lookup P g bank (h g (by simp)) e,
       Evidence.expand bank gs (fun a ha => h a (.tail g ha)) e)

def Plan.uniqueObligations [DecidableEq G] {g : G} (p : Plan P g) : List G :=
  unique p.obligations

def Plan.namedObligations [DecidableEq G] {g : G} (p : Plan P g) : List (Nat × G) :=
  names 0 p.uniqueObligations

def Plan.expandShared [DecidableEq G] {g : G} (p : Plan P g)
    (e : Evidence P p.uniqueObligations) : Evidence P p.obligations :=
  Evidence.expand P p.uniqueObligations p.obligations
    (fun a h => (mem_unique a p.obligations).2 h) e

/-- Generic sound assembly from unique goals, expanding the same checked
proof separately to every original occurrence. The original tree remains. -/
def Plan.assembleShared [DecidableEq G] {g : G} (p : Plan P g)
    (e : Evidence P p.uniqueObligations) : P g :=
  Plan.assemble P p (Plan.expandShared P p e)

#print axioms nodup_unique
#print axioms sublist_unique
#print axioms Plan.assembleShared
end ProofPlans
