import GradedClocks.Internal.ApertureTierCBV

/-! Direct totality of the original left-to-right machine for all
finite-grade typed sources, and exact agreement of the actual emitted
program on the visible tree. -/
namespace Aperture.Tier.Native
open Aperture.Pure (S ValueForm Value Locals Stack Config Runs extend unpulsed)
abbrev Rel := Value → Prop

def Ends (c : Config) := ∃ t, Runs c t
def Receives (k : Stack) (P : Rel) := ∀ v, P v → Ends (.ret v k)
def Produces (m : S) (ρ : Locals) (P : Rel) := ∀ k, Receives k P → Ends (.eval m ρ k)
def Arrow (P Q : Rel) : Rel :=
  fun f => ∀ x, P x → ∀ k, Receives k Q → Ends (.call f x k)

def semantics : Alg Rel where
  base := fun _ => True
  arrow := Arrow
  forallR _ A := fun v => ∀ i, A i v
  ap _ F x := F x

theorem exactAlg : Strict semantics := by intro _ _ _; rfl

abbrev Types := Dict Rel
def defaultTypes : Types
  | 0 => fun _ _ => True
  | _+1 => fun _ _ _ => True

def Fits (α : Types) (Γ : List Ty) (ρ : Locals) :=
  ∀ {i : Nat} {a}, Γ[i]? = some a → sem semantics a α (ρ i)

variable {Γ : List Ty} {m : S} {a : Ty} {α : Types} {ρ : Locals} {g : Nat}

theorem Fits.add {x} (h : Fits α Γ ρ) (e : sem semantics a α x) :
    Fits α (a::Γ) (extend x ρ) := by
  intro i b g
  cases i with
  | zero =>
    have eq : a = b := Option.some.inj g
    subst b; exact e
  | succ i => exact h (i := i) g

theorem Fits.weak (h : Fits α Γ ρ) (j : Nat) (Y : Obj Rel j) :
    Fits (push α j Y) (Γ.map (rename (bump j))) ρ := by
  intro i b h'
  rw [List.getElem?_map] at h'
  cases e : Γ[i]? with
  | none => simp [e] at h'
  | some u =>
    rw [e] at h'
    have eq : rename (bump j) u = b := Option.some.inj h'
    rw [←eq,viaSem semantics (Via.bumped α j Y)]
    exact h e

theorem iterate {P : Rel} {f : Value} {k : Stack}
    (h : Arrow P P f) (r : Receives k P) (n : Nat) : Receives (.more n f k) P := by
  induction n with
  | zero =>
    intro x v
    obtain ⟨t,g⟩ := r x v
    exact ⟨t,.endIter g⟩
  | succ n ih =>
    intro x v
    obtain ⟨t,g⟩ := h x v _ ih
    exact ⟨t,.stepIter g⟩

theorem churchValue (α : Types) (n : Nat) : sem semantics N α (.num n) := by
  intro P f hf k r
  change Rel at P
  have it : Arrow P P (.iter n f) := by
    intro x hx k' r'
    obtain ⟨t,h⟩ := iterate hf r' n x hx
    exact ⟨t,.iter h⟩
  obtain ⟨t,h⟩ := r _ it
  exact ⟨t,.num h⟩

def val (ρ : Locals) : S → Value
  | .var i => ρ i
  | .lam m => .clos m ρ
  | _ => .free 0

structure Gives (m : S) (ρ : Locals) (P : Rel) : Prop where
  run : Produces m ρ P
  value : ValueForm m → P (val ρ m)

theorem point {P : Rel} (v : ValueForm m) (e : P (val ρ m)) : Gives m ρ P := by
  refine ⟨?_,fun _ => e⟩
  intro k r
  obtain ⟨t,h⟩ := r _ e
  cases m with
  | var i => exact ⟨t,.var h⟩
  | lam m => exact ⟨t,.lam h⟩
  | _ => contradiction

theorem fundamental (d : CBV g Γ m a) (h : Fits α Γ ρ) :
    Gives m ρ (sem semantics a α) := by
  induction d generalizing α ρ with
  | var e => exact point (by trivial) (h e)
  | lam b ih =>
    apply point (by trivial)
    intro x hx k r
    obtain ⟨t,run⟩ := (ih (h.add hx)).run k r
    exact ⟨t,.beta run⟩
  | @app Γ m u a b f x l r =>
    refine ⟨?_,fun v => False.elim v⟩
    intro k ok
    have arg : Receives (.arg u ρ k) (sem semantics (.arr a b) α) := by
      intro y hy
      have fn : Receives (.fn y k) (sem semantics a α) := by
        intro z hz
        obtain ⟨t,run⟩ := hy z hz k ok
        exact ⟨t,.fn run⟩
      obtain ⟨t,run⟩ := (r h).run _ fn
      exact ⟨t,.arg run⟩
    obtain ⟨t,run⟩ := (l h).run _ arg
    exact ⟨t,.app run⟩
  | draw =>
    refine ⟨?_,fun v => False.elim v⟩
    intro k ok
    have e (n : Nat) := ok _ (churchValue α n)
    exact ⟨_,.draw (fun n => Classical.choose_spec (e n))⟩
  | gen v d ih =>
    apply point v
    intro Y
    exact (ih (h.weak _ Y)).value v
  | spec x jg d ih =>
    rw [semInst exactAlg]
    exact ⟨fun k ok => (ih h).run k (fun v hv => ok v (hv _)),
      fun e => (ih h).value e _⟩

theorem total (d : CBV g [] m a) : ∃ t, Runs (Pure.start m) t :=
  (fundamental (α := defaultTypes) (ρ := Value.free) d (by intro i b e; simp at e)).run
    .done (fun _ _ => ⟨_,.done⟩)

theorem exactRuns (d : CBV g [] m a) (t : Tree Nat) :
    Runs (Pure.start m) t ↔ Pure.Sees (Pure.seed m) t := by
  refine ⟨unpulsed,fun obs => ?_⟩
  obtain ⟨u,h⟩ := total d
  exact ((unpulsed h).unique obs) ▸ h

open Factor (program)
open Aperture.Descent (Stream reads)

theorem budget (d : CBV g [] m a) {w : Nat} (le : guardFor (typedSeed d).proof ≤ w) :
    let e := typedSeed d
    let ok := admits e.proof le
    let t := Graded.Raw.runTree (program e.proof) ok false
    Graded.Clean (Graded.Raw.rules (Graded.Raw.annotate (program e.proof) ok)) Graded.start ∧
      Runs (Pure.start m) t ∧ (∀ u, Runs (Pure.start m) u ↔ u = t) ∧
      Tree.Below t (Graded.cap g w false) ∧
      Tree.Below (Graded.Raw.runTree (program e.proof) ok true) (Graded.cap g w true) := by
  obtain ⟨clean,pur,uniq,c,f⟩ := bounded _ (typedSeed d).grade le
  exact ⟨clean,(exactRuns d _).mpr pur,fun u => (exactRuns d u).trans (uniq _),c,f⟩

theorem family (g H : Nat) (d : CBV g [] m a)
    (types : Scan.Tower.authored (typedSeed d).proof ≤ H) :
    let e := typedSeed d
    let w := preGuard g H
    let ok := admits e.proof (guardPre _ e.grade types)
    let t := Graded.Raw.runTree (program e.proof) ok false
    Graded.Clean (Graded.Raw.rules (Graded.Raw.annotate (program e.proof) ok)) Graded.start ∧
      Runs (Pure.start m) t ∧ (∀ u, Runs (Pure.start m) u ↔ u = t) ∧
      Tree.Below t (Graded.cap g w false) ∧
      Tree.Below (Graded.Raw.runTree (program e.proof) ok true) (Graded.cap g w true) :=
  budget d (guardPre _ (typedSeed d).grade types)

theorem delivery (d : CBV g [] m a) {w : Nat} (le : guardFor (typedSeed d).proof ≤ w)
    (r : Stream) :
    let e := typedSeed d
    let ok := admits e.proof le
    let t := Graded.Raw.runTree (program e.proof) ok false
    let body := Graded.Raw.annotate (program e.proof) ok
    Runs (Pure.start m) t ∧
    ∃ (x : Graded.Raw.Value (Factor.used e.proof) w) (es xs : List Event),
      Graded.Trace (Graded.Raw.rules body) Graded.Raw.sourceLabel Graded.start es (.run x []) ∧
      Graded.Delivered w x ∧
      Graded.Trace (Graded.clock g w) Graded.clockLabel Graded.start xs
        (.run (Graded.Raw.erase x) []) ∧
      Graded.Delivered w (Graded.Raw.erase x) ∧
      xs.map Event.external = es ∧ xs.length = es.length ∧
      es.flatMap Event.answers = Graded.prefixOf (reads t r) r ∧
      xs.flatMap Event.answers = Graded.prefixOf (reads t r) r := by
  obtain ⟨seen,rest⟩ := everyDelivery _ (typedSeed d).grade le r
  exact ⟨(exactRuns d _).mpr seen,rest⟩

end Aperture.Tier.Native
