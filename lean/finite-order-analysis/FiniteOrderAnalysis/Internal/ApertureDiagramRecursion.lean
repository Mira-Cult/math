import FiniteOrderAnalysis.Internal.ApertureDiagramArithmetic

/-! The actual representation of primitive recursion quantifies over the
diagram's real names. Prove both the closure rule and its inversion,
including at nonstandard arguments. -/
namespace Aperture.Names
open Bridge Formula Z3Source Z3Source.Diagram
variable {k n : Nat} {M : Henkin k}

def ClosedUnder (M : Henkin k) (b : PR n) (f : PR (n+2)) (xs : Terms n) (G : Nat) :=
  (∀ y, Graph M b xs y → M.truth (record G .zero y)) ∧
  ∀ i r z, M.truth (record G i r) ∧ Graph M f (terms r (terms i xs)) z →
    M.truth (record G i.succ z)

abbrev Rec (M : Henkin k) (b : PR n) (f : PR (n+2)) (xs : Terms n) (i y : NumTm) :=
  Graph M (.recN b f) (terms i xs) y

theorem recGraph (g : 2 ≤ k) (b : PR n) (f : PR (n+2)) (xs : Terms n) (i y : NumTm) :
    Rec M b f xs i y ↔ ∀ G, ClosedUnder M b f xs G → M.truth (record G i y) := by
  have v : Says M (represent (.recN b f) (terms i xs) y)
      (∀ G, ClosedUnder M b f xs G → M.truth (record G i y)) := by
    rw [represent]
    apply Says.everySet
    intro G
    apply Says.arr
    · unfold ClosedUnder
      apply Says.conj
      · apply Says.everyN
        intro z
        apply Says.arr
        · change Says M (fill 0 z (assign 0 G
            (represent b (fun j => (xs j).lift 0) (.var 0)))) _
          simp only [assignRep,fillRep,strip]
          exact .same _
        · exact .same _
      · apply Says.everyN
        intro j
        apply Says.everyN
        intro r
        apply Says.everyN
        intro z
        apply Says.arr
        · apply Says.conj
          · change Says M (record G (slot 0 z (slot 1 (r.lift 0) ((j.lift 0).lift 0)))
              (slot 0 z (r.lift 0))) _
            rw [strip2,strip,strip]
            exact .same _
          · change Says M (fill 0 z (fill 1 (r.lift 0) (fill 2 ((j.lift 0).lift 0)
              (assign 0 G (represent f (terms (.var 1) (terms (.var 2)
                (fun l => (((xs l).lift 0).lift 0).lift 0))) (.var 0)))))) _
            simp only [assignRep,fillRep,termsMap,strip3,strip2,strip]
            change Says M (represent f
              (terms (slot 0 z (r.lift 0))
                (terms (slot 0 z (slot 1 (r.lift 0) ((j.lift 0).lift 0))) xs)) z) _
            rw [strip2,strip,strip]
            exact .same _
        · change Says M (record G (slot 0 z (slot 1 (r.lift 0) ((j.lift 0).lift 0))).succ z) _
          rw [strip2,strip]
          exact .same _
    · exact .same _
  exact v (graphShape g _ _ _).ready

variable {b : PR n} {f : PR (n+2)} {xs : Terms n} {i y j r z : NumTm}

theorem Rec.start (g : 2 ≤ k) (h : Graph M b xs y) : Rec M b f xs .zero y :=
  (recGraph g _ _ _ _ _).mpr fun _ c => c.1 _ h

theorem Rec.advance (g : 2 ≤ k) (h : Rec M b f xs j r)
    (w : Graph M f (terms r (terms j xs)) z) : Rec M b f xs j.succ z :=
  (recGraph g _ _ _ _ _).mpr fun G c =>
    c.2 j r z ⟨(recGraph g _ _ _ _ _).mp h G c,w⟩

theorem Rec.transport (g : 2 ≤ k) (h : Rec M b f xs j r)
    (a : Equal M j i) (d : Equal M r y) : Rec M b f xs i y := by
  apply Graph.output _ g d
  apply Graph.input h g
  intro l
  cases l using Fin.cases with
  | zero => exact a
  | succ => exact Equal.refl g _

theorem Computed.paired {m} {p q : Terms m → NumTm} (a : Computed m p) (d : Computed m q) :
    Computed m (fun t => tag (p t) (q t)) :=
  .add (.mul (.add a d) (.add a d)) a

theorem Defined.recGraphAt (M : Henkin k) (g : 2 ≤ k) (b : PR n) (f : PR (n+2))
    (xs : Terms n) {m} {p q : Terms m → NumTm} (a : Computed m p) (d : Computed m q) :
    Defined M m (fun t => Rec M b f xs (p t) (q t)) := by
  apply Defined.graph M g (.recN b f) (f := fun t => terms (p t) xs) _ d
  intro l
  cases l using Fin.cases with
  | zero => exact a
  | succ => exact .param _

-- Omit just the prescribed pair from an otherwise closed candidate.
-- Both comprehension and the recursion's own ∀X use the *same* sort.
theorem punctured (M : Henkin k) (g : 2 ≤ k) (b : PR n) (f : PR (n+2))
    (xs : Terms n) (i y : NumTm) :
    ∃ G, ∀ j r, M.truth (record G j r) ↔
      ¬Equal M (tag j r) (tag i y) ∧ Rec M b f xs j r := by
  let P (t : NumTm) := ¬Equal M t (tag i y) ∧
    ∀ a z, Equal M t (tag a z) → Rec M b f xs a z
  have s : Unary M P := by
    refine Defined.both (.neg (Defined.eq M g (.var 0) (.param _))) ?_
    refine Defined.every g (F := fun a t => ∀ z, Equal M (t 0) (tag a z) →
      Rec M b f xs a z) ?_
    refine Defined.every g (F := fun z t => Equal M (t 1) (tag (t 0) z) →
      Rec M b f xs (t 0) z) ?_
    exact Defined.arrow (Defined.eq M g (.var 2) (.paired (.var 1) (.var 0)))
      (Defined.recGraphAt M g b f xs (.var 1) (.var 0))
  obtain ⟨G,h⟩ := named g s
  refine ⟨G,fun j r => ?_⟩
  change M.truth (.memN (tag j r) G) ↔ _
  rw [h]
  constructor
  · exact fun t => ⟨t.1,t.2 j r (Equal.refl g _)⟩
  · refine fun t => ⟨t.1,fun a z w => ?_⟩
    obtain ⟨l,u⟩ := tagInjective M g j r a z w
    exact Rec.transport g t.2 l u

theorem Rec.cases (g : 2 ≤ k) (h : Rec M b f xs i y) :
    (Equal M i .zero ∧ Graph M b xs y) ∨
    ∃ j r, Equal M i j.succ ∧ Rec M b f xs j r ∧ Graph M f (terms r (terms j xs)) y := by
  apply Classical.byContradiction
  intro nope
  obtain ⟨G,s⟩ := punctured M g b f xs i y
  have c : ClosedUnder M b f xs G := by
    constructor
    · intro z hz
      apply (s _ _).mpr
      refine ⟨fun w => ?_,Rec.start g hz⟩
      obtain ⟨l,u⟩ := tagInjective M g _ _ _ _ w
      exact nope (.inl ⟨Equal.symm g l,Graph.output hz g u⟩)
    · rintro j r z ⟨hr,hz⟩
      have a := ((s _ _).mp hr).2
      apply (s _ _).mpr
      refine ⟨fun w => ?_,Rec.advance g a hz⟩
      obtain ⟨l,u⟩ := tagInjective M g _ _ _ _ w
      exact nope (.inr ⟨j,r,Equal.symm g l,a,Graph.output hz g u⟩)
  exact ((s i y).mp ((recGraph g _ _ _ _ _).mp h G c)).1 (Equal.refl g _)

end Aperture.Names

