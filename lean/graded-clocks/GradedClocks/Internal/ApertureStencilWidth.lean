import GradedClocks.Internal.ApertureStencil

namespace Aperture.Factor
open Width Aperture.Pure

variable {rs : List Row} {r : Row} {s : Specialization} {d : Maps} {u : Ty}

theorem transportGood (h : ∀ b, Good rs (d b)) (a : Ty) (b : Bool) :
    Good rs (transport d a b) := by
  induction a generalizing b with
  | var m => cases m <;> first | exact h b | trivial
  | arr _ _ i j => exact ⟨j b,trivial,i (!b),trivial⟩
  | all _ _ i => exact ⟨i b,trivial⟩
  | app _ _ i => exact ⟨⟨trivial,trivial,i b,trivial⟩,i (!b),trivial,trivial⟩

theorem activeBound (hr : r ∈ rs) (hs : r.spec = some s) (op : s.operator = true)
    (hu : Part u s.body) :
    ∃ y, Annotation rs y ∧ weight (activeBody s.arg u) ≤ weight y := by
  have hd := Endpoint.input hr hs hu
  rw [op] at hd
  have ha := Endpoint.argument hr hs (.here _)
  refine ⟨_,.localType (.body (.neutral hd (.fresh false true) ha)),?_⟩
  simp [activeBody,weight,clearWeight]

theorem inside {x y z} (h : Part x y) (g : Part y z) : Part x z := by
  induction g with
  | here => exact h
  | app _ ih => exact .app ih
  | all _ ih => exact .all ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem adapterGood (hr : r ∈ rs) (hs : r.spec = some s) (op : s.operator = true)
    (hu : Part u s.body) (b : Bool) : Good rs (adapter s.arg u b) := by
  induction u generalizing b with
  | var => trivial
  | arr _ _ i j => exact ⟨j (inside (.right (.here _)) hu) b,trivial,i (inside (.left (.here _)) hu) (!b),trivial⟩
  | all _ _ i => exact ⟨i (inside (.all (.here _)) hu) b,trivial⟩
  | app m u i =>
    have h := i (inside (.app (.here _)) hu)
    cases m with
    | false => exact ⟨⟨trivial,trivial,h b,trivial⟩,h (!b),trivial,trivial⟩
    | true =>
      cases b with
      | false => exact ⟨⟨⟨trivial,activeBound hr hs op (inside (.app (.here _)) hu)⟩,h false⟩,h true⟩
      | true =>
        have g : ∀ j, Good rs (changeMaps (adapter s.arg u) j) := by
          intro j
          cases j
          · exact ⟨trivial,h true,trivial⟩
          · exact ⟨h false,trivial,trivial⟩
        exact ⟨transportGood g _ _,trivial⟩

theorem specializeGood (hr : r ∈ rs) (hs : r.spec = some s) {p} (h : Good rs p) :
    Good rs (specialize s p) := by
  have g : Good rs (.inst p (star s.body)) :=
    ⟨h,_,.localType (.plain (.declaration hr hs (.here _))),Nat.le_refl _⟩
  unfold specialize
  split
  · rename_i op
    exact ⟨adapterGood hr hs op (.here _) _,g⟩
  · exact g

def rows {Γ m a} (d : Deriv Γ m a) := d.rows.map Syntax.Judgment.row

theorem factorGood {Γ m a} (t : Deriv Γ m a) (sub : ∀ r ∈ rows t, r ∈ rs) :
    Good rs (factor t) := by
  induction t with
  | var | z => trivial
  | lam _ ih | gen _ ih | q _ ih =>
    apply ih
    intro r hr
    apply sub
    simp only [rows,Deriv.rows,List.map_cons,List.mem_cons] at *
    exact Or.inr hr
  | app _ _ ih jh =>
    constructor
    · apply ih
      intro r hr
      apply sub
      simp only [rows,Deriv.rows,List.map_cons,List.map_append,List.mem_cons,List.mem_append] at *
      exact Or.inr (Or.inl hr)
    · apply jh
      intro r hr
      apply sub
      simp only [rows,Deriv.rows,List.map_cons,List.map_append,List.mem_cons,List.mem_append] at *
      exact Or.inr (Or.inr hr)
  | @spec Γ _ u x _ ih =>
    apply specializeGood (sub (Syntax.specialized Γ u x).row (by simp [rows,Deriv.rows])) rfl
    apply ih
    intro r hr
    apply sub
    simp only [rows,Deriv.rows,List.map_cons,List.mem_cons] at *
    exact Or.inr hr

def program {Γ m a} (d : Deriv Γ m a) := erase id Γ.length (factor d)

theorem allSeals {Γ m a} (t : Deriv Γ m a) : Covered (rows t) (program t) :=
  covered (factorGood t (fun _ h => h)) _ _

theorem scan {Γ m a} (t : Deriv Γ m a) :
    (program t).width ≤ 32 * (Syntax.H t.rows + 1) := by
  rw [← Syntax.exactScan]
  exact fits (allSeals t)

end Aperture.Factor
