import AperturePortBounds
import ApertureOpenWf

/-! A proof-sensitive bridge for other representations.
The extra derivation is **one uniform implication** in the actual
failure context, not a family of theorems on standard numeral pairs. -/
namespace Aperture.PositivePort.Encoding
open Z3Source Z3Source.Diagram Bridge Formula Names
variable {k : Nat}

def Proved (k : Nat) (a : Fm) :=
  ∃ d, infer (Ctx.empty k) d = some ⟨[],[a]⟩

theorem legal {a : Fm} (h : Proved k a) : a.wf (Ctx.empty k) = true := by
  obtain ⟨_,e⟩ := h
  exact (Bool.and_eq_true_iff.mp ((Bool.and_eq_true _ _).mp (OpenWf.checked e)).2).1

def link (a b : Fm) : Fm :=
  .all .real (.all .nat (.all .nat (.all .nat (.imp a b))))

def displayed (r : Fm) (G : Nat) (i x y : NumTm) :=
  fill 0 y (fill 1 (x.lift 0) (fill 2 ((i.lift 0).lift 0) (assign 0 G r)))

def StopsAt (M : Henkin k) (r : Fm) :=
  ∀ G, Single M G → ∃ i x y, M.truth (record G i x) ∧
    M.truth (record G (.succ i) y) ∧ ¬M.truth (displayed r G i x y)

theorem semantic (M : Henkin k) (r : Fm) : Says M (WO r) (StopsAt M r) := by
  unfold WO StopsAt
  apply Says.everySet
  intro G
  apply Says.arr
  · unfold Single
    apply Says.conj
    · apply Says.everyN
      intro i
      apply Says.someN
      intro x
      change Says M (record G (slot 0 x (i.lift 0)) x) (M.truth (record G i x))
      rw [strip]
      exact .same _
    · apply Says.everyN
      intro i
      apply Says.everyN
      intro x
      apply Says.everyN
      intro y
      apply Says.arr
      · apply Says.conj
        · change Says M (record G (slot 0 y (slot 1 (x.lift 0) ((i.lift 0).lift 0)))
            (slot 0 y (x.lift 0))) (M.truth (record G i x))
          rw [strip2,strip,strip]
          exact .same _
        · change Says M (record G (slot 0 y (slot 1 (x.lift 0) ((i.lift 0).lift 0))) y)
            (M.truth (record G i y))
          rw [strip2,strip]
          exact .same _
      · change Says M (.eqN (slot 0 y (x.lift 0)) y) (M.truth (.eqN x y))
        rw [strip]
        exact .same _
  · apply Says.someN
    intro i
    apply Says.someN
    intro x
    apply Says.someN
    intro y
    apply Says.conj
    · change Says M (record G (slot 0 y (slot 1 (x.lift 0) ((i.lift 0).lift 0)))
        (slot 0 y (x.lift 0))) (M.truth (record G i x))
      rw [strip2,strip,strip]
      exact .same _
    · apply Says.conj
      · change Says M (record G (.succ (slot 0 y (slot 1 (x.lift 0) ((i.lift 0).lift 0)))) y)
          (M.truth (record G (.succ i) y))
        rw [strip2,strip]
        exact .same _
      · apply Says.neg
        exact .same _

theorem linked (M : Henkin k) (a b : Fm) :
    Says M (link a b) (∀ G i x y, M.truth (displayed a G i x y) →
      M.truth (displayed b G i x y)) := by
  unfold link
  apply Says.everySet
  intro G
  apply Says.everyN
  intro i
  apply Says.everyN
  intro x
  apply Says.everyN
  intro y
  apply Says.arr <;> exact .same _

theorem pull {a b : Fm} (h : Proved k (WO b)) (w : Proved k (link a b))
    (r : (WO a).wf (Ctx.empty k) = true) : Proved k (WO a) := by
  apply (iffHenkin r).mpr
  intro M
  have u := legal h
  have q := legal w
  have e := (semantic M b ⟨Ctx.empty k,by simp [Ctx.empty],u⟩).mp ((iffHenkin u).mp h M)
  have v := (linked M a b ⟨Ctx.empty k,by simp [Ctx.empty],q⟩).mp ((iffHenkin q).mp w M)
  apply (semantic M a ⟨Ctx.empty k,by simp [Ctx.empty],r⟩).mpr
  intro G seq
  obtain ⟨i,x,y,m,n,t⟩ := e G seq
  exact ⟨i,x,y,m,n,fun c => t (v G i x y c)⟩

theorem certified (g : 2 ≤ k) {p : PR 3} {r : Fm} (h : Proved k (WO r))
    (w : Proved k (link (positive p) r)) : Checked k p :=
  pull h w (fits g p)

end Aperture.PositivePort.Encoding
