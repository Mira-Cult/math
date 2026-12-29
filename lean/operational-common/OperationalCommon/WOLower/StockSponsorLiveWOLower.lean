import OperationalCommon.WOBand.StockSponsorLiveWOBandLeaves


/-!
**Search terms** · subformula property across all 29 rules, reverse
infer_embedNext with strictly smaller cut sorts and conclusion. Derive the
premise bounds by inversion at the actual sequents.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

namespace Pivot

open StockTheoryLeafEnvelope (Root seek move)
open StockIndexedSourceScopedRoute (child scopedChild lookupScope)
open Aperture.Model (side add)

variable {C : Ctx} {p : Pf} {q : Z3Source.Seq}

/-- Any excess sort must occur in the end sequent or at a cut.
For the converse transfer of a proof, even its syntax stays fixed. -/
theorem lower (n : C.allows .nat) (h : infer C.embedNext p = some q)
    (z : Band C.length q) (e : locate (low C.length) p = none) : infer C p = some q := by
  induction p generalizing C q with
  | botL => exact h
  | comp | ext | ind | eqRefl | eqSubst | pa => exact backTheory n h z ⟨_,rfl⟩
  | id a =>
    rw [infer] at h ⊢
    split at h <;> try contradiction
    rename_i w
    cases h
    rw [ite_eq_left (back (Model.add.mp z.1).1 w)]
  | unfocusL _ p ih | unfocusR _ p ih =>
    simp only [locate,Option.map_eq_none_iff] at e
    rw [infer] at h ⊢
    cases hp : infer C.embedNext p with
    | none => simp [hp] at h
    | some s =>
      simp only [hp] at h
      have u : Band C.length s := by
        repeat' first | contradiction | split at h
        obtain ⟨l,i,rfl⟩ := Option.map_eq_some_iff.mp h
        have a := z.1
        have b := z.2
        first
        | have f := (Model.insert i).mp a
          grind only [Band, = Model.add]
        | have f := (Model.insert i).mp b
          grind only [Band, = Model.add]
      rw [ih n hp u e]
      exact h
  | ctrL p ih | ctrR p ih | negL p ih | negR p ih | impR p ih =>
    simp only [locate,Option.map_eq_none_iff] at e
    rw [infer] at h ⊢
    cases hp : infer C.embedNext p with
    | none => simp [hp] at h
    | some s =>
      simp only [hp] at h
      have u : Band C.length s := by
        repeat' first | contradiction | split at h
        cases h
        grind only [Band, = Model.add, = low, = subLow, = liftLow]
      rw [ih n hp u e]
      exact h
  | wkL a p ih | wkR a p ih | andL1 a p ih | andL2 a p ih | orR1 a p ih | orR2 a p ih =>
    simp only [locate,Option.map_eq_none_iff] at e
    rw [infer] at h ⊢
    split at h <;> try contradiction
    rename_i w
    cases hp : infer C.embedNext p with
    | none => simp [hp] at h
    | some s =>
      simp only [hp] at h
      have u : low C.length a = true ∧ Band C.length s := by
        repeat' first | contradiction | split at h
        cases h
        grind only [Band, = Model.add, = low, = subLow, = liftLow]
      rw [ite_eq_left (back u.1 w),ih n hp u.2 e]
      exact h
  | impL l r i j | andR l r i j | orL l r i j | cut _ l r i j =>
    rw [infer] at h ⊢
    first
    | rw [cut] at e
      split at h <;> try contradiction
      rename_i w
      rw [ite_eq_left (back e.1 w)]
    | simp only [locate,clear] at e
    cases u : infer C.embedNext l with
    | none => simp [u] at h
    | some a =>
      cases v : infer C.embedNext r with
      | none => simp [u,v] at h
      | some b =>
        simp only [u,v] at h
        have w : Band C.length a ∧ Band C.length b := by
          repeat' first | contradiction | split at h
          cases h
          grind only [Band, = Model.add, = low, = subLow, = liftLow]
        rw [i n u w.1 (by first | exact e.1 | exact e.2.1), j n v w.2 (by first | exact e.2 | exact e.2.2)]
        exact h
  | allL s a x p ih | exR s a x p ih =>
    simp only [locate,Option.map_eq_none_iff] at e
    rw [infer] at h ⊢
    split at h <;> try contradiction
    rename_i w
    simp only [Bool.and_eq_true] at w
    cases hp : infer C.embedNext p with
    | none => simp [hp] at h
    | some t =>
      simp only [hp] at h
      have u : C.allows s ∧ low C.length a = true ∧ Band C.length t := by
        unfold Ctx.allows
        repeat' first | contradiction | split at h
        cases h
        grind only [Band, = Model.add, = low, = subLow, = liftLow]
      rw [u.1,backBody u.1 u.2.1 w.1.2,backTerm u.1 w.2,ih n hp u.2.2 e]
      exact h
  | allR s a side p ih | exL s a side p ih =>
    simp only [locate,Option.map_eq_none_iff] at e
    rw [infer] at h ⊢
    split at h <;> try contradiction
    rename_i w
    simp only [Bool.and_eq_true] at w
    cases hp : infer (C.embedNext.push s) p with
    | none => simp [hp] at h
    | some t =>
      simp only [hp] at h
      have u : C.allows s ∧ low C.length a = true ∧ Band C.length side := by
        unfold Ctx.allows
        repeat' first | contradiction | split at h
        cases h
        grind only [Band, = Model.add, = low, = subLow, = liftLow]
      have sub : Band C.length t := by
        split at h <;> try contradiction
        rename_i eq
        subst t
        have f := (@liftBand s 0 C.length side).mpr u.2.2
        grind only [Band, = Model.add]
      rw [u.1,backBody u.1 u.2.1 w.1.2,backSide u.2.2 w.2]
      rw [←Ctx.embedNext_push u.1] at hp
      rw [ih (by rw [Ctx.allows_push]; exact n) hp
        (by rw [Ctx.push_length]; exact sub) (by rw [Ctx.push_length]; exact e)]
      exact h

end Pivot

end StockSponsor.Live.WOEditor
