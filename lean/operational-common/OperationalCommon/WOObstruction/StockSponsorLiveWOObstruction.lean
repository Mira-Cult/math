import OperationalCommon.WOFlat.StockSponsorLiveWOFlat


/-!
**Search terms** · restricted cut soundness under a collapsed interpretation.
Adapts the proof induction and side permutations of Aperture.Model.sound.
Quantifiers collapse to their body. Comprehension and successor
nonzero are blocked by the analytic restriction on both sides.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

namespace Pivot

open StockTheoryLeafEnvelope (Root seek move)
open StockIndexedSourceScopedRoute (child scopedChild lookupScope)
open Aperture.Model (side add)


theorem sound {p : Pf} {C : Ctx} {q : Z3Source.Seq}
    (h : infer C p = some q) (b : locate small p = none) : Valid q := by
  induction p generalizing C q with
  | unfocusL _ _ ih | unfocusR _ _ ih =>
    simp only [locate,Option.map_eq_none_iff] at b
    rw [infer] at h
    repeat' first | contradiction | split at h
    obtain ⟨l,e,rfl⟩ := Option.map_eq_some_iff.mp h
    intro a d
    first
    | have z := (Model.insert e).mp a
      grind only [Valid]
    | have z := (Model.insert e).mp d
      grind only [Valid]
  | comp e x =>
    rw [infer] at h
    split at h <;> try contradiction
    cases h
    intro _ d
    have z := (Model.add.mp d).1
    simp only [fits,small,compFormula,reduceCtorEq,decide_false,Bool.false_and,
      Bool.false_eq_true,false_and] at z
  | ext e | pa e | ind e =>
    rw [infer] at h
    split at h <;> try contradiction
    cases h
    intro _ d
    first
    | exact pa e (Model.add.mp d).1
    | exact ext e (Model.add.mp d).1
    | exact ind e (Model.add.mp d).1
  | eqSubst s x y a =>
    rw [infer] at h
    split at h <;> try contradiction
    cases h
    intro u v
    have l := inst.mp (Model.add.mp (Model.add.mp u).2).1
    have r := inst.mp (Model.add.mp v).1
    exact Bool.false_ne_true (r.2.symm.trans l.2)
  | allL s a w p ih | exR s a w p ih =>
    simp only [locate,Option.map_eq_none_iff] at b
    rw [infer] at h
    repeat' first | contradiction | split at h
    cases h
    have u (v : Bool) := @inst a s 0 w v
    intro l r
    grind only [Valid, = Model.add, fits, = one, = small]
  | allR s a side p ih | exL s a side p ih =>
    simp only [locate,Option.map_eq_none_iff] at b
    rw [infer] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    rename_i prev heq hq
    subst prev
    cases h
    have f := ih heq b
    simp only [Valid,Seq.lift,Model.add,raised,fits,one,small,Bool.and_eq_true] at f ⊢
    grind
  | cut a l r i j =>
    obtain ⟨d,b₁,b₂⟩ := cut.mp b
    have z := lowCut d
    rw [infer] at h
    repeat' first | contradiction | split at h
    cases h
    intro x y
    grind only [Valid, = Model.add]
  | _ =>
    simp only [locate,clear,Option.map_eq_none_iff] at b
    rw [infer] at h
    repeat' first | contradiction | split at h
    all_goals cases h; intro u v; grind only [Valid, = Model.add, fits, = one, = small]

end Pivot

end StockSponsor.Live.WOEditor
