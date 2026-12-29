import OperationalCommon.WOBand.StockSponsorLiveWOBand


/-!
**Search terms** · lower the six Stock axiom constructors from the inferred
sequent alone. Read substitution's sort on the left and recover the
matrix bound underneath its result instance.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

namespace Pivot

open StockTheoryLeafEnvelope (Root seek move)
open StockIndexedSourceScopedRoute (child scopedChild lookupScope)
open Aperture.Model (side add)

variable {C : Ctx}

theorem backBody {s a} (p : C.allows s) (q : low C.length a)
    (w : a.wf (C.embedNext.push s)) : a.wf (C.push s) = true := by
  rw [← Ctx.embedNext_push p] at w
  exact back (by rw [Ctx.push_length]; exact q) w

theorem backTheory {p : Pf} {q : Z3Source.Seq}
    (n : C.allows .nat = true) (h : infer C.embedNext p = some q) (z : Band C.length q)
    (t : ∃ a, StockTheoryLeafEnvelope.asRule p = some a) : infer C p = some q := by
  obtain ⟨a,v⟩ := t
  cases p <;> try contradiction
  all_goals
    rw [infer] at h ⊢
    split at h <;> try contradiction
    rename_i check
    cases h
    try simp only [Bool.and_eq_true] at check
  case pa => rw [ite_eq_left n]
  case ext s =>
    have a := (Model.add.mp z.2).1
    simp only [extFormula,low,Bool.and_eq_true] at a
    have v : C.allows (.set s) := a.1
    rw [ite_eq_left v]
  case comp s b =>
    have a := (Model.add.mp z.2).1
    simp only [compFormula,specFormula,Fm.iff,low,liftLow,Bool.and_eq_true] at a
    have v : C.allows (.set s) := a.1
    rw [v,backBody (allowElem v) a.2.2.1.2 check.2]
    rfl
  case ind b =>
    have a := (Model.add.mp z.2).1
    simp only [indFormula,low,subLow,Bool.and_eq_true] at a
    rw [n,backBody n a.1 check.2]
    rfl
  case eqRefl s x =>
    have v : C.allows s := (Model.add.mp z.2).1
    rw [v,backTerm v check.2]
    rfl
  case eqSubst s x y b =>
    have v : C.allows s := (Model.add.mp z.1).1
    have a := (Model.add.mp z.2).1
    rw [subLow] at a
    rw [v,backTerm v check.1.1.2, backTerm v check.1.2,backBody v a check.2]
    rfl

end Pivot

end StockSponsor.Live.WOEditor
