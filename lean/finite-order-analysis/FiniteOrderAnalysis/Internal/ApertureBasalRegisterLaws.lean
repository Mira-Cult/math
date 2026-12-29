import FiniteOrderAnalysis.Internal.ApertureBasalSignals

/-! Algebraic facts about arbitrary codes. Retagging refers to the exact source cache, preserving its payload through the portal check. -/
namespace Aperture.Names.Mixed.Numerics.BasalColours.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical
open Aperture.Names.Mixed.Numerics.Machine

variable {M : Henkin (vmax+2)} {U : NumTm → NumTm → Prop}
  {d : Nat} {i j u v f l y x : NumTm} {c b : Basal.Hue vmax}

@[simp] theorem make_tag (a : Nat) (x y : Q B) : tag (make a x y)=numeral B a := by
  rw [tag,make,first_pair,first_pair]

@[simp] theorem make_args (a : Nat) (x y : Q B) : args (make a x y)=x := by
  rw [args,make,first_pair,second_pair]

theorem retag {m : Graded.Link} {h : Nat} {r : Bool}
    (t : (ops M U).atom c ((data M d).guard h m r f) j u) :
    ∃ i, (ops M U).atom c f i u ∧ Basal.Move M r c m i j ∧
      (∀ n : Fin (vmax), c=n.succ → Basal.Move M r n.castSucc m .zero .zero) := by
  change read c (val M (raw (guarded h m r (val M f)))) (val M j) (val M u) at t
  rw [val_raw,read,guarded,makeGuard,make,second_pair] at t
  obtain ⟨w,q,k⟩ := recover t
  let a := first (tail (second (val M f)))
  refine ⟨raw a,?_,lookup _ _ _ ?_,fun n e => lookup _ _ _ (k n e)⟩
  · change atCache c _ (val M (raw a)) _
    rw [val_raw]; exact w
  · rw [val_raw]; exact q

theorem marked_read (z : Nat)
    (h : (ops M U).atom c ((data M d).tag b z v) i u) :
    c=b ∧ Equal M i (Basal.skip z .zero) ∧ Equal M u v := by
  change read c (val M (raw (marked b z (val M v)))) (val M i) (val M u) at h
  simp only [val_raw,read,marked,make,second_pair] at h
  obtain ⟨e,a,q⟩ := from_stamp h
  exact ⟨e,val_eq.mp (a.trans (val_skip_zero _ _).symm),val_eq.mp q⟩

theorem dot_read (h : (ops M U).atom c (data M d).dot i u) :
    c=0 ∧ Equal M i .zero ∧ (ops M U).endM u := by
  change read c (val M (raw (dot (model M)))) (val M i) (val M u) at h
  rw [val_raw,read,dot,make,second_pair] at h
  obtain ⟨e,a,q⟩ := from_raw h
  refine ⟨Fin.ext (zero_eq_num.mp e).symm,val_eq.mp a,?_⟩
  change tag (val M u) = _
  rw [q,make_tag]

theorem gate_arg : (ops M U).gate ((data M d).gate f) f := by
  simp only [ops,data,val_raw,gate,make_tag,make_args,and_self]

theorem no_read (M : Henkin (vmax+2)) (U : NumTm → NumTm → Prop) (t : Nat) (v : Q (model M)) :
    Basal.Closed (ops M U) (raw (make t v)) := by
  intro c i u e
  change read c (val M (raw (make t v))) (val M i) (val M u) at e
  rw [val_raw,read,make,second_pair] at e
  exact e.1 rfl

end
end Aperture.Names.Mixed.Numerics.BasalColours.Machine
