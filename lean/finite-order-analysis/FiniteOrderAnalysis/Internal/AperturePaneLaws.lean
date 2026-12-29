import FiniteOrderAnalysis.Internal.AperturePaneSignals

/-! The interface constrains only observable fields of arbitrary
representatives. Stale slots resume their own payload; the extra pin is
required even at an otherwise successful positive lookup. -/
namespace Aperture.Names.Mixed.Numerics.Pane.Machine
open Z3Source Z3Source.Diagram Bridge Formula
open Aperture.Names.Mixed.Numerics.Machine
  (ifZero ifEq ifLt sum diff ap_zero ap_eq ap_lt ap_pair ap_add ap_sub ap_inc ap_const
   ap_one ap_two ap_hd ap_tl ap_left ap_right ap_cons ap_entry)
open Aperture.Names.Mixed.Numerics.BasalColours.Machine
noncomputable section
variable {vmax : Nat} {B : Base}
open scoped Classical
open Aperture.Names.Mixed.Numerics.BasalColours (val model val_eq val_raw val_zero val_s colour)
open Aperture.Names.Mixed.Glazed

variable {M : Henkin (vmax+3)} {U : NumTm → NumTm → Prop}
  {d i j u v f l y x : NumTm} {c b : Basal.Hue vmax}

theorem retag {m h : NumTm} {r : Bool}
    (t : (ops M U).atom c ((data M d).guard h m r f) j u) :
    ∃ i, (ops M U).atom c f i u ∧ Move M r c m i j ∧
      (∀ n : Fin (vmax), c=n.succ → Move M r n.castSucc m .zero .zero) := by
  change BasalColours.Machine.read c (BasalColours.val M (raw (guarded (BasalColours.val M h) (BasalColours.val M m) r (BasalColours.val M f)))) (BasalColours.val M j) (BasalColours.val M u) at t
  rw [BasalColours.val_raw,BasalColours.Machine.read,guarded,makeGuard,make,second_pair] at t
  obtain ⟨w,q,k⟩ := recover t
  let a := first (tail (second (BasalColours.val M f)))
  refine ⟨raw a,?_,?_,fun n e => k n e⟩
  · change atCache c _ (BasalColours.val M (raw a)) _
    rw [BasalColours.val_raw]; exact w
  · rw [Move,BasalColours.val_raw]; exact q

theorem marked_read (z : NumTm)
    (h : (ops M U).atom c ((data M d).tag b z v) i u) :
    c=b ∧ Equal M i z ∧ Equal M u v := by
  change BasalColours.Machine.read c (BasalColours.val M (raw (marked b (BasalColours.val M z) (BasalColours.val M v)))) (BasalColours.val M i) (BasalColours.val M u) at h
  simp only [BasalColours.val_raw,BasalColours.Machine.read,marked,make,second_pair] at h
  obtain ⟨e,a,q⟩ := from_stamp h
  exact ⟨e,BasalColours.val_eq.mp a,BasalColours.val_eq.mp q⟩

theorem dot_read (h : (ops M U).atom c (data M d).dot i u) :
    c=0 ∧ Equal M i .zero ∧ (ops M U).endM u := by
  change BasalColours.Machine.read c (BasalColours.val M (raw (dot (BasalColours.model M)))) (BasalColours.val M i) (BasalColours.val M u) at h
  rw [BasalColours.val_raw,BasalColours.Machine.read,dot,make,second_pair] at h
  obtain ⟨e,a,q⟩ := from_raw h
  refine ⟨Fin.ext (zero_eq_num.mp e).symm,BasalColours.val_eq.mp a,?_⟩
  change BasalColours.Machine.tag (BasalColours.val M u) = _
  rw [q,make_tag]

theorem gate_arg : (ops M U).gate ((data M d).gate f) f := by
  simp only [ops,data,BasalColours.val_raw,gate,make_tag,make_args,and_self]

theorem no_read (M : Henkin (vmax+3)) (U : NumTm → NumTm → Prop) (t : Nat) (v : Q (BasalColours.model M)) :
    Glazed.Closed (ops M U) (raw (make t v)) := by
  intro c i u e
  change BasalColours.Machine.read c (BasalColours.val M (raw (make t v))) (BasalColours.val M i) (BasalColours.val M u) at e
  rw [BasalColours.val_raw,BasalColours.Machine.read,make,second_pair] at e
  exact e.1 rfl

theorem nil_pool : ¬ (ops M U).inPool (data M d).nil y := by
  rintro ⟨i,h,_⟩
  change i<first (BasalColours.val M (raw (nil _))) at h
  rw [BasalColours.val_raw,nil,first_pair] at h
  exact no_lt_zero _ h

theorem cons_pool (h : (ops M U).inPool ((data M d).cons x l) y) :
    Equal M x y ∨ (ops M U).inPool l y := by
  change pool (BasalColours.val M (raw (prepend (BasalColours.val M x) (BasalColours.val M l)))) (BasalColours.val M y) at h
  rw [BasalColours.val_raw,pool,prepend,first_pair,second_pair] at h
  obtain ⟨i,r,e⟩ := h
  rcases split i with rfl|⟨a,rfl⟩
  · rw [item_zero,head_push] at e
    exact Or.inl (BasalColours.val_eq.mp e)
  · rw [item_push] at e
    exact Or.inr ⟨a,s_lt_s.mp r,e⟩

theorem moved_pool (h : (ops M U).inPool ((data M d).moved l) y) :
    ∃ x, (ops M U).inPool l x ∧ Equal M ((data M d).guard d (Glazed.shiftNum M (.succ .zero)) false x) y := by
  change pool (BasalColours.val M (raw (movePool (BasalColours.val M d) (BasalColours.val M l)))) (BasalColours.val M y) at h
  rw [BasalColours.val_raw,pool] at h
  obtain ⟨i,r,e⟩ := h
  rw [movePool,first_pair] at r
  rw [moved_item _ _ r] at e
  let x := item (second (BasalColours.val M l)) i
  refine ⟨raw x,⟨i,r,(BasalColours.val_raw _).symm⟩,BasalColours.val_eq.mp ?_⟩
  change BasalColours.val M (raw (guarded _ _ _ (BasalColours.val M (raw x)))) = _
  rw [BasalColours.val_raw,BasalColours.val_raw]
  have eq : BasalColours.val M (Glazed.shiftNum M (.succ .zero)) = key (BasalColours.model M) (.shift 1) := by
    rw [Glazed.shiftNum,BasalColours.val_raw,BasalColours.val_s,BasalColours.val_zero,BasalColours.Machine.shift,num_s,num_zero]
  rw [eq]; exact e

end
end Aperture.Names.Mixed.Numerics.Pane.Machine
