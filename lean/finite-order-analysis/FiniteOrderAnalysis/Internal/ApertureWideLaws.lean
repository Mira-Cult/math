import FiniteOrderAnalysis.Internal.ApertureWideSignals

/-! The interface constrains only observable fields of arbitrary
representatives. Stale slots resume their own payload; the extra pin is
required even at an otherwise successful positive lookup. -/
namespace Aperture.Names.Mixed.Numerics.Width.Machine
open Z3Source Z3Source.Diagram Bridge Formula
open Aperture.Names.Mixed.Numerics.Machine
  (ifZero ifEq ifLt sum diff ap_zero ap_eq ap_lt ap_pair ap_add ap_sub ap_inc ap_const
   ap_one ap_two ap_hd ap_tl ap_left ap_right ap_cons ap_entry)
open Aperture.Names.Mixed.Numerics.Colours.Machine
noncomputable section
variable {vmax : Nat} {B : Base}
open scoped Classical
open Aperture.Names.Mixed.Numerics.Colours (val model val_eq val_raw val_zero val_s colour)
open Aperture.Names.Mixed.Telescopic

variable {M : Henkin (vmax+4)} {U : NumTm → NumTm → Prop}
  {d i j u v f l y x : NumTm} {c b : Height.Hue vmax}

theorem retag {m h : NumTm} {r : Bool}
    (t : (ops M U).atom c ((data M d).guard h m r f) j u) :
    ∃ i, (ops M U).atom c f i u ∧ Move M r c m i j ∧
      (∀ n : Fin (vmax+1), c=n.succ → Move M r n.castSucc m .zero .zero) := by
  change Colours.Machine.read c (Colours.val M (raw (guarded (Colours.val M h) (Colours.val M m) r (Colours.val M f)))) (Colours.val M j) (Colours.val M u) at t
  rw [Colours.val_raw,Colours.Machine.read,guarded,makeGuard,make,second_pair] at t
  obtain ⟨w,q,k⟩ := recover t
  let a := first (tail (second (Colours.val M f)))
  refine ⟨raw a,?_,?_,fun n e => k n e⟩
  · change atCache c _ (Colours.val M (raw a)) _
    rw [Colours.val_raw]; exact w
  · rw [Move,Colours.val_raw]; exact q

theorem marked_read (z : NumTm)
    (h : (ops M U).atom c ((data M d).tag b z v) i u) :
    c=b ∧ Equal M i z ∧ Equal M u v := by
  change Colours.Machine.read c (Colours.val M (raw (marked b (Colours.val M z) (Colours.val M v)))) (Colours.val M i) (Colours.val M u) at h
  simp only [Colours.val_raw,Colours.Machine.read,marked,make,second_pair] at h
  obtain ⟨e,a,q⟩ := from_stamp h
  exact ⟨e,Colours.val_eq.mp a,Colours.val_eq.mp q⟩

theorem dot_read (h : (ops M U).atom c (data M d).dot i u) :
    c=0 ∧ Equal M i .zero ∧ (ops M U).endM u := by
  change Colours.Machine.read c (Colours.val M (raw (dot (Colours.model M)))) (Colours.val M i) (Colours.val M u) at h
  rw [Colours.val_raw,Colours.Machine.read,dot,make,second_pair] at h
  obtain ⟨e,a,q⟩ := from_raw h
  refine ⟨Fin.ext (zero_eq_num.mp e).symm,Colours.val_eq.mp a,?_⟩
  change Colours.Machine.tag (Colours.val M u) = _
  rw [q,make_tag]

theorem gate_arg : (ops M U).gate ((data M d).gate f) f := by
  simp only [ops,data,Colours.val_raw,gate,make_tag,make_args,and_self]

theorem no_read (M : Henkin (vmax+4)) (U : NumTm → NumTm → Prop) (t : Nat) (v : Q (Colours.model M)) :
    Telescopic.Closed (ops M U) (raw (make t v)) := by
  intro c i u e
  change Colours.Machine.read c (Colours.val M (raw (make t v))) (Colours.val M i) (Colours.val M u) at e
  rw [Colours.val_raw,Colours.Machine.read,make,second_pair] at e
  exact e.1 rfl

theorem nil_pool : ¬ (ops M U).inPool (data M d).nil y := by
  rintro ⟨i,h,_⟩
  change i<first (Colours.val M (raw (nil _))) at h
  rw [Colours.val_raw,nil,first_pair] at h
  exact no_lt_zero _ h

theorem cons_pool (h : (ops M U).inPool ((data M d).cons x l) y) :
    Equal M x y ∨ (ops M U).inPool l y := by
  change pool (Colours.val M (raw (prepend (Colours.val M x) (Colours.val M l)))) (Colours.val M y) at h
  rw [Colours.val_raw,pool,prepend,first_pair,second_pair] at h
  obtain ⟨i,r,e⟩ := h
  rcases split i with rfl|⟨a,rfl⟩
  · rw [item_zero,head_push] at e
    exact Or.inl (Colours.val_eq.mp e)
  · rw [item_push] at e
    exact Or.inr ⟨a,s_lt_s.mp r,e⟩

theorem moved_pool (h : (ops M U).inPool ((data M d).moved l) y) :
    ∃ x, (ops M U).inPool l x ∧ Equal M ((data M d).guard d (Telescopic.shiftNum M (.succ .zero)) false x) y := by
  change pool (Colours.val M (raw (movePool (Colours.val M d) (Colours.val M l)))) (Colours.val M y) at h
  rw [Colours.val_raw,pool] at h
  obtain ⟨i,r,e⟩ := h
  rw [movePool,first_pair] at r
  rw [moved_item _ _ r] at e
  let x := item (second (Colours.val M l)) i
  refine ⟨raw x,⟨i,r,(Colours.val_raw _).symm⟩,Colours.val_eq.mp ?_⟩
  change Colours.val M (raw (guarded _ _ _ (Colours.val M (raw x)))) = _
  rw [Colours.val_raw,Colours.val_raw]
  have eq : Colours.val M (Telescopic.shiftNum M (.succ .zero)) = key (Colours.model M) (.shift 1) := by
    rw [Telescopic.shiftNum,Colours.val_raw,Colours.val_s,Colours.val_zero,Colours.Machine.shift,num_s,num_zero]
  rw [eq]; exact e

end
end Aperture.Names.Mixed.Numerics.Width.Machine
