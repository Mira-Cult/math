import ParameterFreeReaders.BuchholzFiniteUnion
import OrdinalAnalysisAdaptersPAMathlib436.Notation

/-! The first fresh-index Buchholz cut is exactly the ordinary
Cantor-normal-form notation below epsilon zero. -/
namespace ParameterFreeReaders.Buchholz
open BeeperPA.Ordinal

def liftZero : RawE0 → Term
  | .zero => .zero
  | .cons a t => .cons 0 (liftZero a) (liftZero t)

def eraseZero : Term → RawE0
  | .zero => .zero
  | .cons _ a t => .cons (eraseZero a) (eraseZero t)

theorem erase_lift (a : RawE0) : eraseZero (liftZero a)=a := by
  induction a with
  | zero => rfl
  | cons a t ia it => simp [liftZero,eraseZero,ia,it]

theorem lift_inj {a b : RawE0} (h : liftZero a=liftZero b) : a=b := by
  have := congrArg eraseZero h
  simpa [erase_lift] using this

theorem lift_erase (t : Term) (h : Bounded 0 t) : liftZero (eraseZero t)=t := by
  induction t with
  | zero => rfl
  | cons i a t ia it =>
    have hi : i=0 := by have := h.1; omega
    simp [liftZero,eraseZero,hi,ia h.2.1,it h.2.2]

theorem lift_bounded (a : RawE0) : Bounded 0 (liftZero a) := by
  induction a with
  | zero => trivial
  | cons a t ia it => exact ⟨Nat.le_refl _,ia,it⟩

theorem lift_compare (a b : RawE0) :
    LT (liftZero a) (liftZero b) ↔ a.ltb b=true := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp [liftZero,RawE0.ltb]; exact irrefl _
    | cons => simp [liftZero,RawE0.ltb]; exact .zero
  | cons a t ia it =>
    cases b with
    | zero => simp [liftZero,RawE0.ltb]; intro h; cases h
    | cons b u =>
      simp only [liftZero,RawE0.ltb]
      by_cases he : a=b
      · subst b
        simp only [beq_self_eq_true,ite_true]
        constructor
        · intro h
          cases h with
          | index h => omega
          | arg h => exact False.elim (irrefl _ h)
          | tail h => exact (it _).1 h
        · exact fun h => .tail ((it _).2 h)
      · rw [beq_false_of_ne he]
        simp only [Bool.false_eq_true,ite_false]
        constructor
        · intro h
          rcases trichotomy (liftZero a) (liftZero b) with ha|ha|ha
          · exact (ia b).1 ha
          · exact False.elim (he (lift_inj ha))
          · exact False.elim (irrefl _ (trans h (.arg ha)))
        · exact fun h => .arg ((ia _).2 h)

theorem G_lift (a : RawE0) {u : Term} (hu : u∈G 0 (liftZero a)) :
    ∃ b : RawE0, u=liftZero b ∧ (∀ (_ha : a.isCNF=true), b.isCNF=true ∧ b.ltb a=true) := by
  induction a with
  | zero => simp [liftZero,G] at hu
  | cons e r ie ir =>
    simp only [liftZero,G,Nat.not_lt_zero,ite_false,List.cons_append,List.mem_cons,List.mem_append] at hu
    have hmain (ha : (RawE0.cons e r).isCNF=true) :
        e.ltb (.cons e r)=true := by
      have hp := E0.isCNF_tail ha
      apply (RawE0.compare_cnf _ _ hp.1 ha).2
      have he := RawE0.value_lt_epsilon e
      have hpow : e.value < _root_.Ordinal.omega0 ^ e.value := by
        apply lt_of_not_ge
        intro h
        exact (not_le_of_gt he) (_root_.Ordinal.epsilon_zero_le_of_omega0_opow_le h)
      exact hpow.trans_le (RawE0.head_lower e r)
    rcases hu with he|hu|hu
    · exact ⟨e,he,fun ha => ⟨(E0.isCNF_tail ha).1,hmain ha⟩⟩
    · obtain ⟨b,hb,hprop⟩ := ie hu
      exact ⟨b,hb,fun ha => ⟨(hprop (E0.isCNF_tail ha).1).1,
        RawE0.ltb_trans _ _ _ (hprop (E0.isCNF_tail ha).1).2 (hmain ha)⟩⟩
    · obtain ⟨b,hb,hprop⟩ := ir hu
      refine ⟨b,hb,fun ha => ?_⟩
      have hp := hprop (E0.isCNF_tail ha).2
      refine ⟨hp.1,(RawE0.compare_cnf _ _ hp.1 ha).2 ?_⟩
      exact ((RawE0.compare_cnf _ _ hp.1 (E0.isCNF_tail ha).2).1 hp.2).trans_le
        le_add_self

theorem lift_legal (a : RawE0) (ha : a.isCNF=true) : Legal (liftZero a) := by
  induction a with
  | zero => trivial
  | cons e r ie ir =>
    have hp := E0.isCNF_tail ha
    refine ⟨ie hp.1,ir hp.2,?_,?_⟩
    · intro u hu
      obtain ⟨b,rfl,h⟩ := G_lift e hu
      exact (lift_compare _ _).2 (h hp.1).2
    · cases r with
      | zero => trivial
      | cons f r =>
        have hlf : ¬ RawE0.ltb e f=true := by
          simp only [RawE0.isCNF,Bool.and_eq_true,Bool.not_eq_true'] at ha
          simp [ha.1.1]
        rcases trichotomy (liftZero f) (liftZero e) with h|h|h
        · exact Or.inr ⟨rfl,Or.inl h⟩
        · exact Or.inr ⟨rfl,Or.inr h⟩
        · exact False.elim (hlf ((lift_compare _ _).1 h))

theorem lift_cnf (a : RawE0) (ha : Legal (liftZero a)) : a.isCNF=true := by
  induction a with
  | zero => rfl
  | cons e r ie ir =>
    have he := ie ha.1
    have hr := ir ha.2.1
    cases r with
    | zero => exact he
    | cons f r =>
      have hh := ha.2.2.2
      change 0<0 ∨ (0=0 ∧ (LT (liftZero f) (liftZero e) ∨ liftZero f=liftZero e)) at hh
      have hh := hh.resolve_left (Nat.lt_irrefl _)
      have hh := hh.2
      simp only [RawE0.isCNF,Bool.and_eq_true,Bool.not_eq_true']
      refine ⟨⟨?_,he⟩,hr⟩
      rcases hh with h|h
      · cases hl : RawE0.ltb e f
        · rfl
        · exact False.elim (irrefl _ (trans ((lift_compare _ _).2 hl) h))
      · have := lift_inj h
        subst f
        exact RawE0.ltb_irrefl _

theorem lift_fresh (a : RawE0) (ha : a.isCNF=true) : Legal (liftZero a) ∧ LT (liftZero a) (freshMarker 0) := by
  refine ⟨lift_legal a ha,?_⟩
  cases a with
  | zero => exact .zero
  | cons e r =>
    apply LT.arg
    cases e with
    | zero => exact .zero
    | cons f s => exact .index (by decide)

theorem firstFresh_bounded (t : Term) (ht : Legal t) (hlt : LT t (freshMarker 0)) :
    Bounded 0 t := by
  induction t with
  | zero => trivial
  | cons i a t ia it =>
    have hh := letter_below_single ht hlt (p := (i,a)) (by simp [letters])
    rcases hh with h|⟨he,ha⟩
    · change i<0 at h
      omega
    · change i=0 at he
      subst i
      refine ⟨Nat.le_refl _,boundedBelowHigher 0 a ht.1 ha (fun u hu => trans (ht.2.2.1 u hu) ha),?_⟩
      apply it ht.2.1
      cases t with
      | zero => exact .zero
      | cons j b t =>
        have hb := letter_below_single ht hlt (p := (j,b)) (by simp [letters])
        rcases hb with h|⟨he,h⟩
        · exact .index h
        · change j=0 at he
          subst j
          exact .arg h

end ParameterFreeReaders.Buchholz

namespace OrdinalAnalysisAdaptersBuchholzMathlib436
open OrdinalAnalysis OrdinalAnalysisAdaptersPA436 OrdinalAnalysisAdaptersPAMathlib436
open ParameterFreeReaders.Buchholz BeeperPA.Ordinal
open scoped _root_.Ordinal

def firstFreshOrder : Order Term :=
  ⟨fun t => Legal t ∧ LT t (freshMarker 0),LT⟩

def firstFreshNotation : OrdinalNotation := OrdinalNotation.ofOrder firstFreshOrder

def firstFreshCNFIso : Capability.Notation.OrderIsomorphism e0Notation.order firstFreshOrder where
  forward := {
    embed a := ⟨liftZero a.val,lift_fresh a.val a.property⟩
    injective := fun a b he => Subtype.ext (lift_inj (congrArg Subtype.val he))
    exact := fun a b => lift_compare a.val b.val
  }
  inverse a := ⟨eraseZero a.val,lift_cnf _ (by
    rw [lift_erase a.val (firstFresh_bounded a.val a.property.1 a.property.2)]
    exact a.property.1)⟩
  leftInverse a := Subtype.ext (erase_lift a.val)
  rightInverse a := Subtype.ext (lift_erase _ (firstFresh_bounded _ a.property.1 a.property.2))

/-- Interpretation onto every ordinal below epsilon zero. -/
noncomputable def firstFreshOrdinalIso :
    Capability.Notation.OrderIsomorphism firstFreshOrder (interval ε₀) where
  forward := {
    embed a := e0Iso.forward.embed (firstFreshCNFIso.inverse a)
    injective := by
      intro a b he
      have h := e0Iso.forward.injective _ _ he
      exact (firstFreshCNFIso.rightInverse a).symm.trans
        ((congrArg firstFreshCNFIso.forward.embed h).trans (firstFreshCNFIso.rightInverse b))
    exact := by
      intro a b
      exact (e0Iso.forward.exact _ _).trans (firstFreshCNFIso.inverseExact a b)
  }
  inverse a := firstFreshCNFIso.forward.embed (e0Iso.inverse a)
  leftInverse a := by
    change firstFreshCNFIso.forward.embed (e0Iso.inverse (e0Iso.forward.embed (firstFreshCNFIso.inverse a)))=a
    rw [e0Iso.leftInverse,firstFreshCNFIso.rightInverse]
  rightInverse a := by
    change e0Iso.forward.embed (firstFreshCNFIso.inverse (firstFreshCNFIso.forward.embed (e0Iso.inverse a)))=a
    rw [firstFreshCNFIso.leftInverse,e0Iso.rightInverse]

instance firstFreshWO : WellOrderedNotation firstFreshNotation where
  irrefl a _ := irrefl a
  trans a b c _ _ _ := fun h h' => ParameterFreeReaders.Buchholz.trans h h'
  total a b _ _ := by
    rcases trichotomy a b with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  wf := ⟨Subrelation.wf (fun {a b} h => (firstFreshCNFIso.inverseExact a b).2 h)
    (InvImage.wf firstFreshCNFIso.inverse E0.wf_lt)⟩

#print axioms firstFreshCNFIso
#print axioms firstFreshOrdinalIso
end OrdinalAnalysisAdaptersBuchholzMathlib436
