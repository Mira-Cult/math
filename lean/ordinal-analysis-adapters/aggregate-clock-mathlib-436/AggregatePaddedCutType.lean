import AggregateCutoffCertificate
set_option autoImplicit false
set_option maxHeartbeats 250000
namespace NativeLongAsk.OrderSemantic.AggregateCalibration
open Aperture Aperture.Bridge Aperture.Code Aperture.Batch Ordinal
open FiniteOrderAnalysis.HenkinOrderClosure
noncomputable section

def Rejected (g n : Nat) := {r : Nat // unary (prefixGuard g n) r=0}
def RejectLT (g n : Nat) (a b : Rejected g n) := a.val<b.val
instance rejectedWO (g n : Nat) : IsWellOrder (Rejected g n) (RejectLT g n) where
  wf := InvImage.wf Subtype.val Nat.lt_wfRel.wf
  trichotomous a b h k := by
    rcases Nat.lt_trichotomy a.val b.val with lt|eq|gt
    · exact (h lt).elim
    · exact Subtype.ext eq
    · exact (k gt).elim

theorem triMonotone : Monotone tri := by
  intro a b h
  induction h with
  | refl => exact le_rfl
  | step _ ih=>exact le_trans ih (by rw [tri]; omega)

theorem encodeRightStrict (i : Nat) : StrictMono (encode i) := by
  intro a b h
  unfold encode
  have ht : tri (i+a)≤tri (i+b) := triMonotone (by omega)
  omega

theorem rejectedType (g n : Nat) : Ordinal.type (RejectLT g n)=ω := by
  let e : RelEmbedding (fun a b : Nat=>a<b) (RejectLT g n) :=
    ⟨⟨fun r=>⟨encode (2*n+2) r,rejectedRange g n r⟩,fun {a b} h=>(encodeRightStrict (2*n+2)).injective (congrArg Subtype.val h)⟩,
      fun {a b}=> (encodeRightStrict (2*n+2)).lt_iff_lt⟩
  let f : RelEmbedding (RejectLT g n) (fun a b : Nat=>a<b) :=
    ⟨⟨Subtype.val,fun {_ _} h=>Subtype.ext h⟩,fun {_ _}=>Iff.rfl⟩
  have a := e.ordinal_type_le
  have b := f.ordinal_type_le
  rw [Ordinal.type_nat_lt] at a b
  exact le_antisymm b a

def CutLT (g n : Nat) (a b : Nat) := test (prefixCutPR g n) a b=1

def cutSumMap (g n : Nat) : Rejected g n ⊕ PrefixCarrier g n → Nat
  | .inl r => r.val
  | .inr x => fullCode g x.val

theorem cutSumMapBijective (g n : Nat) : Function.Bijective (cutSumMap g n) := by
  constructor
  · intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b=>exact congrArg Sum.inl (Subtype.ext h)
      | inr b=>
        have hb := (prefixGuardRange g n _).mpr ⟨b,rfl⟩
        change a.val=fullCode g b.val at h
        rw [←h,a.property] at hb
        contradiction
    | inr a =>
      cases b with
      | inl b=>
        have ha := (prefixGuardRange g n _).mpr ⟨a,rfl⟩
        change fullCode g a.val=b.val at h
        rw [h,b.property] at ha
        contradiction
      | inr b=>
        exact congrArg Sum.inr ((prefixEmbedding g n).injective h)
  · intro r
    rcases prefixGuardBit g n r with h|h
    · exact ⟨.inl ⟨r,h⟩,rfl⟩
    · obtain ⟨a,ha⟩ := (prefixGuardRange g n r).mp h
      exact ⟨.inr a,ha⟩

theorem cutSumExact (g n : Nat) (a b : Rejected g n ⊕ PrefixCarrier g n) :
    CutLT g n (cutSumMap g n a) (cutSumMap g n b) ↔ Sum.Lex (RejectLT g n) (PrefixLT g n) a b := by
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      unfold CutLT cutSumMap prefixCutPR
      rw [paddedCutExact,a.property,b.property]
      simp only [ite_true]
      change (if a.val<b.val then 1 else 0)=1 ↔ _
      constructor
      · intro h
        apply Sum.Lex.inl
        split at h
        · assumption
        · contradiction
      · intro h
        cases h with
        | inl h=>change a.val<b.val at h; rw [ite_eq_left h]
    | inr b =>
      have hb := (prefixGuardRange g n _).mpr ⟨b,rfl⟩
      unfold CutLT cutSumMap prefixCutPR
      rw [paddedCutExact,a.property,hb]
      simp only [ite_true,Nat.one_ne_zero,ite_false,true_iff]
      exact Sum.Lex.sep _ _
  | inr a =>
    cases b with
    | inl b =>
      have ha := (prefixGuardRange g n _).mpr ⟨a,rfl⟩
      unfold CutLT cutSumMap prefixCutPR
      rw [paddedCutExact,ha,b.property]
      simp only [Nat.one_ne_zero,ite_false,ite_true,Nat.zero_ne_one,false_iff]
      intro h
      cases h
    | inr b =>
      change test (prefixCutPR g n) (fullCode g a.val) (fullCode g b.val)=1 ↔ _
      rw [exactCutCmp]
      exact ⟨Sum.Lex.inr,fun h=>by cases h with | inr h=>exact h⟩

def cutSumIso (g n : Nat) : RelIso (Sum.Lex (RejectLT g n) (PrefixLT g n)) (CutLT g n) :=
  ⟨Equiv.ofBijective (cutSumMap g n) (cutSumMapBijective g n),fun {a b}=>cutSumExact g n a b⟩

instance cutWO (g n : Nat) : IsWellOrder Nat (CutLT g n) where
  wf := by
    have w : WellFounded (Sum.Lex (RejectLT g n) (PrefixLT g n)) := IsWellOrder.wf
    let e := cutSumIso g n
    apply Subrelation.wf (r:=InvImage (Sum.Lex (RejectLT g n) (PrefixLT g n)) e.symm) _ (InvImage.wf e.symm w)
    intro a b h
    exact e.symm.map_rel_iff.mpr h
  trichotomous a b h k := by
    let e := cutSumIso g n
    have eq : e.symm a=e.symm b := Std.Trichotomous.trichotomous (r:=Sum.Lex (RejectLT g n) (PrefixLT g n)) (e.symm a) (e.symm b)
      (fun h' => h (e.symm.map_rel_iff.mp h')) (fun h' => k (e.symm.map_rel_iff.mp h'))
    exact e.symm.injective eq

theorem paddedCutType (g n : Nat) :
    Ordinal.type (CutLT g n)=ω+Ordinal.type (PrefixLT g n) := by
  rw [←Ordinal.type_eq.mpr ⟨cutSumIso g n⟩,Ordinal.type_sum_lex,rejectedType]

theorem cutBit (g n a b : Nat) :
    test (prefixCutPR g n) a b=0 ∨ test (prefixCutPR g n) a b=1 := by
  unfold prefixCutPR
  rw [paddedCutExact]
  rcases prefixGuardBit g n a with ha|ha <;> rcases prefixGuardBit g n b with hb|hb <;>
    simp only [ha,hb,ite_true,Nat.one_ne_zero,ite_false]
  · split <;> simp
  · exact .inr True.intro
  · exact .inl True.intro
  · exact (prefixPresent g n).binary _ _

def cutoffPresent (g n : Nat) : Aperture.Levels.Present (g+2) where
  code := prefixCutPR g n
  proof := Classical.choose (prefixCutStock g n)
  checked := Classical.choose_spec (prefixCutStock g n)
  binary := cutBit g n
  irreflexive a := Std.Irrefl.irrefl (r:=CutLT g n) a
  transitive := fun {a b c}=> IsTrans.trans (r:=CutLT g n) a b c
  linear a b := by
    classical
    by_cases h : CutLT g n a b
    · exact .inr (.inl h)
    · by_cases k : CutLT g n b a
      · exact .inr (.inr k)
      · exact .inl (Std.Trichotomous.trichotomous (r:=CutLT g n) a b h k)

#print axioms cutBit
#print axioms cutoffPresent

#print axioms rejectedType
#print axioms paddedCutType
end
end NativeLongAsk.OrderSemantic.AggregateCalibration
