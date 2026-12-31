import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.GeneralIndexPresentation
import NativeExactReaderRank
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open Aperture.Bridge Aperture.Code
open ClassicalBuchholz.GeneralNumeric
open Aperture.Levels NativeLongAsk.HistoricalQuietGraph
open Ordinal
noncomputable section
def RawRel (p : PR 2) (v : PR 1) (a b : Nat) := test (pad p v) a b=1
theorem rawRelExact (p : PR 2) (v : PR 1) (a b : Nat) :
    RawRel p v a b ↔ if unary v a=1 then unary v b=1 ∧ test p a b=1
      else unary v b=1 ∨ a<b := by
  unfold RawRel
  rw [padEval]
  by_cases h : unary v a=1 <;> by_cases g : unary v b=1 <;> simp [h,g]

theorem padBit (p : PR 2) (v : PR 1)
    (hb : ∀ a b,unary v a=1→unary v b=1→test p a b=0 ∨ test p a b=1) :
    ∀ a b,test (pad p v) a b=0 ∨ test (pad p v) a b=1 := by
  intro a b
  rw [padEval]
  by_cases ha : unary v a=1 <;> by_cases hb' : unary v b=1
  · simpa [ha,hb'] using hb a b ha hb'
  · simp [ha,hb']
  · simp [ha,hb']
  · by_cases h:a<b <;> simp [ha,hb',h]

variable {I : Index} (e : Encoding I) (p : PR 2) (v : PR 1)
variable (ve : ∀ n,unary v n=1 ↔ I.valid n=true)
variable (ce : ∀ a b,I.valid a=true→I.valid b=true→(test p a b=1 ↔ I.before a b=true))
include e ve ce in
theorem padTrans a b c (h : RawRel p v a b) (g : RawRel p v b c) : RawRel p v a c := by
  rw [rawRelExact] at h g ⊢
  by_cases ha : unary v a=1 <;> by_cases hb : unary v b=1 <;> by_cases hc : unary v c=1 <;> simp [ha,hb,hc] at h g ⊢
  · have hva: I.valid a=true := (ve a).mp ha
    have hvb: I.valid b=true := (ve b).mp hb
    have hvc: I.valid c=true := (ve c).mp hc
    exact (ce a c hva hvc).mpr ((e.exactOrder a c hva hvc).mp
      (((e.exactOrder a b hva hvb).mpr ((ce a b hva hvb).mp h)).trans
      ((e.exactOrder b c hvb hvc).mpr ((ce b c hvb hvc).mp g))))
  · exact Nat.lt_trans h g

include e ve ce in
theorem padTotal a b : a=b ∨ RawRel p v a b ∨ RawRel p v b a := by
  rw [rawRelExact,rawRelExact]
  by_cases ha : unary v a=1 <;> by_cases hb : unary v b=1 <;> simp [ha,hb]
  · have va: I.valid a=true := (ve a).mp ha
    have vb: I.valid b=true := (ve b).mp hb
    rcases Key.trichotomy (e.encode a) (e.encode b) with l|eq|r
    · exact Or.inr (Or.inl ((ce a b va vb).mpr ((e.exactOrder a b va vb).mp l)))
    · exact Or.inl (e.inj va vb eq)
    · exact Or.inr (Or.inr ((ce b a vb va).mpr ((e.exactOrder b a vb va).mp r)))
  · omega

def paddedPresent (i : Aperture.Tier.Source.Target.Input 2)
    (hi : i.code=pad p v)
    (hb : ∀ a b,unary v a=1→unary v b=1→test p a b=0 ∨ test p a b=1) : Present 2 where
  toInput:=i
  binary a b:=by rw [hi];exact padBit p v hb a b
  irreflexive a h:=by rw [hi] at h;exact (paddedPresentation e p v ve ce).cmpIrrefl a h
  transitive h g:=by rw [hi] at h g ⊢; exact padTrans e p v ve ce _ _ _ h g
  linear a b:=by rw [hi]; exact padTotal e p v ve ce a b

theorem rawCollapseRank_le (i : Present 2)
    (P : PRIndexPresentation I) (hi : i.code=P.cmp)
    (G : GreatestTag I) [IsWellOrder (TagCarrier I) (@tagLT I)] :
    tagHeight G ≤ Ordinal.type (presentRelation i) := by
  let f : (@tagLT I) ↪r presentRelation i := {
    toFun := Subtype.val
    inj' := Subtype.val_injective
    map_rel_iff' := by
      intro a b
      change test i.code a.val b.val=1 ↔ _
      rw [hi]
      exact P.compareExact _ _ a.property b.property
  }
  exact (le_of_lt (Ordinal.typein_lt_type tagLT (⟨I.top,G.valid⟩ : TagCarrier I))).trans f.ordinal_type_le

#print axioms paddedPresent
#print axioms rawCollapseRank_le
end
end NativeLongAsk.OrderSemantic.OrbitPosition
