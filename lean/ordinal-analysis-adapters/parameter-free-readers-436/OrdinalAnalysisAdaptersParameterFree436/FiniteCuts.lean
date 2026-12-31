
import ParameterFreeReadersCoding.BuchholzEnumeration
import OrdinalAnalysis.VerifiedNotation
import OrdinalAnalysis.Adapters
import OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursiveABI

namespace OrdinalAnalysisAdaptersParameterFree436
open OrdinalAnalysis Aperture.Bridge Aperture.Code Aperture.Batch
open Aperture.Graded.PrimitiveDescent.Index
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open ParameterFreeReaders.Buchholz

/-- A raw finite-index conventional Buchholz cut, with the actual
literal legal-code test and comparison. This is a verified notation
presentation, not an asserted whole-theory analysis. -/
def cutNotation (m k : Nat) : OrdinalNotation :=
  OrdinalNotation.ofOrder
    ⟨fun n => unary (cutValidPR m k) n=1,fun a b => test comparePR a b=1⟩

theorem cutBefore (a b : Nat) :
    test comparePR a b=1 ↔ LT (uncode a) (uncode b) := by
  have h := comparePRTerm (uncode a) (uncode b)
  simpa [code_uncode] using h

theorem cutWellOrdered (m k : Nat) (hm : 0<m) : WellOrderedNotation (cutNotation m k) where
  irrefl := by intro a _ h; exact irrefl _ ((cutBefore a a).mp h)
  trans := by
    intro a b c _ _ _ h h'
    exact (cutBefore a c).mpr (trans ((cutBefore a b).mp h) ((cutBefore b c).mp h'))
  total := by
    intro a b _ _
    rcases trichotomy (uncode a) (uncode b) with h|h|h
    · exact Or.inr (Or.inl ((cutBefore a b).mpr h))
    · left
      change (a : Nat)=b
      exact Eq.trans (code_uncode a).symm (Eq.trans (congrArg ParameterFreeReaders.Buchholz.code h) (code_uncode b))
    · exact Or.inr (Or.inr ((cutBefore b a).mpr h))
  wf := by
    constructor
    let into := fun x : (cutNotation m k).order.Carrier =>
      (⟨uncode x.val,(cutValidPRExact m k x.val).mp x.property⟩ :
        {t : Term // Legal t ∧ LT t (D 0 (B m k))})
    apply Subrelation.wf _ (InvImage.wf into (finiteCutWF m k hm))
    intro a b h
    exact (cutBefore a.val b.val).mp h

def compareRawPR (m k : Nat) : PR 1 :=
  let a := one first (.proj 0 : PR 1)
  let b := one second (.proj 0 : PR 1)
  chooseZero (one (cutValidPR m k) a) .zero
    (chooseZero (one (cutValidPR m k) b) .zero (two comparePR a b))

theorem compareRawEval (m k n : Nat) :
    unary (compareRawPR m k) n=
      if unary (cutValidPR m k) (Aperture.Batch.decode n).1=0 then 0
      else if unary (cutValidPR m k) (Aperture.Batch.decode n).2=0 then 0
      else test comparePR (Aperture.Batch.decode n).1 (Aperture.Batch.decode n).2 := by
  unfold unary compareRawPR
  simp only [runChoose,runOne,runFirst,runSecond,runTwo]
  rfl

theorem compareRawBit (m k n : Nat) :
    unary (compareRawPR m k) n=0 ∨ unary (compareRawPR m k) n=1 := by
  rw [compareRawEval,comparePRExact]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · cases beforeCode (Aperture.Batch.decode n).1 (Aperture.Batch.decode n).2 <;> simp

theorem compareRawExact (m k n : Nat) :
    unary (compareRawPR m k) n=1 ↔
    unary (cutValidPR m k) (Aperture.Batch.decode n).1=1 ∧
    unary (cutValidPR m k) (Aperture.Batch.decode n).2=1 ∧
    test comparePR (Aperture.Batch.decode n).1 (Aperture.Batch.decode n).2=1 := by
  rw [compareRawEval]
  rcases cutValidBit m k (Aperture.Batch.decode n).1 with ha|ha <;>
    rcases cutValidBit m k (Aperture.Batch.decode n).2 with hb|hb <;> simp [ha,hb]

/-- All raw pair codes are decoded canonically, including pairs with
illegal component names. The ABI evaluates literal PR syntax, not a
host-computed Boolean or an arbitrary supplied interpreter. -/
@[instance_reducible] def cutEffective (m k : Nat) (hm : 0<m) :
    EffectiveWellOrderedNotation (cutNotation m k) abi where
  toWellOrderedNotation := cutWellOrdered m k hm
  encoding := naturalEncoding
  pairDecoding := pairDecode
  decision := {
    legalIndex := serialFast (cutValidPR m k)
    compareIndex := serialFast (compareRawPR m k)
    legalCheck := check_fastSerial _
    compareCheck := check_fastSerial _
    legalBit := fun n => by rw [denote_fastSerial]; exact cutValidBit m k n
    compareBit := fun n => by rw [denote_fastSerial]; exact compareRawBit m k n
    legalExact := by
      intro n
      rw [denote_fastSerial]
      unfold rawLegal naturalEncoding cutNotation OrdinalNotation.ofOrder
      simp
    compareExact := by
      intro n
      rw [denote_fastSerial,compareRawExact]
      unfold rawBefore naturalEncoding pairDecode cutNotation OrdinalNotation.ofOrder
      simp [decodeFast_eq]
      cases Aperture.Batch.decode n with
      | mk a b =>
        simp
        constructor
        · intro h; exact ⟨a,b,⟨rfl,rfl⟩,h⟩
        · rintro ⟨x,y,⟨rfl,rfl⟩,h⟩
          exact h
  }

def cutKey (m k : Nat) : Adapters.AdapterKey :=
  ⟨"Buchholz", "finite-index cut " ++ toString m ++ "/" ++ toString k, none⟩

def cutProfile (m k : Nat) : Adapters.Profile (cutKey m k) OrdinalNotation :=
  ⟨cutNotation m k⟩

@[instance_reducible] def cutProvidesWO (m k : Nat) (hm : 0 < m) :
    Adapters.Provides (cutProfile m k) WellOrderedNotation :=
  Adapters.provide _ _ (cutWellOrdered m k hm)

@[instance_reducible] def cutProvidesEffective (m k : Nat) (hm : 0 < m) :
    Adapters.Provides (cutProfile m k) (fun N => EffectiveWellOrderedNotation N abi) :=
  Adapters.provide _ _ (cutEffective m k hm)

#print axioms cutProvidesEffective
#print axioms cutWellOrdered
#print axioms cutEffective

end OrdinalAnalysisAdaptersParameterFree436

