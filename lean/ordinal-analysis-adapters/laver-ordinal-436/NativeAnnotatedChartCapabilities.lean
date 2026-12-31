import NativeAnnotatedChartOrder
import NativeReaderRecursiveCapabilities
import OrdinalAnalysis.VerifiedNotation

/-! Neutral capability instances backed by the distinct literal annotated
chart roster. The machine is total recursive on all inputs; no claim
that the whole roster is primitive recursive is made. -/
namespace OrdinalAnalysisAdapters.LaverConcrete.AnnotatedChart
open OrdinalAnalysis OrdinalAnalysis.Adapters
open NativeQuery.NativeAnnotatedChartOrder NativeQuery.RecursiveCertificateSearch
open NativeQuery.TreeOrdinalInterpretation
open NativeLongAsk.HistoricalQuietGraph
open Ordinal
noncomputable section

def chartNotation (g : Nat) : OrdinalNotation :=
  OrdinalNotation.ofOrder {legal := fun n=>validName g n=true,before := fun a b=>beforeName g a b=true}

instance notationWF (g : Nat) : WellOrderedNotation (chartNotation g) where
  irrefl a ha := (nameWO g).wf.irrefl.irrefl ⟨a,ha⟩
  trans a b c ha hb hc h k := IsTrans.trans (r:=nameLt g) ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ h k
  total a b ha hb := by
    rcases trichotomous_of (nameLt g) ⟨a,ha⟩ ⟨b,hb⟩ with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (Or.inr h)
  wf := ⟨(nameWO g).wf⟩

def legalBit (g n : Nat) : Nat := if validName g n then 1 else 0
def compareBit (g n : Nat) : Nat :=
  if validName g n.unpair.1 && validName g n.unpair.2 && beforeName g n.unpair.1 n.unpair.2 then 1 else 0

theorem legalBitComp (g : Nat) : Computable (legalBit g) :=
  (Computable.cond (nameTestsC g).1 (Computable.const 1) (Computable.const 0)).of_eq
    (fun n=>by simp [legalBit])
theorem compareBitComp (g : Nat) : Computable (compareBit g) := by
  have ha := Computable.fst.comp Computable.unpair
  have hb := Computable.snd.comp Computable.unpair
  have hv := Primrec.and.to_comp.comp ((nameTestsC g).1.comp ha) ((nameTestsC g).1.comp hb)
  have hc := (nameTestsC g).2.comp ha hb
  exact (Computable.cond (Primrec.and.to_comp.comp hv hc) (Computable.const 1) (Computable.const 0)).of_eq
    (fun n=>by simp [compareBit])

def realizeNat (f : Nat→Nat) (hf : Computable f) :
    RealizationBackend.recursive machine nameCodec nameCodec f := by
  have h : ∃ c : Nat.Partrec.Code, ∀ a, Nat.Partrec.Code.eval c a=Part.some (f a) := by
    obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf.partrec)
    exact ⟨c,fun n=>congrFun hc n⟩
  let c := Classical.choose h
  have hc := Classical.choose_spec h
  refine ⟨⟨Encodable.encode c,?_,?_⟩,⟨machineDeterministic⟩⟩
  · simp [machine]
  · intro n
    exact ⟨c,Encodable.encodek _,by rw [hc]; exact Part.mem_some _⟩

abbrev LegalDictionary (g : Nat) := RealizationBackend.recursive machine nameCodec nameCodec (legalBit g)
abbrev CompareDictionary (g : Nat) := RealizationBackend.recursive machine nameCodec nameCodec (compareBit g)
abbrev WODictionary (g : Nat) := WellOrderedNotation (chartNotation g)

theorem legalBitExact (g n : Nat) : legalBit g n=1 ↔ rawLegal (chartNotation g).order nameCodec n := by
  simp [legalBit,rawLegal,chartNotation,OrdinalNotation.ofOrder,nameCodec]
theorem compareBitExact (g n : Nat) : compareBit g n=1 ↔
    rawBefore (chartNotation g).order nameCodec n.unpair.1 n.unpair.2 := by
  simp [compareBit,rawBefore,chartNotation,OrdinalNotation.ofOrder,nameCodec,Bool.and_eq_true, and_assoc]

theorem exactCut (g : Nat) :
    Capability.Calibration.CutExhaustion (·<·) (·=·)
      (Ordinal.typein (nameLt g)) (gradeNorm (g+2)) := by
  constructor
  intro b
  rw [←intrinsicNameOrderExact]
  exact ⟨fun h=>by obtain ⟨a,ha⟩ := Ordinal.typein_surj _ h; exact ⟨a,ha.symm⟩,
    fun ⟨a,ha⟩=>ha.symm ▸ Ordinal.typein_lt_type _ a⟩

abbrev CutDictionary (g : Nat) := Capability.Calibration.CutExhaustion (·<·) (·=·)
  (Ordinal.typein (nameLt g)) (gradeNorm (g+2))

def profile (g : Nat) : Profile ⟨s!"Z_{g+2}", "intrinsic chart blocks (recursive annotated certificates)", none⟩ Nat := ⟨g⟩
instance providesWO (g : Nat) : Provides (profile g) WODictionary := provide _ _ (notationWF g)
instance providesLegal (g : Nat) : Provides (profile g) LegalDictionary := provide _ _ (realizeNat _ (legalBitComp g))
instance providesCompare (g : Nat) : Provides (profile g) CompareDictionary := provide _ _ (realizeNat _ (compareBitComp g))
instance providesCut (g : Nat) : Provides (profile g) CutDictionary := provide _ _ (exactCut g)

#print axioms notationWF
#print axioms providesLegal
#print axioms providesCompare
#print axioms providesCut
#print axioms legalBitExact
#print axioms compareBitExact
end
end OrdinalAnalysisAdapters.LaverConcrete.AnnotatedChart
