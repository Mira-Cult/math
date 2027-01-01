import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyStructuredBad
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyNormalizedWitness
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
variable {B : Bank} {truth : Nat→List Nat→Bool}
abbrev ReadyImp (h : PR 2) (p : PR 3) (B : Bank) (truth : Nat→List Nat→Bool) (A C : Formula) :=
  {d : ND.Derives B truth [A] C // PRAReady h p d}
namespace ReadyImp
variable {h : PR 2} {p : PR 3}
def hyp (A : Formula) : ReadyImp h p B truth A A :=
  ⟨ND.hyp List.mem_cons_self,ND.hyp_ready _ _ _⟩
def orLeft (A C : Formula) : ReadyImp h p B truth A (.disj A C) :=
  ⟨ND.orLeft (ND.hyp List.mem_cons_self),ND.orLeft_ready _ _ _ (ND.hyp_ready _ _ _)⟩
def mapDisjRight (P A C : Formula) (d : ReadyImp h p B truth A C) :
    ReadyImp h p B truth (.disj P A) (.disj P C) :=
  ⟨Candidates.mapDisjRight P A C d.val,mapDisjRight_ready _ _ _ _ _ _ d.property⟩
def mapDisjLeft (P A C : Formula) (d : ReadyImp h p B truth A C) :
    ReadyImp h p B truth (.disj A P) (.disj C P) :=
  ⟨Candidates.mapDisjLeft P A C d.val,mapDisjLeft_ready _ _ _ _ _ _ d.property⟩
def mapConjRight (P A C : Formula) (d : ReadyImp h p B truth A C) :
    ReadyImp h p B truth (.conj P A) (.conj P C) :=
  ⟨Candidates.mapConjRight P A C d.val,mapConjRight_ready _ _ _ _ _ _ d.property⟩
def mapConjLeft (P A C : Formula) (d : ReadyImp h p B truth A C) :
    ReadyImp h p B truth (.conj A P) (.conj C P) :=
  ⟨Candidates.mapConjLeft P A C d.val,mapConjLeft_ready _ _ _ _ _ _ d.property⟩
def mapAll (A C : Formula) (d : ReadyImp h p B truth A C) :
    ReadyImp h p B truth (.all A) (.all C) :=
  ⟨Candidates.mapAll A C d.val,mapAll_ready _ _ _ _ _ d.property⟩
def mapEx (A C : Formula) (d : ReadyImp h p B truth A C) :
    ReadyImp h p B truth (.ex A) (.ex C) :=
  ⟨Candidates.mapEx A C d.val,mapEx_ready _ _ _ _ _ d.property⟩
end ReadyImp
noncomputable def badShapeNormalizeReady (hP : PR 2) (p : PR 3) (s : RuntimeSymbols) (A : NamedTy) (names ρ : Nat→Formula)
    (v : NTerm) (W : WitnessData) :
    ReadyImp hP p B truth (structuredBad s A names ρ v W)
      (structuredBad s A names ρ v (normalizeWitness A W)) := by
  induction A generalizing names ρ v W with
  | nat | var | named=>exact ReadyImp.hyp _
  | arr A C _ ih=>
    by_cases hl : (NamedTy.arr A C).localType
    · rw [structuredBadLocal _ _ hl,structuredBadLocal _ _ hl]
      exact ReadyImp.hyp _
    · have h : localBool (.arr A C)=false := by
        cases hb:localBool (.arr A C) with
        | false=>rfl
        | true=>exact False.elim (hl ((localBoolExact _).mp hb))
      cases W with
      | dummy | poly _ _ _=>
        simp only [normalizeWitness,h,Bool.false_eq_true,↓reduceIte]
        rw [structuredArr _ _ _ hl]
        simp only [structuredBad,h,Bool.false_eq_true,↓reduceIte]
        exact ReadyImp.orLeft _ _
      | arr Arg K W=>
        simp only [normalizeWitness,h,Bool.false_eq_true,↓reduceIte]
        rw [structuredArr _ _ _ hl,structuredArr _ _ _ hl]
        apply ReadyImp.mapDisjRight
        apply ReadyImp.mapEx
        unfold arrFailureA
        apply ReadyImp.mapEx
        unfold arrFailureK
        apply ReadyImp.mapConjRight
        apply ReadyImp.mapConjRight
        apply ReadyImp.mapConjRight
        apply ReadyImp.mapConjLeft
        unfold structuredGood
        apply ReadyImp.mapAll
        apply ReadyImp.mapDisjLeft
        rw [normalizeWitnessShiftFamily,normalizeWitnessShiftFamily]
        exact ih _ _ _ _
  | all C ih=>
    cases W with
    | dummy | arr _ _ _=>
      simp only [normalizeWitness]
      rw [structuredPoly]
      change ReadyImp hP p B truth (.arith s.poly [v] false) _
      exact ReadyImp.orLeft _ _
    | poly U K W=>
      simp only [normalizeWitness]
      rw [structuredPoly,structuredPoly]
      apply ReadyImp.mapDisjRight
      apply ReadyImp.mapEx
      unfold polyFailureBody
      apply ReadyImp.mapConjRight
      apply ReadyImp.mapConjLeft
      unfold structuredGood
      apply ReadyImp.mapAll
      apply ReadyImp.mapDisjLeft
      rw [normalizeWitnessShiftFamily]
      exact ih _ _ _ _


theorem structuredPackBadReady (history : PR 2) (p : PR 3) (s : RuntimeSymbols)
    (A : NamedTy) (ha : A.general) (names ρ : Nat→Formula) (v : NTerm) (W : WitnessData) :
    Nonempty {d : ND.Derives B (runtimeTruth history p) [structuredBad s A names ρ v W]
      (badWitness s A names ρ v (packWitness (normalizeWitness A W))) // PRAReady history p d} := by
  rw [←unpackBadExact]
  obtain ⟨⟨d,hd⟩⟩:=packedNormalizedEquivReady (B:=B) history p A W
  let E:=structuredBadEquivReady history p s A ha names ρ ρ (fun _=>instEquivRefl _) (fun _=>instEquivRefl_ready _ _ _) v d hd
  let N:=badShapeNormalizeReady (B:=B) (truth:=runtimeTruth history p) history p s A names ρ v W
  exact ⟨⟨impliesTrans N.val E.val.2,impliesTrans_ready _ _ _ _ N.property E.property.2⟩⟩
#print axioms structuredPackBadReady
end ParameterFreeReaders.Buchholz.ID.Candidates
