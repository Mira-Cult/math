import ParameterFreeReadersCoding.StructuredWitnessBodies
import ParameterFreeReadersCoding.CandidateRuleComposition
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp andIntro allElim allIntro existsIntro orRight orElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

theorem structuredGoodAt (s : RuntimeSymbols) (a : NamedTy) (ha : a.general) (names ρ : Nat→Formula)
    (v k : NTerm) (W : WitnessData) :
    (.disj (structuredBad s a (shiftPred ∘ names) (shiftPred ∘ ρ) (.var 0) W)
      (retOK s (.var 0) (k.rename Nat.succ)) : Formula).at v=
      .disj (structuredBad s a names ρ v (W.subst (argSub v))) (retOK s v k) := by
  simp only [Formula.at,Formula.subst,structuredBadNumSubst _ _ ha,retOK_subst]
  have h (f : Nat→Formula) : (fun i=>paramSubst ((shiftPred ∘ f) i) (argSub v))=f := by funext i; exact shiftPredAt _ _
  rw [h names,h ρ]
  have hk : (k.rename Nat.succ).subst (argSub v)=k := by rw [NTerm.rename_subst]; exact NTerm.subst_var k
  rw [hk]
  rfl

/-- Every return to a witnessed-good continuation either is accessible
or has the explicitly supplied arithmetic negative witness. -/
def structuredGoodElim (s : RuntimeSymbols) (a : NamedTy) (ha : a.general) (names ρ : Nat→Formula)
    (v k : NTerm) (W : WitnessData) (Γ : Sequent) (g : Derives B truth Γ (structuredGood s a names ρ k W)) :
    Derives B truth Γ (.disj (structuredBad s a names ρ v (W.subst (argSub v))) (retOK s v k)) := by
  have d:=allElim v g
  rw [structuredGoodAt _ _ ha] at d
  exact d

def structuredGoodIntro (s : RuntimeSymbols) (a : NamedTy) (names ρ : Nat→Formula) (k : NTerm) (W : WitnessData) (Γ : Sequent)
    (d : Derives B truth (Γ.map (Formula.rename Nat.succ))
      (.disj (structuredBad s a (shiftPred ∘ names) (shiftPred ∘ ρ) (.var 0) W)
        (retOK s (.var 0) (k.rename Nat.succ)))) : Derives B truth Γ (structuredGood s a names ρ k W) := allIntro d

/-- Actual finite source introduction of a polymorphic negative
witness. A supplied assignment and family witness remain literal
arithmetic templates; no set quantifier or search occurs. -/
def polyWitnessIntro (s : RuntimeSymbols) (C : NamedTy) (ha : C.general) (names ρ : Nat→Formula) (v k : NTerm)
    (U K : Formula) (W : WitnessData) (Γ : Sequent)
    (hk : Derives B truth Γ (read K k))
    (hg : Derives B truth Γ (structuredGood s C names (extendAssignment U ρ) k W))
    (hbad : Derives B truth Γ (openOK s v k).neg) :
    Derives B truth Γ (structuredBad s (.all C) names ρ v (.poly U K W)) := by
  rw [structuredPoly]
  apply orRight
  apply existsIntro k
  rw [polyBodyAt _ _ ha]
  exact andIntro hk (andIntro hg hbad)

def arrWitnessIntro (s : RuntimeSymbols) (A C : NamedTy) (ha : A.localType) (hc : C.general)
    (hn : ¬(NamedTy.arr A C).localType) (names ρ : Nat→Formula) (v a k : NTerm)
    (Arg K : Formula) (W : WitnessData) (Γ : Sequent)
    (hArg : Derives B truth Γ (read Arg a)) (hK : Derives B truth Γ (read K k))
    (hA : Derives B truth Γ (read (localPred s names ρ A) a))
    (hG : Derives B truth Γ (structuredGood s C names ρ k W))
    (hBad : Derives B truth Γ (callOK s v a k).neg) :
    Derives B truth Γ (structuredBad s (.arr A C) names ρ v (.arr Arg K W)) := by
  rw [structuredArr _ _ _ hn]
  apply orRight
  apply existsIntro a
  rw [arrBodyAAt _ _ _ ha hc]
  apply existsIntro k
  rw [arrBodyKAt _ _ _ ha hc]
  exact andIntro hArg (andIntro hK (andIntro hA (andIntro hG hBad)))

#print axioms structuredGoodElim
#print axioms polyWitnessIntro
#print axioms arrWitnessIntro
end ParameterFreeReaders.Buchholz.ID.Candidates
