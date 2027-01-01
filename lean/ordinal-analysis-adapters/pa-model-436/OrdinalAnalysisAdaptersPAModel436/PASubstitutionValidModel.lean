import OrdinalAnalysisAdaptersPAModel436.PASyntaxParamModel
import PRALogic.ModelAutomation.PackedInduction

/-! Preservation of canonical source syntax under the actual primitive-
recursive substitution on arbitrary raw model codes. The proof is
literal model strong Boolean induction, not induction on a meta-level
finite formula. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] termHeightPR formHeightPR termSubPR formSubPR

private theorem uPos (a : M) : uHM a≠Z ↔ a≠Z := by unfold uHM;split <;> simp_all [Equations.nz]
private theorem bPos (a b : M) : bHM a b≠Z ↔ a≠Z ∧ b≠Z := by
  by_cases ha : a=Z <;> by_cases hb : b=Z <;> simp [bHM,ha,hb,Equations.nz]

private def preservationTest (height : PR 1) (subst : PR 2) : PR 2 :=
  chooseZero (one height (.proj 0)) (constant 1)
    (chooseZero (one height (two subst (.proj 0) (.proj 1))) .zero (constant 1))
private theorem preservationTestExact (h : PR 1) (s : PR 2) (n u : M) :
    at2 (preservationTest h s) n u=O ↔ at1 h n≠Z → at1 h (at2 s n u)≠Z := by
  unfold at2 preservationTest
  simp only [chooseE,oneE,twoE,Equations.proj,constE,Equations.zero]
  change cond (at1 h n) O (cond (at1 h (at2 s n u)) Z O)=O ↔ at1 h n≠Z → at1 h (at2 s n u)≠Z
  by_cases hn : at1 h n=Z
  · rw [hn,condZ];simp
  · rw [condNZ hn]
    by_cases ht : at1 h (at2 s n u)=Z
    · rw [ht,condZ];exact ⟨fun e=>False.elim (Equations.nz _ e.symm),fun bad=>False.elim (bad hn rfl)⟩
    · rw [condNZ ht];exact ⟨fun _ _=>ht,fun _=>rfl⟩

/-- A term substitution instance has valid positive syntax height whenever
both its original term and replacement term do. -/
theorem termSubHeight (x t : M) (ht : at1 termHeightPR t≠Z) (n : M)
    (hn : at1 termHeightPR n≠Z) : at1 termHeightPR (at2 termSubPR n (pairN x t))≠Z := by
  let u := pairN x t
  have main : ∀ n : M, at2 (preservationTest termHeightPR termSubPR) n u=O := by
    apply strongBool
    intro n ih
    apply (preservationTestExact ..).mpr
    intro hn
    have prior : ∀ i, i<ₚ n → at1 termHeightPR i≠Z → at1 termHeightPR (at2 termSubPR i u)≠Z :=
      fun i hi => (preservationTestExact ..).mp (ih i hi)
    let k := F n
    let a := G n
    have hp : pairN k a=n := decodePair _
    by_cases h0 : k=Z
    · rw [←hp,h0] at hn ⊢
      change at1 termHeightPR (at2 termSubPR (pairN Z a) (pairN x t))≠Z
      rw [subVar]
      split
      · exact ht
      · exact hn
    by_cases h1 : k=lit 1
    · rw [←hp,h1] at hn ⊢
      by_cases ha : a=Z
      · rw [ha,subZero];exact ha ▸ hn
      · exact False.elim (hn (termZeroOther a ha))
    by_cases h2 : k=lit 2
    · have smaller : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
      rw [←hp,h2,termSucc] at hn
      rw [←hp,h2,subSucc,termSucc]
      exact (uPos _).mpr (prior a smaller ((uPos _).mp hn))
    by_cases h3 : k=lit 3
    · let b := F a
      let c := G a
      have hd : pairN b c=a := decodePair _
      have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
      have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
      rw [←hp,h3,←hd,termBinary _ _ 3 (Or.inl rfl)] at hn
      rw [←hp,h3,←hd,subBinary 3 _ _ _ (Or.inl rfl),termBinary _ _ 3 (Or.inl rfl)]
      exact (bPos _ _).mpr ⟨prior b hb ((bPos _ _).mp hn).1,prior c hc ((bPos _ _).mp hn).2⟩
    by_cases h4 : k=lit 4
    · let b := F a
      let c := G a
      have hd : pairN b c=a := decodePair _
      have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
      have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
      rw [←hp,h4,←hd,termBinary _ _ 4 (Or.inr rfl)] at hn
      rw [←hp,h4,←hd,subBinary 4 _ _ _ (Or.inr rfl),termBinary _ _ 4 (Or.inr rfl)]
      exact (bPos _ _).mpr ⟨prior b hb ((bPos _ _).mp hn).1,prior c hc ((bPos _ _).mp hn).2⟩
    exact False.elim (hn (hp ▸ termOther k a h0 h1 h2 h3 h4))
  exact (preservationTestExact ..).mp (main n) hn

/-- Actual form substitution validity, with a fixed arbitrary-model
replacement term. Bound-variable shadowing retains the original formula. -/
theorem formSubHeight (x t : M) (ht : at1 termHeightPR t≠Z) (n : M)
    (hn : at1 formHeightPR n≠Z) : at1 formHeightPR (at2 formSubPR n (pairN x t))≠Z := by
  let u := pairN x t
  have main : ∀ n : M, at2 (preservationTest formHeightPR formSubPR) n u=O := by
    apply strongBool
    intro n ih
    apply (preservationTestExact ..).mpr
    intro hn
    have prior : ∀ i, i<ₚ n → at1 formHeightPR i≠Z → at1 formHeightPR (at2 formSubPR i u)≠Z :=
      fun i hi => (preservationTestExact ..).mp (ih i hi)
    let k := F n
    let a := G n
    have hp : pairN k a=n := decodePair _
    let b := F a
    let c := G a
    have hd : pairN b c=a := decodePair _
    by_cases h0 : k=Z
    · rw [←hp,h0,←hd] at hn ⊢
      change at1 formHeightPR (pairN (lit 0) (pairN b c))≠Z at hn
      change at1 formHeightPR (at2 formSubPR (pairN (lit 0) (pairN b c)) u)≠Z
      rw [formAtom _ _ 0 (Or.inl rfl)] at hn
      rw [subAtom 0 _ _ _ (Or.inl rfl),formAtom _ _ 0 (Or.inl rfl)]
      exact (bPos _ _).mpr ⟨termSubHeight x t ht b ((bPos _ _).mp hn).1,termSubHeight x t ht c ((bPos _ _).mp hn).2⟩
    by_cases h1 : k=lit 1
    · rw [←hp,h1,←hd,formAtom _ _ 1 (Or.inr rfl)] at hn
      rw [←hp,h1,←hd,subAtom 1 _ _ _ (Or.inr rfl),formAtom _ _ 1 (Or.inr rfl)]
      exact (bPos _ _).mpr ⟨termSubHeight x t ht b ((bPos _ _).mp hn).1,termSubHeight x t ht c ((bPos _ _).mp hn).2⟩
    by_cases h3 : k=lit 3
    · have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
      have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
      rw [←hp,h3,←hd,formImp] at hn
      rw [←hp,h3,←hd,subImp,formImp]
      exact (bPos _ _).mpr ⟨prior b hb ((bPos _ _).mp hn).1,prior c hc ((bPos _ _).mp hn).2⟩
    by_cases h4 : k=lit 4
    · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
      rw [←hp,h4,formNeg] at hn
      rw [←hp,h4,subNeg,formNeg]
      exact (uPos _).mpr (prior a ha ((uPos _).mp hn))
    by_cases h5 : k=lit 5
    · have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
      rw [←hp,h5,←hd] at hn ⊢
      change at1 formHeightPR (at2 formSubPR (pairN (lit 5) (pairN b c)) (pairN x t))≠Z
      rw [subAll]
      split
      · exact hn
      · rw [formAll] at hn ⊢
        exact (uPos _).mpr (prior c hc ((uPos _).mp hn))
    exact False.elim (hn (hp ▸ formOther k a h0 h1 h3 h4 h5))
  exact (preservationTestExact ..).mp (main n) hn

/-- Construct the actual canonical encoded substituted formula, preserving
literal validity independent of the separately tested capture condition. -/
def mkSubst {k : Nat} (p x t : PR k) := canonF (subst (raw p) x (raw t))

theorem validSubst {k : Nat} (p x t : PR k) (v : Fin k→M) (hp : VForm (Aperture.PRA.eval p v)) (ht : VTerm (Aperture.PRA.eval t v)) :
    VForm (Aperture.PRA.eval (mkSubst p x t) v) := by
  rw [mkSubst,canonFE,canonFValid,subst,twoE,pairE]
  rw [PALogic.Spec.PA.Certificate.NumericalCheck.Model.rawModel,PALogic.Spec.PA.Certificate.NumericalCheck.Model.rawModel]
  exact formSubHeight _ _ ((vTermIff _).mp ht).2 _ ((vFormIff _).mp hp).2

#print axioms termSubHeight
#print axioms formSubHeight
#print axioms validSubst
end PALogic.Spec.PA.NumericSyntax.Model
