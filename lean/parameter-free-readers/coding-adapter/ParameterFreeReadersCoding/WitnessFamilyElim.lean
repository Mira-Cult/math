import ParameterFreeReadersCoding.WitnessFamilyRules
import ParameterFreeReadersCoding.AppCandidateRule
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open PRSource (graphAtom graphRename)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp andLeft andRight existsElim)
variable {B : Bank}

/-- A slice of the actual arithmetic packed family contains precisely
the selected original family predicate. This proof eliminates three
literal numeric existential witnesses and uses pairing injectivity,
with transport of the arbitrary source formula under both equalities. -/
def sliceElim (history : PR 2) (p : PR 3) (Q : Formula) (v x : NTerm) (ρ : Nat→NTerm) :
    Derives B (runtimeTruth history p) [sliceIn Q v x ρ] (inst2 Q x v ρ) := by
  let Γ : Sequent := [sliceIn Q v x ρ]
  have h : Derives B (runtimeTruth history p) Γ (sliceIn Q v x ρ) := hyp List.mem_cons_self
  apply existsElim h
  simp only [inst2_rename]
  let x₁:=x.rename Nat.succ
  let v₁:=v.rename Nat.succ
  let ρ₁:=shiftAssignment ρ
  let P₁ := graphAtom pairIndexPR [v₁,x₁] (.var 0)
  let F₁ := familyIn Q (.var 0) ρ₁
  let Γ₁ : Sequent := .conj P₁ F₁::Γ.map (Formula.rename Nat.succ)
  change Derives B (runtimeTruth history p) Γ₁ (inst2 Q x₁ v₁ ρ₁)
  have h₁ : Derives B (runtimeTruth history p) Γ₁ (.conj P₁ F₁) := hyp List.mem_cons_self
  apply existsElim (andRight h₁)
  simp only [inst2_rename]
  let x₂:=x₁.rename Nat.succ
  let v₂:=v₁.rename Nat.succ
  let ρ₂:=shiftAssignment ρ₁
  let M₂:=familyMember Q (.var 0) (.var 1) ρ₂
  let Γ₂ : Sequent := M₂::Γ₁.map (Formula.rename Nat.succ)
  change Derives B (runtimeTruth history p) Γ₂ (inst2 Q x₂ v₂ ρ₂)
  have h₂ : Derives B (runtimeTruth history p) Γ₂ M₂ := hyp List.mem_cons_self
  apply existsElim h₂
  simp only [inst2_rename]
  let x₃:=x₂.rename Nat.succ
  let v₃:=v₂.rename Nat.succ
  let ρ₃:=shiftAssignment ρ₂
  let P₃ := graphAtom pairIndexPR [.var 1,.var 0] (.var 2)
  let Q₃ := inst2 Q (.var 0) (.var 1) ρ₃
  let Γ₃ : Sequent := .conj P₃ Q₃::Γ₂.map (Formula.rename Nat.succ)
  change Derives B (runtimeTruth history p) Γ₃ (inst2 Q x₃ v₃ ρ₃)
  have h₃ : Derives B (runtimeTruth history p) Γ₃ (.conj P₃ Q₃) := hyp List.mem_cons_self
  have g₁ : Derives B (runtimeTruth history p) Γ₃ (graphAtom pairIndexPR [v₃,x₃] (.var 2)) := by
    have e : ((.conj P₁ F₁ : Formula).rename Nat.succ).rename Nat.succ =
        .conj (graphAtom pairIndexPR [v₃,x₃] (.var 2)) (familyIn Q (.var 2) ρ₃) := by
      simp only [P₁,F₁,Formula.rename,graphRename,List.map_cons,List.map_nil,familyInRename]
      rfl
    apply andLeft (q:=familyIn Q (.var 2) ρ₃)
    rw [←e]
    apply hyp
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  let G := graphAtom pairIndexPR [v₃,x₃] (.var 2)
  apply useBack [G,P₃] (pairFamilyTransportInst history p Q x₃ v₃ (.var 0) (.var 1) (.var 2) ρ₃) (andRight h₃)
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  by_cases he : a=G
  · subst a; exact g₁
  · have h:=ha.resolve_left he; subst a; exact andLeft h₃

#print axioms sliceElim
end ParameterFreeReaders.Buchholz.ID.Candidates
