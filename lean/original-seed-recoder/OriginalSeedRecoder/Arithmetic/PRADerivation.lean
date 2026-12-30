import ArithmeticCoding.Primitive
import PRALogic.Model
import PRALogic.Semantics
import PRALogic.Soundness
import GradedClocks.Internal.ApertureBatch
import GradedClocks.Internal.AperturePointers
import PRALogic.Enumeration
import PRALogic.Saturation
import PRALogic.TermModel
import PRALogic.Completeness
import OriginalSeedRecoder.Arithmetic.PRAJoint
import PRALogic.ProofReflection

/-!
The actual quantifier-free sentence for the two comparisons. Variables 0,1,2
denote the ordinary proof input, stage, and local certificate. All five proof-
specific symbols are fixed descriptions, never free variables over functions.
-/
namespace Aperture.PRA.Joint
open Bridge Object Object.Automation Graded.PrimitiveDescent.Encoded Graded
variable (p : Joint)

def yes (u : Tm) := Fm.eq u (.succ .zero)
def accepted := yes (.one p.check (.var 0))
def ok := yes (.three p.valid (.var 1) (.var 0) (.var 2))

def gradeRule := Fm.imp p.accepted
  (.eq (.one Code.first (.one Code.second (.one p.build (.var 0)))) (.one Code.first (.var 0)))
def startRule := Fm.imp p.accepted
  (yes (.three p.valid .zero (.var 0) (.one p.initial (.var 0))))
def stepRule := Fm.imp p.accepted (.imp p.ok
  (yes (.three p.valid (.succ (.var 1)) (.var 0)
    (.three p.update (.var 1) (.var 0) (.var 2)))))
def liveRule := Fm.imp p.accepted (.imp p.ok
  (Fm.eq (.one Code.second (.three visible (.var 1) (.var 0) (.var 2))) .zero).neg)

def rules : Theory := fun a => a ∈ [p.gradeRule,p.startRule,p.stepRule,p.liveRule]

def conclusion :=
  let u (f : PR 2) (n : Tm) := Tm.two (compose f p.build) n (.var 0)
  let n := Tm.var 1
  Fm.imp p.accepted
    (.conj (yes (.three cmp (.one Code.first (.var 0)) (u fixed n.succ) (u fixed n)))
      (yes (.two Wide.literal (u allGrades n.succ) (u allGrades n))))

section Interpretation
variable {M : Type} [Ops M] [Model M]

omit [Model M] in
theorem readYes (ν : Nat → M) (t : Tm) : (yes t).holds ν ↔ t.val ν = O := by
  rw [yes,Fm.holds,Tm.valSucc,Tm.valZero]; rfl

omit [Model M] in
theorem readGrade (ν : Nat → M) : p.gradeRule.holds ν ↔
    (at1 p.check (ν 0) = O → F (G (at1 p.build (ν 0))) = F (ν 0)) := by
  simp only [gradeRule,accepted,Fm.holds,readYes,Tm.valOne,Tm.val]; rfl

theorem readStart (ν : Nat → M) : p.startRule.holds ν ↔
    (at1 p.check (ν 0) = O → at3 p.valid Z (ν 0) (p.start (ν 0)) = O) := by
  simp only [startRule,accepted,Fm.holds,readYes,Tm.valOne,Tm.valThree,Tm.valZero,
    Tm.val,startAt]

theorem readStep (ν : Nat → M) : p.stepRule.holds ν ↔
    (at1 p.check (ν 0) = O → at3 p.valid (ν 1) (ν 0) (ν 2) = O →
      at3 p.valid (S (ν 1)) (ν 0) (p.tick (ν 1) (ν 0) (ν 2)) = O) := by
  simp only [stepRule,accepted,ok,Fm.holds,readYes,Tm.valOne,Tm.valThree,Tm.valSucc,
    Tm.val,tickAt]

theorem readLive (ν : Nat → M) : p.liveRule.holds ν ↔
    (at1 p.check (ν 0) = O → at3 p.valid (ν 1) (ν 0) (ν 2) = O → G (view (ν 2)) ≠ Z) := by
  simp only [liveRule,accepted,ok,Fm.holdsNeg,Fm.holds,readYes,Tm.valOne,Tm.valThree,
    Tm.valZero,Tm.val,visibleAt]; rfl

omit [Model M] in
theorem readConclusion (ν : Nat → M) : p.conclusion.holds ν ↔
    p.system.Descent (ν 0) (ν 1) := by
  simp only [conclusion,accepted,Fm.holdsConj,Fm.holds,readYes,Tm.valOne,Tm.valThree,
    Tm.valTwo,Tm.valSucc,Tm.val]; rfl

def inputs (x i c : M) := extend x (extend i (fun _ => c))

theorem readRules : Satisfies M p.rules ↔ ∀ x : M, p.Local x := by
  constructor
  · intro a x
    exact {
      grade := (p.readGrade (inputs x Z Z)).mp (a _ (by simp [rules]) _)
      start := (p.readStart (inputs x Z Z)).mp (a _ (by simp [rules]) _)
      step := fun i c => (p.readStep (inputs x i c)).mp (a _ (by simp [rules]) _)
      live := fun i c => (p.readLive (inputs x i c)).mp (a _ (by simp [rules]) _)
    }
  · intro l f h ν
    simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact (p.readGrade ν).mpr (l _).grade
    · exact (p.readStart ν).mpr (l _).start
    · exact (p.readStep ν).mpr ((l _).step _ _)
    · exact (p.readLive ν).mpr ((l _).live _ _)

end Interpretation

/-- An object derivation, relative to exactly the four displayed local rules. -/
theorem derivation : Derives p.rules [] p.conclusion := by
  apply complete
  intro M o m a ν _
  exact (p.readConclusion ν).mpr (p.descent ((p.readRules.mp a) _) _)

/-- Discharge the four premises with actual pure PRA derivations. -/
theorem byProofs
    (grade : Derives plain [] p.gradeRule) (start : Derives plain [] p.startRule)
    (step : Derives plain [] p.stepRule) (live : Derives plain [] p.liveRule) :
    Derives plain [] p.conclusion := by
  pra_recipe (rosterRecipe [p.gradeRule,p.startRule,p.stepRule,p.liveRule] p.derivation) <;> assumption

/-- Alternative discharge interface. Quantification over all PRA structures
    is essential: validity in the intended natural numbers would not suffice. -/
theorem byModels (h : ∀ (M : Type) [Ops M] [Model M], ∀ x : M, p.Local x) :
    Derives plain [] p.conclusion := by
  pra_recipe (rosterRecipe [p.gradeRule,p.startRule,p.stepRule,p.liveRule] p.derivation)
  all_goals
    pra_model M sat ν ctx
    exact p.readRules.mpr (h M) _ (by simp [rules]) ν

#print axioms derivation
#print axioms byProofs
#print axioms byModels
end Aperture.PRA.Joint
