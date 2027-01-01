import PASigmaReceiptModel436.UniformTermTemplates
import PASigmaReceiptModel436.ReceiptTemplate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA.NumericSyntax.Model (evalVar evalZero evalSucc evalAdd evalMul)
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]

def lookupWitness {k:Nat}(i e z:PR k):Relation k := eqF (two wordGetDPR i e) z
def termWitness {k:Nat}(t e z:PR k):Relation k := eqF (two termEvalPR t e) z

def varWitnessRel : Relation 0 :=
  .all (.all (.all (.imp
    (lookupWitness (.proj 2) (.proj 1) (.proj 0))
    (termWitness (termTag 0 (.proj 2)) (.proj 1) (.proj 0)))))
def zeroWitnessRel : Relation 0 :=
  .all (termWitness (termTag 1 .zero) (.proj 0) .zero)
def succWitnessRel : Relation 0 :=
  .all (.all (.all (.imp
    (termWitness (.proj 2) (.proj 1) (.proj 0))
    (termWitness (termTag 2 (.proj 2)) (.proj 1) (inc (.proj 0))))))
def binaryTermWitnessRel (mul:Bool):Relation 0 :=
  .all (.all (.all (.all (.all (.imp
    (.and (termWitness (.proj 4) (.proj 2) (.proj 1))
      (termWitness (.proj 3) (.proj 2) (.proj 0)))
    (termWitness (termTag (if mul then 4 else 3) (Aperture.Code.pair (.proj 4) (.proj 3)))
      (.proj 2) (if mul then two mulPR (.proj 1) (.proj 0) else add (.proj 1) (.proj 0))))))))

theorem varWitnessValid (B:Nat→M→Prop):modelHolds B varWitnessRel Fin.elim0 := by
  unfold varWitnessRel termWitness lookupWitness termTag
  simp only [modelHolds,eqModel,twoE,pairE,Equations.proj,constE]
  intro x e z h
  change at2 termEvalPR (pairN Z x) e=z
  rw [evalVar];exact h
theorem zeroWitnessValid (B:Nat→M→Prop):modelHolds B zeroWitnessRel Fin.elim0 := by
  unfold zeroWitnessRel termWitness termTag
  simp only [modelHolds,eqModel,twoE,pairE,Equations.proj,constE,Equations.zero]
  exact evalZero
theorem succWitnessValid (B:Nat→M→Prop):modelHolds B succWitnessRel Fin.elim0 := by
  unfold succWitnessRel termWitness termTag
  simp only [modelHolds,eqModel,twoE,pairE,Equations.proj,constE,Aperture.PRA.incE]
  intro t e z h
  rw [evalSucc,h]
theorem binaryTermWitnessValid (B:Nat→M→Prop)(mul:Bool):modelHolds B (binaryTermWitnessRel mul) Fin.elim0 := by
  cases mul <;> unfold binaryTermWitnessRel termWitness termTag <;>
    simp only [modelHolds,modelAnd,eqModel,twoE,pairE,Equations.proj,constE,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false,Aperture.PRA.addE]
  · intro t u e z w
    rintro ⟨ht,hu⟩
    rw [evalAdd,ht,hu]
  · intro t u e z w
    rintro ⟨ht,hu⟩
    rw [evalMul,ht,hu]

/-- The first two coordinates and all remaining coordinates of the
original two-variable initial environment. -/
def packLookupRel : Relation 0 := .all (.all (.all (eqF
  (two wordGetDPR (.proj 0) (packTwoPR (.proj 2) (.proj 1)))
  (eqIf (.proj 0) .zero (.proj 2) (eqIf (.proj 0) (constant 1) (.proj 1) .zero)))))
theorem packLookupValid (B:Nat→M→Prop):modelHolds B packLookupRel Fin.elim0 := by
  classical
  unfold packLookupRel
  simp only [modelHolds,eqModel,twoE,packTwoExact,Equations.proj,eqIfE',Equations.zero,constE]
  intro n w i
  change at2 wordGetDPR i (packTwoM n w)=(if i=Z then n else if i=O then w else Z)
  unfold packTwoM
  rw [show (O:M)=S Z from rfl]
  rcases casesZS i with rfl|⟨j,rfl⟩
  · rw [ite_eq_left rfl];exact WordIndex.getZero _ _
  · rw [ite_eq_right (Equations.nz _)]
    rcases casesZS j with rfl|⟨k,rfl⟩
    · rw [ite_eq_left rfl,WordIndex.getSucc,WordIndex.getZero]
    · rw [ite_eq_right (fun h=>Equations.nz k (Equations.inj _ _ h)),WordIndex.getSucc,WordIndex.getSucc,getNilM]


/-- Capture-free source graph for the updated valuation, followed by a
lookup at the changed coordinate or at an unchanged coordinate. -/
def updateWitness {k:Nat}(x v e e':PR k):Relation k :=
  eqF (.comp dynamicSetPR (args3 x v e)) e'

def updateHitRel : Relation 0 :=
  .all (.all (.all (.all (.imp
    (updateWitness (.proj 3) (.proj 2) (.proj 1) (.proj 0))
    (lookupWitness (.proj 3) (.proj 0) (.proj 2))))))

def updateMissRel : Relation 0 :=
  .all (.all (.all (.all (.all (.all (.imp
    (.and (.neg (eqF (.proj 5) (.proj 4))) (.and
      (updateWitness (.proj 4) (.proj 3) (.proj 2) (.proj 1))
      (lookupWitness (.proj 5) (.proj 2) (.proj 0))))
    (lookupWitness (.proj 5) (.proj 1) (.proj 0))))))))

theorem updateHitValid (B:Nat→M→Prop)(ind:FullInduction B):modelHolds B updateHitRel Fin.elim0 := by
  classical
  unfold updateHitRel updateWitness lookupWitness
  simp only [modelHolds,eqModel,Equations.comp,twoE,Equations.proj]
  intro x v e e' h
  have hh:setDyn x v e=e':=by
    change _=_ at h
    have eq:(fun j=>eval (args3 (.proj (3:Fin 4)) (.proj 2) (.proj 1) j)
        (Fin.cases e' (Fin.cases e (Fin.cases v (Fin.cases x Fin.elim0)))))=push x (push v (push e Fin.elim0)):=by
      funext j;refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun m=>Fin.cases ?_ (fun l=>l.elim0) m) k) j <;> simp only [args3,args2,Fin.cases_zero,Fin.cases_succ,Equations.proj] <;> rfl
    rw [eq] at h
    exact h
  change at2 wordGetDPR x e'=v
  rw [←hh,dynamicSetExact B ind,ite_eq_left rfl]

theorem updateMissValid (B:Nat→M→Prop)(ind:FullInduction B):modelHolds B updateMissRel Fin.elim0 := by
  classical
  unfold updateMissRel updateWitness lookupWitness
  simp only [modelHolds,modelAnd,eqModel,Equations.comp,twoE,Equations.proj]
  intro i x v e e' z
  rintro ⟨neq,h,orig⟩
  have hh:setDyn x v e=e':=by
    have eq:(fun j=>eval (args3 (.proj (4:Fin 6)) (.proj 3) (.proj 2) j)
        (Fin.cases z (Fin.cases e' (Fin.cases e (Fin.cases v (Fin.cases x (Fin.cases i Fin.elim0)))))))=push x (push v (push e Fin.elim0)):=by
      funext j;refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun m=>Fin.cases ?_ (fun l=>l.elim0) m) k) j <;> simp only [args3,args2,Fin.cases_zero,Fin.cases_succ,Equations.proj] <;> rfl
    rw [eq] at h
    exact h
  have hneq:i≠x:=neq
  change at2 wordGetDPR i e'=z
  rw [←hh,dynamicSetExact B ind,ite_eq_right hneq];exact orig

/-- The initial and updated environments are actual total graph operations. -/
def updateGraphTotalRel : Relation 0 := .all (.all (.all (.ex (updateWitness (.proj 3) (.proj 2) (.proj 1) (.proj 0)))))
theorem updateGraphTotalValid (B:Nat→M→Prop):modelHolds B updateGraphTotalRel Fin.elim0 := by
  unfold updateGraphTotalRel updateWitness
  simp only [modelHolds,modelEx,eqModel,Equations.comp,Equations.proj]
  intro x v e
  refine ⟨setDyn x v e,?_⟩
  congr 1
  funext j
  refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun m=>Fin.cases ?_ (fun l=>l.elim0) m) k) j <;>
    simp only [args3,args2,Fin.cases_zero,Fin.cases_succ,Equations.proj] <;> rfl
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open _root_.PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
theorem varWitnessDerives : Derives (L2Logic.PAOnly.erase (varWitnessRel.compile Fin.elim0)) :=
  closedRelationDerives _ (fun _ _ _ B _=>varWitnessValid B)
theorem zeroWitnessDerives : Derives (L2Logic.PAOnly.erase (zeroWitnessRel.compile Fin.elim0)) :=
  closedRelationDerives _ (fun _ _ _ B _=>zeroWitnessValid B)
theorem succWitnessDerives : Derives (L2Logic.PAOnly.erase (succWitnessRel.compile Fin.elim0)) :=
  closedRelationDerives _ (fun _ _ _ B _=>succWitnessValid B)
theorem binaryTermWitnessDerives (mul:Bool):Derives (L2Logic.PAOnly.erase ((binaryTermWitnessRel mul).compile Fin.elim0)) :=
  closedRelationDerives _ (fun _ _ _ B _=>binaryTermWitnessValid B mul)
theorem packLookupDerives : Derives (L2Logic.PAOnly.erase (packLookupRel.compile Fin.elim0)) :=
  closedRelationDerives _ (fun _ _ _ B _=>packLookupValid B)
theorem updateHitDerives : Derives (L2Logic.PAOnly.erase (updateHitRel.compile Fin.elim0)) :=
  closedRelationDerives _ (fun _ _ _ B ind=>updateHitValid B ind)
theorem updateMissDerives : Derives (L2Logic.PAOnly.erase (updateMissRel.compile Fin.elim0)) :=
  closedRelationDerives _ (fun _ _ _ B ind=>updateMissValid B ind)
theorem updateGraphTotalDerives : Derives (L2Logic.PAOnly.erase (updateGraphTotalRel.compile Fin.elim0)) :=
  closedRelationDerives _ (fun _ _ _ B _=>updateGraphTotalValid B)
#print axioms updateHitDerives
#print axioms updateMissDerives
#print axioms updateGraphTotalDerives
#print axioms varWitnessDerives
#print axioms zeroWitnessDerives
#print axioms succWitnessDerives
#print axioms binaryTermWitnessDerives
#print axioms packLookupDerives
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt
