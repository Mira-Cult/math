import PASigmaReceiptModel436.ReceiptModelIntro
import GradedClockArithmetic.ArithInduction

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.WordIndex
open Aperture.Code Aperture.Bridge
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]

/-- The induction formula is fixed arithmetic syntax from a literal PR
check. Bounded collection is not assumed as an external choice rule. -/
def collectFormula (R:PR 3) : Relation 3 :=
  .imp (ltF (.proj 0) (inc (.proj 1)))
    (.ex (.and (eqF (one wordLengthPR (.proj 0)) (.proj 1))
      (.all (.imp (ltF (.proj 0) (.proj 2))
        (.check (.comp R (args3 (add (sub (.proj 3) (.proj 2)) (.proj 0))
          (two wordGetDPR (.proj 0) (.proj 1)) (.proj 4))))))))

theorem collectExact (B:Nat→M→Prop) (R:PR 3) (n N e:M) :
    modelHolds B (collectFormula R) (Fin.cases n (args2 N e)) ↔
      (n≤ₚ N→∃ w,at1 wordLengthPR w=n ∧ ∀ i,i<ₚ n→at3 R ((N⊖ₚ n) ⊕ₚ i) (at2 wordGetDPR i w) e=O) := by
  simp only [collectFormula,modelHolds,modelEx,modelAnd,ltModel,eqModel,Equations.comp,Equations.proj,
    args2,args3,Fin.cases_zero,Fin.cases_succ,oneE,twoE,Aperture.PRA.incE,Aperture.PRA.addE,subE]
  change (n<ₚ S N→∃ w,at1 wordLengthPR w=n ∧ ∀ i,i<ₚ n→Aperture.PRA.eval R (fun j=>Aperture.PRA.eval (args3 (add (sub (.proj 3) (.proj 2)) (.proj 0)) (two wordGetDPR (.proj 0) (.proj 1)) (.proj 4) j) (Fin.cases i (Fin.cases w (Fin.cases n (args2 N e)))))=O) ↔ _
  have eq (i w:M) : (fun j=>Aperture.PRA.eval (args3 (add (sub (.proj 3) (.proj 2)) (.proj 0)) (two wordGetDPR (.proj 0) (.proj 1)) (.proj 4) j) (Fin.cases i (Fin.cases w (Fin.cases n (args2 N e)))))=push ((N⊖ₚ n)⊕ₚ i) (push (at2 wordGetDPR i w) (push e Fin.elim0)) := by
    funext j
    refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>Fin.cases ?_ (fun z=>z.elim0) l) k) j <;>
      simp only [args3,args2,Fin.cases_zero,Fin.cases_succ,Aperture.PRA.addE,subE,twoE,Equations.proj] <;> rfl
  constructor
  · intro h le
    obtain ⟨w,wl,hw⟩:=h (leSucc le)
    exact ⟨w,wl,fun i hi=>by have h':=hw i hi;rw [eq] at h';exact h'⟩
  · intro h le
    obtain ⟨w,wl,hw⟩:=h (lePred le)
    exact ⟨w,wl,fun i hi=>by rw [eq];exact hw i hi⟩

/-- Build an ascending internal word by extending a suffix one element at a
 time. The collection may be nonstandardly long; only actual uniform
 arithmetic induction for the displayed formula is used. -/
theorem collectRows (B:Nat→M→Prop) (ind:FullInduction B) (R:PR 3) (N e:M)
    (h:∀ i,i<ₚ N→∃ r,at3 R i r e=O) :
    ∃ w,at1 wordLengthPR w=N ∧ ∀ i,i<ₚ N→at3 R i (at2 wordGetDPR i w) e=O := by
  have all : ∀ n, n≤ₚ N→∃ w,at1 wordLengthPR w=n ∧ ∀ i,i<ₚ n→at3 R ((N⊖ₚ n) ⊕ₚ i) (at2 wordGetDPR i w) e=O := by
    intro n
    apply (collectExact B R n N e).mp
    apply ind (collectFormula R) (args2 N e)
    · apply (collectExact B R Z N e).mpr
      intro _
      exact ⟨Z,lengthZero,fun i hi => False.elim (noSuccZ _ hi)⟩
    · intro j ih
      apply (collectExact B R (S j) N e).mpr
      intro hj
      obtain ⟨w,wl,hw⟩ := (collectExact B R j N e).mp ih (leTrans (leStep _) hj)
      have eq := invSub (S j) N hj
      have klt : N⊖ₚ S j<ₚ N := by
        have h':S (N⊖ₚ S j)≤ₚ S (j⊕ₚ (N⊖ₚ S j)):=leSucc (leParts' _ _)
        rw [←addSucc,eq] at h'
        exact h' 
      obtain ⟨a,ha⟩ := h _ klt
      refine ⟨consN a w,by rw [lengthCons,wl],?_⟩
      intro i hi
      rcases casesZS i with rfl|⟨k,rfl⟩
      · rw [WordIndex.getZero,addZ];exact ha
      · rw [WordIndex.getSucc]
        have nj : N⊖ₚ j≠Z := by rw [ltDiff hj];exact Equations.nz _
        have eqN : S (N⊖ₚ S j)=N⊖ₚ j:=by rw [subS,pos nj]
        rw [addS,←addSucc,eqN]
        exact hw k (lePred hi)
  obtain ⟨w,wl,hw⟩:=all N (leR _)
  refine ⟨w,wl,?_⟩
  intro i hi
  have e' := hw i hi
  rwa [subSelf,addZero] at e'
#print axioms collectRows
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
