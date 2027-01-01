import OrdinalAnalysisAdaptersPAClockReflection436.ArithmeticProofReduction
import OrdinalAnalysisAdaptersPAClockReflection436.SignedAtomic
import OrdinalAnalysisAdaptersPAClockReflection436.IdentityExecution
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Arithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
/-- Arithmetic terminal stability is exact for all numerical choices. -/
theorem arithLeafStable (p i e:M)(h:arithLeaf p e): F (arithRule p i)=Z∧arithNext p i e=p:=by
  let a:=G (arithForm p)
  have a3:F a≠lit 3:=by
    intro t;rcases h.2.1 with z|o
    · have n:=litInjective 0 3 (z.symm.trans t);contradiction
    · have n:=litInjective 1 3 (o.symm.trans t);contradiction
  have a4:F a≠lit 4:=by
    intro t;rcases h.2.1 with z|o
    · have n:=litInjective 0 4 (z.symm.trans t);contradiction
    · have n:=litInjective 1 4 (o.symm.trans t);contradiction
  have a5:F a≠lit 5:=by
    intro t;rcases h.2.1 with z|o
    · have n:=litInjective 0 5 (z.symm.trans t);contradiction
    · have n:=litInjective 1 5 (o.symm.trans t);contradiction
  have sh:pairN (F (arithForm p)) a=arithForm p:=decodePair _
  have z:F (arithRule p i)=Z:=by
    rcases h.2.2 with ⟨s,_⟩|⟨s,_⟩
    · have hf:arithForm p=rawPos a:=by unfold rawPos;rw [←s,sh]
      rw [arithRule,hf,principalPosLiteral _ _ a3 a4 a5,fstZ]
    · have hf:arithForm p=rawNeg a:=by unfold rawNeg;rw [←s,sh]
      rw [arithRule,hf,principalNegLiteral _ _ a3 a4 a5,fstZ]
  exact ⟨z,by rw [arithNextRead,ite_eq_left z]⟩

/-- Total actual finite arithmetic proof run, carrying arbitrary branch
reply word and the supplied original model environment. -/
def runArithPR :PR 4:=.recN (.proj 0)
  (three arithNextPR (.proj 0) (two wordGetDPR (.proj 1) (.proj 3)) (.proj 4))
def runArith (t p w e:M):M:=Preproof.at4 runArithPR t p w e

theorem runArithZero (p w e:M):runArith Z p w e=p:=by unfold runArith runArithPR Preproof.at4;rw [Equations.recZ,Equations.proj];rfl
theorem runArithSucc (t p w e:M):runArith (S t) p w e=arithNext (runArith t p w e) (at2 wordGetDPR t w) e:=by
  unfold runArith runArithPR Preproof.at4
  simp only [Equations.recS,threeEActual,twoE,Equations.proj];rfl

private theorem runArithTerm (p w e:M):Aperture.PRA.Term (fun t=>runArith t p w e):=by
  unfold runArith Preproof.at4
  apply Aperture.PRA.Term.call
  intro j;refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun j=>Fin.cases ?_ (fun j=>Fin.cases ?_ (fun z=>Fin.elim0 z) j) j) j) j
  · exact Aperture.PRA.Term.arg
  · exact Aperture.PRA.Term.par p
  · exact Aperture.PRA.Term.par w
  · exact Aperture.PRA.Term.par e

theorem runArithValid (t p w e:M)(h:arithValid p e):arithValid (runArith t p w e) e:=by
  apply Model.induction (fun t=>arithValid (runArith t p w e) e)
    (by unfold arithValid arithForm arithSeq signedTruth qfTruth runArith member;pra_matrix <;> exact runArithTerm p w e)
  · rw [runArithZero];exact h
  · intro i ih;rw [runArithSucc]
    rcases arithReduction _ (at2 wordGetDPR i w) e ih with leaf|live
    · rw [(arithLeafStable _ _ _ leaf).2];exact ih
    · exact live.2.1

theorem arithCountPositive (p e:M)(h:arithValid p e):arithCount p≠Z:=by rw [arithCountRead];exact logicalSizePositive _ h.2.1

theorem runArithLiveBound (t p w e:M)(h:arithValid p e):
    F (arithRule (runArith t p w e) Z)≠Z→arithCount (runArith t p w e)⊕ₚt≤ₚarithCount p:=by
  apply Model.induction (fun t=>F (arithRule (runArith t p w e) Z)≠Z→arithCount (runArith t p w e)⊕ₚt≤ₚarithCount p)
    (by unfold arithRule arithForm principalM runArith arithCount LEq;pra_matrix <;> exact runArithTerm p w e)
  · intro _;rw [runArithZero,addZ];exact leR _
  · intro i ih live
    let q:=runArith i p w e;let r:=at2 wordGetDPR i w
    have hv:=runArithValid i p w e h
    have step:=arithReduction q r e hv
    rcases step with leaf|step
    · have stable:=arithLeafStable q r e leaf
      rw [runArithSucc] at live
      change F (arithRule (arithNext q r e) Z)≠Z at live
      rw [stable.2] at live
      exact False.elim (live (arithLeafStable q Z e leaf).1)
    · have prior:F (arithRule q Z)≠Z:=by
        intro stop
        rcases arithReduction q Z e hv with leaf|live
        · exact step.1 (arithLeafStable q r e leaf).1
        · exact live.1 stop
      have lt:=step.2.2
      have ll:=leAddRight lt i
      rw [addSucc] at ll
      rw [runArithSucc,addS]
      exact leTrans ll (ih prior)

theorem arithBoundedStop (p w e:M)(h:arithValid p e):F (arithRule (runArith (arithCount p) p w e) Z)=Z:=by
  by_cases nz:F (arithRule (runArith (arithCount p) p w e) Z)=Z
  · exact nz
  · let q:=runArith (arithCount p) p w e
    have he:arithCount q⊕ₚarithCount p≤ₚarithCount p:=runArithLiveBound (arithCount p) p w e h nz
    have pos:arithCount q≠Z:=arithCountPositive q e (runArithValid _ _ _ _ h)
    rcases casesZS (arithCount q) with z|⟨a,z⟩
    · contradiction
    · rw [z,addSucc] at he
      have le:arithCount p≤ₚa⊕ₚarithCount p:=leParts' _ _
      exact False.elim (notLT _ (leTrans (leSucc le) he))

/-- Actual finite numerical bound: every branch-reply word reaches an
original true signed atom within the selected logical size. -/
theorem arithExecution (p w e:M)(h:arithValid p e):
    arithLeaf (runArith (arithCount p) p w e) e:=by
  have hv:=runArithValid (arithCount p) p w e h
  have z:=arithBoundedStop p w e h
  exact (arithReduction _ Z e hv).resolve_right (fun q=>q.1 z)
#print axioms runArithValid
#print axioms arithBoundedStop
#print axioms arithExecution
end PALogic.Spec.PA.Signed.Arithmetic
