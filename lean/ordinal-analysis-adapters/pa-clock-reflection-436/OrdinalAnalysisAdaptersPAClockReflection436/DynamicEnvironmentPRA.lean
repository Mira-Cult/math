import PASigmaReceiptModel436.DynamicEnvironment
import OrdinalAnalysisAdaptersPAModel436.SourceGrounding

/-! Arbitrary-model exact lookup for the existing uniform packed valuation
update. The induction key includes index, environment and lookup slot:
the proof needs only quantifier-free strong induction, not FullInduction. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open Aperture.PRA.Packed.WordIndex Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type} [Ops M] [Aperture.PRA.Model M]

private theorem pairWeak (x y x' y':M) (hx:x≤ₚx') (hy:y≤ₚy') :
    pairN x y≤ₚpairN x' y':=by
  unfold pairN
  exact leTrans (leAddRight (triMono (leTrans (leAddRight hx _) (leAddLeft _ hy))) _)
    (leAddLeft _ hy)

private theorem pairLeftStep (x y:M):pairN x y<ₚpairN (S x) y:=by
  unfold pairN
  rw [addSucc,triS,addSucc]
  exact leSucc (leAddRight (leParts (tri (x⊕ₚy)) (x⊕ₚy)) y)

theorem setDynExactPRA (x v e i:M) :
    at2 wordGetDPR i (setDyn x v e)=if i=x then v else at2 wordGetDPR i e:=by
  let P(k:M):Prop :=
    (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G k)=Aperture.PRA.Packed.F k→at2 wordGetDPR (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G k)) (setDyn (Aperture.PRA.Packed.F k) v (Aperture.PRA.Packed.F (Aperture.PRA.Packed.G k)))=v) ∧
    (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G k)≠Aperture.PRA.Packed.F k→at2 wordGetDPR (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G k)) (setDyn (Aperture.PRA.Packed.F k) v (Aperture.PRA.Packed.F (Aperture.PRA.Packed.G k)))=
      at2 wordGetDPR (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G k)) (Aperture.PRA.Packed.F (Aperture.PRA.Packed.G k)))
  have all:∀ k:M,P k:=by
    refine strongQF P (by unfold P;pra_matrix) ?_
    intro k ih
    let a:=Aperture.PRA.Packed.F k
    let b:=Aperture.PRA.Packed.F (Aperture.PRA.Packed.G k)
    let c:=Aperture.PRA.Packed.G (Aperture.PRA.Packed.G k)
    have ek:pairN a (pairN b c)=k:=by
      unfold a b c
      rw [decodePair,decodePair]
    change (c=a→at2 wordGetDPR c (setDyn a v b)=v) ∧
      (c≠a→at2 wordGetDPR c (setDyn a v b)=at2 wordGetDPR c b)
    rcases casesZS a with az|⟨j,aj⟩
    · rw [az,setDynZero]
      rcases casesZS c with cz|⟨l,cl⟩
      · rw [cz,getZero];exact ⟨fun _=>rfl,fun h=>False.elim (h rfl)⟩
      · rw [cl,getSucc,getTailM];exact ⟨fun h=>False.elim (Equations.nz _ h),fun _=>rfl⟩
    · rw [aj,setDynSucc]
      rcases casesZS c with cz|⟨l,cl⟩
      · rw [cz,getZero,getHeadM];exact ⟨fun h=>False.elim (Equations.nz _ h.symm),fun _=>rfl⟩
      · rw [cl,getSucc,getTailM]
        have hb:pairN (tail b) l≤ₚpairN b (S l):=
          pairWeak _ _ _ _ (tailLe b) (leStep l)
        have small:pairN j (pairN (tail b) l)<ₚk:=by
          rw [←ek,aj,cl]
          exact ltOfLELT (pairWeak _ _ _ _ (leR j) hb) (pairLeftStep _ _)
        have prior:=ih _ small
        simp only [P,fstPair,sndPair] at prior
        exact ⟨fun h=>prior.1 (Equations.inj _ _ h),fun h=>prior.2 (fun e=>h (congrArg S e))⟩
  have h:=all (pairN x (pairN e i))
  simp only [P,fstPair,sndPair] at h
  by_cases eq:i=x
  · rw [ite_eq_left eq];exact h.1 eq
  · rw [ite_eq_right eq];exact h.2 eq

#print axioms setDynExactPRA
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
