import OrdinalAnalysisAdaptersPAClockReflection436.ProperPrincipalShape
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

inductive PrincipalCase : M→M→Prop where
  | impPos (a b:M):PrincipalCase (rawPos (pairN (lit 3) (pairN a b))) (lit 2)
  | impNeg (a b:M):PrincipalCase (rawNeg (pairN (lit 3) (pairN a b))) O
  | notPos (a:M):PrincipalCase (rawPos (pairN (lit 4) a)) (lit 5)
  | notNeg (a:M):PrincipalCase (rawNeg (pairN (lit 4) a)) (lit 5)
  | allPos (x a:M):PrincipalCase (rawPos (pairN (lit 5) (pairN x a))) (lit 3)
  | allNeg (x a:M):PrincipalCase (rawNeg (pairN (lit 5) (pairN x a))) (lit 4)

theorem principalCases (A i:M)(v:signedValid A)(h:viewTag A i≠Z):PrincipalCase A (viewTag A i) := by
  have sg:=viewPositiveSign A i h
  have tr:F (G A)=lit 3∨F (G A)=lit 4∨F (G A)=lit 5:=by
    by_cases t3:F (G A)=lit 3
    · exact .inl t3
    by_cases t4:F (G A)=lit 4
    · exact .inr (.inl t4)
    by_cases t5:F (G A)=lit 5
    · exact .inr (.inr t5)
    rw [viewTagRead,ite_eq_left sg,ite_eq_right t3,ite_eq_right t4,ite_eq_right t5] at h
    exact False.elim (h rfl)
  have aeq:pairN (F A) (G A)=A:=decodePair _
  have req:pairN (F (G A)) (pairN (F (G (G A))) (G (G (G A))))=G A:=by rw [decodePair,decodePair]
  have req':pairN (F (G A)) (G (G A))=G A:=decodePair _
  rcases (signedValidExact A).mp v with ⟨z|o,_⟩|r|r
  · rcases tr with t|t|t
    · have e: A=rawPos (pairN (lit 3) (pairN (F (G (G A))) (G (G (G A))))) :=
        aeq.symm.trans (congrArg₂ pairN z (req.symm.trans (congrArg (fun x=>pairN x _) t)))
      nth_rewrite 1 [e];rw [show viewTag A i=lit 2 from by rw [e,viewTag,principalImpPos,pv,fstPair]]
      exact .impPos _ _
    · have e:A=rawPos (pairN (lit 4) (G (G A))) :=
        aeq.symm.trans (congrArg₂ pairN z (req'.symm.trans (congrArg (fun x=>pairN x _) t)))
      nth_rewrite 1 [e];rw [show viewTag A i=lit 5 from by rw [e,viewTag,principalNegPos,pv,fstPair]]
      exact .notPos _
    · have e:A=rawPos (pairN (lit 5) (pairN (F (G (G A))) (G (G (G A))))) :=
        aeq.symm.trans (congrArg₂ pairN z (req.symm.trans (congrArg (fun x=>pairN x _) t)))
      nth_rewrite 1 [e];rw [show viewTag A i=lit 3 from by rw [e,viewTag,principalAllPos,pv,fstPair]]
      exact .allPos _ _
  · rcases tr with t|t|t
    · have e:A=rawNeg (pairN (lit 3) (pairN (F (G (G A))) (G (G (G A))))) :=
        aeq.symm.trans (congrArg₂ pairN o (req.symm.trans (congrArg (fun x=>pairN x _) t)))
      nth_rewrite 1 [e];rw [show viewTag A i=O from by rw [e,viewTag,principalImpNeg,pv,fstPair];rfl]
      exact .impNeg _ _
    · have e:A=rawNeg (pairN (lit 4) (G (G A))) :=
        aeq.symm.trans (congrArg₂ pairN o (req'.symm.trans (congrArg (fun x=>pairN x _) t)))
      nth_rewrite 1 [e];rw [show viewTag A i=lit 5 from by rw [e,viewTag,principalNegNeg,pv,fstPair]]
      exact .notNeg _
    · have e:A=rawNeg (pairN (lit 5) (pairN (F (G (G A))) (G (G (G A))))) :=
        aeq.symm.trans (congrArg₂ pairN o (req.symm.trans (congrArg (fun x=>pairN x _) t)))
      nth_rewrite 1 [e];rw [show viewTag A i=lit 4 from by rw [e,viewTag,principalAllNeg,pv,fstPair]]
      exact .allNeg _ _
  · exact False.elim ((viewNotResource A i h).2 r)
  · exact False.elim ((viewNotResource A i h).1 r)

private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)

theorem branchNonresource (A i:M)(v:signedValid A)(h:viewTag A i≠Z):
    F (branchOf A i)≠lit 3 := by
  have c:=principalCases A i v h
  generalize e:viewTag A i=t at c
  cases c with
  | impPos a b =>
    rw [branchOfExact];simp only [viewTag,viewLeft,principalImpPos,pv,fstPair,sndPair]
    rw [ite_eq_right (show (lit 2:M)≠O from litNe 2 1 (by decide)),rawNeg,fstPair]
    exact litNe 1 3 (by decide)
  | impNeg a b =>
    rw [branchOfExact];simp only [viewTag,viewLeft,viewRight,principalImpNeg,pv,fstPair,sndPair]
    rw [ite_eq_left (show (lit 1:M)=O from rfl)]
    by_cases z:i=Z
    · rw [ite_eq_left z,rawPos,fstPair];exact litNe 0 3 (by decide)
    · rw [ite_eq_right z,rawNeg,fstPair];exact litNe 1 3 (by decide)
  | notPos a =>
    rw [branchOfExact];simp only [viewTag,viewLeft,principalNegPos,pv,fstPair,sndPair]
    rw [ite_eq_right (show (lit 5:M)≠O from litNe 5 1 (by decide)),rawNeg,fstPair]
    exact litNe 1 3 (by decide)
  | notNeg a =>
    rw [branchOfExact];simp only [viewTag,viewLeft,principalNegNeg,pv,fstPair,sndPair]
    rw [ite_eq_right (show (lit 5:M)≠O from litNe 5 1 (by decide)),rawPos,fstPair]
    exact litNe 0 3 (by decide)
  | allPos x a =>
    rw [branchOfExact];simp only [viewTag,viewLeft,principalAllPos,pv,fstPair,sndPair]
    rw [ite_eq_right (show (lit 3:M)≠O from litNe 3 1 (by decide)),rawPos,fstPair]
    exact litNe 0 3 (by decide)
  | allNeg x a =>
    rw [branchOfExact];simp only [viewTag,viewLeft,principalAllNeg,pv,fstPair,sndPair]
    rw [ite_eq_right (show (lit 4:M)≠O from litNe 4 1 (by decide)),rawNeg,fstPair]
    exact litNe 1 3 (by decide)

#print axioms principalCases
#print axioms branchNonresource
end PALogic.Spec.PA.Signed.Preproof
