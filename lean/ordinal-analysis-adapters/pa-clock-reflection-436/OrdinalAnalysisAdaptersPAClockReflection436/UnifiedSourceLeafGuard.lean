import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceLeafRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof.UnifiedSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.Induction
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem prefixOKRead {k:Nat}(s d:PR k)(v:Fin k→M):
    eval (prefixOK s d) v=O↔Guard3 (eval s v) (eval d v):=by
  unfold prefixOK Guard3
  rw [andBitRead,twoE,SourceLeaf.frameGuardExact,oneE,eqIfE',constE]
  unfold SourceLeaf.sourceTag
  simp only [oneE,fE,gE,Equations.zero]
  change ((_∧_)∧(if F (G (MP.proofM (ProperPrefix.frame (eval s v))))=lit 18 then _ else (Z:M))=(O:M))↔_
  by_cases tg:F (G (MP.proofM (ProperPrefix.frame (eval s v))))=lit 18
  · rw [ite_eq_left tg]
    by_cases nz:Z<ₚProperPrefix.stage (eval s v)
    · rw [ltIfYes _ _ _ _ _ (show eval (.zero:PR k) v<ₚeval (one ProperPrefix.stageP s) v by rw [Equations.zero,oneE];exact nz)]
      by_cases lt:ProperPrefix.stage (eval s v)<ₚlit 5
      · rw [ltIfYes _ _ _ _ _ (show eval (one ProperPrefix.stageP s) v<ₚeval (constant 5) v by rw [oneE,constE];exact lt)]
        rw [fixedMarkersRead,oneE]
        exact ⟨fun h=>⟨h.1.1,h.1.2,tg,nz,lt,h.2⟩,fun h=>⟨⟨h.1,h.2.1⟩,h.2.2.2.2.2⟩⟩
      · rw [ltIfNo _ _ _ _ _ (show eval (constant 5) v≤ₚeval (one ProperPrefix.stageP s) v by rw [oneE,constE];exact (leOrLt _ _).resolve_right lt),Equations.zero]
        exact ⟨fun h=>False.elim (Equations.nz _ h.2.symm),fun h=>False.elim (lt h.2.2.2.2.1)⟩
    · rw [ltIfNo _ _ _ _ _ (show eval (one ProperPrefix.stageP s) v≤ₚeval (.zero : PR k) v by rw [oneE,Equations.zero];exact (leOrLt _ _).resolve_right nz),Equations.zero]
      exact ⟨fun h=>False.elim (Equations.nz _ h.2.symm),fun h=>False.elim (nz h.2.2.2.1)⟩
  · rw [ite_eq_right tg]
    exact ⟨fun h=>False.elim (Equations.nz _ h.2.symm),fun h=>False.elim (tg h.2.2.1)⟩

theorem guardRead {k:Nat}(t s d:PR k)(v:Fin k→M):eval (guardCode t s d) v=O↔Guard (eval t v) (eval s v) (eval d v):=by
  unfold guardCode switch Guard
  simp only [switch,eqIfE',constE]
  change (if eval t v=Z then _ else if eval t v=O then _ else if eval t v=lit 2 then _ else if eval t v=lit 3 then _ else if eval t v=lit 4 then _ else _)=O↔_
  by_cases z:eval t v=Z
  · rw [ite_eq_left z,guard0Read]
    simp [z,show (Z:M)≠O from fun e=>Equations.nz _ e.symm,
      show (Z:M)≠lit 2 from fun e=>Equations.nz _ e.symm,
      show (Z:M)≠lit 3 from fun e=>Equations.nz _ e.symm,
      show (Z:M)≠lit 4 from fun e=>Equations.nz _ e.symm]
  · rw [ite_eq_right z]
    by_cases o:eval t v=O
    · rw [ite_eq_left o,guard1Read]
      simp [z,o,show (O:M)≠Z from Equations.nz _,
        show (O:M)≠lit 2 from nL 1 2 (by decide),show (O:M)≠lit 3 from nL 1 3 (by decide),show (O:M)≠lit 4 from nL 1 4 (by decide)]
    · rw [ite_eq_right o]
      by_cases t2:eval t v=lit 2
      · rw [ite_eq_left t2,oneE,ResourceIdentity.guardExact]
        simp [z,o,t2,show (lit 2:M)≠Z from Equations.nz _,show (lit 2:M)≠O from nL 2 1 (by decide),nL 2 3 (by decide),nL 2 4 (by decide)]
      · rw [ite_eq_right t2]
        by_cases t3:eval t v=lit 3
        · rw [ite_eq_left t3,prefixOKRead]
          simp [z,o,t2,t3,show (lit 3:M)≠Z from Equations.nz _,show (lit 3:M)≠O from nL 3 1 (by decide),nL 3 2 (by decide),nL 3 4 (by decide)]
        · rw [ite_eq_right t3]
          by_cases t4:eval t v=lit 4
          · rw [ite_eq_left t4,twoE,ProperLoop.sourceGuardExact]
            simp [z,o,t2,t3,t4,show (lit 4:M)≠Z from Equations.nz _,show (lit 4:M)≠O from nL 4 1 (by decide),nL 4 2 (by decide),nL 4 3 (by decide)]
          · rw [ite_eq_right t4,Equations.zero]
            simp [z,o,t2,t3,t4,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]

theorem checkExact (p:M):at1 leafCheckPR p=O↔
    p=leafM (SourceLeaf.familyM p) (SourceLeaf.stateM p) (SourceLeaf.budgetM p)∧
    Guard (SourceLeaf.familyM p) (SourceLeaf.stateM p) (SourceLeaf.budgetM p):=by
  unfold leafCheckPR at1
  rw [eqIfE',leafNodeRead,Equations.proj]
  change (if nodeM (lit 7) (endOf (SourceLeaf.familyM p) (SourceLeaf.stateM p))
    (ordOf (SourceLeaf.familyM p) (SourceLeaf.stateM p)) (cutOf (SourceLeaf.familyM p) (SourceLeaf.budgetM p))
    Z (pairN (SourceLeaf.familyM p) (SourceLeaf.stateM p)) (SourceLeaf.budgetM p) Z Z=p then _ else _)=(O:M)↔_
  rw [←leafRead]
  by_cases h:leafM (SourceLeaf.familyM p) (SourceLeaf.stateM p) (SourceLeaf.budgetM p)=p
  · rw [ite_eq_left h,guardRead];exact ⟨fun g=>⟨h.symm,g⟩,fun g=>g.2⟩
  · rw [ite_eq_right h,Equations.zero]
    exact ⟨fun z=>False.elim (Equations.nz _ z.symm),fun g=>False.elim (h g.1.symm)⟩

theorem leafAdmitted (t s d:M)(h:Guard t s d):at1 leafCheckPR (leafM t s d)=O:=by
  apply (checkExact _).mpr
  obtain ⟨_,_,_,_,_,ht,hs,hd⟩:=fields t s d
  rw [ht,hs,hd];exact ⟨rfl,h⟩

#print axioms checkExact
#print axioms leafAdmitted
end PALogic.Spec.PA.Signed.Preproof.UnifiedSource
