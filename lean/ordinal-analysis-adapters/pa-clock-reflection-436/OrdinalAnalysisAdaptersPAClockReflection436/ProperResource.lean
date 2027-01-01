import OrdinalAnalysisAdaptersPAClockReflection436.ProperCoreIntro
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.BoundedGuard Aperture.Code.BoundedReceiptGuard
open PALogic.Spec.PA.Signed Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def memLit (n:M):M:=pairN (lit 2) n
def absLit (n:M):M:=pairN (lit 3) n
noncomputable def resourceEnd (n mode:M):M:=if mode=Z then consN (memLit n) (consN (absLit n) Z)
  else consN (absLit n) (consN (memLit (S n)) Z)
def resourceNode (n o mode:M):M:=at3 resourceAxPR n o mode
theorem resourceNodeExact (n o mode:M):resourceNode n o mode=nodeM O (resourceEnd n mode) o Z Z n mode Z Z := by
  unfold resourceNode resourceAxPR resourceEnd at3 pairWord memLit absLit absentPR memberPR
  simp only [nodeExact,constE,oneE,Equations.proj,Equations.zero,chooseE,incE,pairE]
  have v0:push n (push o (push mode Fin.elim0)) 0=n:=rfl
  have v1:push n (push o (push mode Fin.elim0)) 1=o:=rfl
  have v2:push n (push o (push mode Fin.elim0)) 2=mode:=rfl
  rw [v0,v1,v2]
  by_cases z:mode=Z
  · rw [z,condZ,ite_eq_left rfl];rfl
  · rw [condNZ z,ite_eq_right z];rfl

theorem resourceNodeFields (n o mode:M):
    endM (resourceNode n o mode)=resourceEnd n mode∧ordM (resourceNode n o mode)=o∧
    cutM (resourceNode n o mode)=Z∧accM (resourceNode n o mode)=Z := by
  rw [resourceNodeExact]
  exact ⟨(nodeFields _ _ _ _ _ _ _ _ _).2.1,(nodeFields _ _ _ _ _ _ _ _ _).2.2.1,(nodeFields _ _ _ _ _ _ _ _ _).2.2.2.1,(nodeFields _ _ _ _ _ _ _ _ _).2.2.2.2.1⟩
theorem oneOrdinalCode : consN (Z:M) Z=O := by
  unfold consN pairN
  simp only [addZ,triZ];rfl
theorem largeOrdinalCode (o:M)(h:lessM (consN Z Z) o=O):consN Z Z<ₚo := by
  have no:o≠Z:=by intro e;rw [e,lessZeroRight] at h;exact Equations.nz _ h.symm
  have no1:o≠O:=by intro e;rw [e,oneOrdinalCode,lessIrreflexive] at h;exact Equations.nz _ h.symm
  rw [oneOrdinalCode]
  rcases casesZS o with z|⟨a,z⟩
  · exact False.elim (no z)
  · rcases casesZS a with k|⟨b,k⟩
    · exact False.elim (no1 (by rw [z,k];rfl))
    · rw [z,k]
      exact leSucc (leSucc (leZ _))
theorem properResourceIntro (leaf:PR 1)(n o mode:M)(v:validM o=O)(large:lessM (consN Z Z) o=O)(hm:mode=Z∨mode=O):
    properCore leaf (resourceNode n o mode) := by
  have f:=resourceNodeFields n o mode
  have pf:=nodeFields (O:M) (resourceEnd n mode) o Z Z n mode Z Z
  rw [←resourceNodeExact] at pf
  apply (properCoreRoster _ _).mpr
  refine ⟨?_,?_,.inl f.2.2.2,.inl ?_⟩
  · rw [f.2.1];exact v
  · rw [f.2.1];exact large
  simp only [resourceAxG,holdsM,oneBit,eqSelf]
  unfold at1
  simp only [oneE,Equations.proj,constE,incE,pairE,Equations.zero,Aperture.PRA.Packed.Parametric.threeEActual]
  change at1 tag (resourceNode n o mode)=O∧validM (ordM (resourceNode n o mode))=O∧
    consN Z Z<ₚordM (resourceNode n o mode)∧
    (at1 auxP (resourceNode n o mode)=Z∨at1 auxP (resourceNode n o mode)=O)∧
    resourceNode (at1 dataP (resourceNode n o mode)) (ordM (resourceNode n o mode)) (at1 auxP (resourceNode n o mode))=resourceNode n o mode
  rw [pf.1,pf.2.2.1,pf.2.2.2.2.2.1,pf.2.2.2.2.2.2.1]
  exact ⟨rfl,v,largeOrdinalCode _ large,hm,rfl⟩

/-- Literal proof of n∈N from 0∉N, using exact resource axioms
and rank-zero cuts. Parameter o is the genuine starting ordinal;
the output ordinal is o+n. No proof generation by search. -/
def resourceReachPR :PR 2 :=
  .recN (three resourceAxPR .zero (.proj 0) .zero)
    (three logicalCutPR (absentPR (.proj 1)) (.proj 0)
      (three resourceAxPR (.proj 1) (one ordP (.proj 0)) (constant 1)))
def resourceReach (n o:M):M:=at2 resourceReachPR n o
theorem resourceReachZero (o:M):resourceReach Z o=resourceNode Z o Z := by
  unfold resourceReach resourceReachPR at2
  rw [Equations.recZ,Aperture.PRA.Packed.Parametric.threeEActual]
  simp only [Equations.zero,Equations.proj];rfl
theorem resourceReachSucc (n o:M):resourceReach (S n) o=
    logicalCutM (absLit n) (resourceReach n o) (resourceNode n (ordM (resourceReach n o)) O) := by
  unfold resourceReach resourceReachPR at2
  rw [Equations.recS,Aperture.PRA.Packed.Parametric.threeEActual]
  simp only [Aperture.PRA.Packed.Parametric.threeEActual,oneE,Equations.proj,constE,absentPR,pairE]
  rfl
theorem absLitValid (n:M):signedValid (absLit n) := by rw [signedValidExact,absLit,fstPair];exact .inr (.inr rfl)
theorem absLitRank (n:M):cutRank (absLit n)=Z:=cutRankResource _ _ (show (lit 2:M)≤ₚlit 3 from leStep _)
theorem absFlip (n:M):flipM (absLit n)=memLit n:=flipThree n
theorem distinctResource (a b:M):memLit a≠absLit b := by
  intro q
  have e:=congrArg F q
  rw [memLit,absLit,fstPair,fstPair] at e
  have h:=litInjective 2 3 e;contradiction

theorem resourceReachEndZero (o:M):endM (resourceReach Z o)=consN (memLit Z) (consN (absLit Z) Z) := by
  rw [resourceReachZero,(resourceNodeFields _ _ _).1,resourceEnd,ite_eq_left rfl]

/-- Exact local resource-step sequent after either the initial
or all later ladder rows. Literal deletion removes both cut
polarities, leaving no unintended absence indices. -/
theorem resourceStepEnd (n o:M)
    (h:endM (resourceReach n o)=if n=Z then consN (memLit n) (consN (absLit Z) Z) else consN (absLit Z) (consN (memLit n) Z)):
    endM (resourceReach (S n) o)=consN (absLit Z) (consN (memLit (S n)) Z) := by
  rw [resourceReachSucc,(logicalCutFields _ _ _).1,sequentCut,absFlip,h,(resourceNodeFields _ _ _).1,resourceEnd,
    ite_eq_right (show (O:M)≠Z from Equations.nz _),deleteCons,ite_eq_left rfl,deleteCons,
    ite_eq_right (distinctResource _ _),deleteZero]
  by_cases z:n=Z
  · rw [ite_eq_left z,deleteCons,ite_eq_left rfl,deleteCons,ite_eq_right (Ne.symm (distinctResource _ _)),deleteZero,appendCons,appendZero]
  · rw [ite_eq_right z,deleteCons,ite_eq_right (Ne.symm (distinctResource _ _)),deleteCons,ite_eq_left rfl,deleteZero,appendCons,appendZero]

theorem resourceReachEnd (n o:M):
    endM (resourceReach n o)=if n=Z then consN (memLit n) (consN (absLit Z) Z) else consN (absLit Z) (consN (memLit n) Z) := by
  -- Split the conditional into two quantifier-free implications:
  -- this is literal internal induction on the finite proof generator.
  have h:∀ n:M,(n=Z→endM (resourceReach n o)=consN (memLit n) (consN (absLit Z) Z))∧
    (n≠Z→endM (resourceReach n o)=consN (absLit Z) (consN (memLit n) Z)):=by
    apply Model.induction (fun n=>(n=Z→endM (resourceReach n o)=consN (memLit n) (consN (absLit Z) Z))∧
      (n≠Z→endM (resourceReach n o)=consN (absLit Z) (consN (memLit n) Z)))
      (by unfold endM resourceReach memLit absLit;pra_matrix)
    · exact ⟨fun _=>resourceReachEndZero o,fun q=>False.elim (q rfl)⟩
    · intro n ih
      refine ⟨fun z=>False.elim (Equations.nz _ z),fun _=>resourceStepEnd n o ?_⟩
      by_cases z:n=Z
      · rw [ite_eq_left z];exact ih.1 z
      · rw [ite_eq_right z];exact ih.2 z
  by_cases z:n=Z
  · rw [ite_eq_left z];exact (h n).1 z
  · rw [ite_eq_right z];exact (h n).2 z

theorem resourceReachProper (leaf:PR 1)(n o:M)(v:validM o=O)(large:lessM (consN Z Z) o=O):
    properCore leaf (resourceReach n o)∧cutM (resourceReach n o)=Z∧accM (resourceReach n o)=Z := by
  refine Model.induction (fun n=>properCore leaf (resourceReach n o)∧cutM (resourceReach n o)=Z∧accM (resourceReach n o)=Z)
    (by unfold properCore resourceReach cutM accM;pra_matrix) ?_ ?_ n
  · rw [resourceReachZero]
    have f:=resourceNodeFields (Z:M) o Z
    exact ⟨properResourceIntro _ _ _ _ v large (.inl rfl),f.2.2.1,f.2.2.2⟩
  · intro n ih
    have f:=properCoreFields _ _ ih.1
    let r:=resourceNode n (ordM (resourceReach n o)) O
    have hR:properCore leaf r:=properResourceIntro _ _ _ _ f.1 f.2.1 (.inr rfl)
    have rf:=resourceNodeFields n (ordM (resourceReach n o)) O
    have heq:ordM (resourceReach n o)=ordM r:=rf.2.1.symm
    rw [resourceReachSucc]
    refine ⟨properCutIntro _ _ _ _ ih.1 hR (absLitValid _) heq,?_⟩
    have cut:=logicalCutFields (absLit n) (resourceReach n o) r
    change cutM (logicalCutM (absLit n) (resourceReach n o) r)=Z∧accM (logicalCutM (absLit n) (resourceReach n o) r)=Z
    rw [cut.2.2.1,cut.2.2.2,absLitRank,ih.2.1,ih.2.2,rf.2.2.1,rf.2.2.2]
    have zero:normMax (Z:M) Z=Z:=by unfold normMax;split <;> rfl
    rw [zero,zero]
    exact ⟨rfl,rfl⟩
theorem resourceReachOrdinal (n o:M):
    ordM (resourceReach n o)=appendM o (copiesM n Z Z) := by
  refine Model.induction (fun n=>ordM (resourceReach n o)=appendM o (copiesM n Z Z))
    (by unfold ordM resourceReach appendM copiesM;pra_matrix) ?_ ?_ n
  · rw [resourceReachZero,(resourceNodeFields _ _ _).2.1,copiesZero,appendRightZero]
  · intro n ih
    rw [resourceReachSucc,(logicalCutFields _ _ _).2.1,ih,appendAssoc,copiesSnoc]
theorem resourceReachFinite (n:M):
    ordM (resourceReach n (consN Z (consN Z Z)))=copiesM (S (S n)) Z Z := by
  rw [resourceReachOrdinal,appendCons,appendCons,appendZero,copiesSucc,copiesSucc]
#print axioms resourceReachOrdinal
#print axioms resourceReachFinite
#print axioms properResourceIntro
#print axioms resourceReachEnd
#print axioms resourceReachProper
end PALogic.Spec.PA.Signed.Preproof
