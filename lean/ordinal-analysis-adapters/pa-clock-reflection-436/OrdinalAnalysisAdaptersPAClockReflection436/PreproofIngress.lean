import OrdinalAnalysisAdaptersPAClockReflection436.PreproofGuard
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.BoundedGuard Aperture.Code.BoundedReceiptGuard
open Aperture.PRA.LiteralDiagonal.Model
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local irreducible] checkedPR
theorem seedOrdinalValid (d:M):validM (copiesM (S (F d⊕ₚF d)) (consN Z Z) Z)=O := by
  have h:domainM O (consN (Z:M) Z)=O:=(domainConsIff _ _ _).mpr ⟨zeroDomain _,zeroDomain _,.inl rfl⟩
  have hh:=copiesDomain O (consN (Z:M) Z) (S (F d⊕ₚF d)) h
  exact ((domainCheckIff _ _).mp hh).1
/-- Literal accepted original PA input always passes the raw
preproof metadata guard. This does not assert proper ingress to the
infinitary calculus or correctness of the declared cut annotation. -/
theorem seedMetadataAccept (d f m k:M)(h:at2 checkedPR d f=O):metadataAccept (at4 seedPR d f m k) := by
  let p:=at4 seedPR d f m k
  have fields:=nodeFields (Z:M) (consN (pairN Z (G f)) (absentRangeM m))
    (copiesM (S (F d⊕ₚF d)) (consN Z Z) Z) k Z (pairN d f) m Z Z
  rw [←seedExact] at fields
  obtain ⟨ht,he,ho,hc,ha,hd,hu,hl,hr⟩:=fields
  apply (metadataLocal _).mpr
  change holdsM metadataAccept (.proj 0) p metadataGuard
  simp only [metadataGuard,holdsM,oneBit,oneE,Equations.proj,constE,Equations.zero]
  unfold at1
  simp only [oneE,Equations.proj,constE,Equations.zero]
  change validM (ordM p)=O∧(accM p=Z∨accM p=O)∧_
  refine ⟨by rw [ho];exact seedOrdinalValid d,.inl ha,.inl ?_⟩
  simp only [seedG,holdsM,oneBit,eqSelf,Equations.proj,Equations.zero,constE]
  unfold at1
  simp only [Equations.proj,Equations.zero,constE]
  refine ⟨ht, (seedSourceAcceptance d f m k).mpr h,?_⟩
  change eval (PR.comp seedPR _) (push p Fin.elim0)=p
  rw [Equations.comp]
  have envEq:(fun i:Fin 4=>eval (Fin.cases (one first dataP) (Fin.cases (one second dataP) (Fin.cases auxP (Fin.cases cutP Fin.elim0))) i) (push p Fin.elim0))=push d (push f (push m (push k Fin.elim0))) := by
    funext i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun l=>Fin.cases ?_ (fun a=>Fin.cases ?_ (fun b=>Fin.elim0 b) a) l) j) i
    · simp only [Fin.cases_zero,oneE,fE];change F (at1 dataP p)=d;rw [hd,fstPair]
    · simp only [Fin.cases_succ,Fin.cases_zero,oneE,gE];change G (at1 dataP p)=f;rw [hd,sndPair]
    · exact hu
    · exact hc
  rw [envEq]
  rfl
#print axioms seedMetadataAccept
end PALogic.Spec.PA.Signed.Preproof
