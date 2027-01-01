import OrdinalAnalysisAdaptersPAClockReflection436.StackFiniteTermination
import OrdinalAnalysisAdaptersPAClockReflection436.LiteralFundUniformDomain

/-! Exact literal stack-step CNF rank and finite-domain preservation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

theorem rankMoveD (k : M) (s : M) (hs : F s≠Z)
    (hd : domainM (S k) (rankM s)=O) :
    domainM (S k) (rankM (at1 movePR s))=O ∧ lessM (rankM (at1 movePR s)) (rankM s)=O := by
  obtain ⟨a,r,w⟩ := (splitWord (F s)).resolve_left hs
  have eq : s=pairN (consN a r) (G s) := by
    rw [← w];exact (decodePair s).symm
  let x := G s
  change s=pairN (consN a r) x at eq
  rw [eq,rankPair,reverseCons] at hd
  rw [eq,rankPair,reverseCons,moveConsModel]
  have ad : domainM k a=O := by
    have h := (appendDomainParts (reverseM r) (consN a Z) k hd).2
    exact (domainConsParts a Z k h).1
  have go (t : M) (h : domainM (S k) t=O) (lt : lessM t (consN a Z)=O) :
      domainM (S k) (appendM (reverseM r) t)=O ∧
      lessM (appendM (reverseM r) t) (appendM (reverseM r) (consN a Z))=O :=
    ⟨replaceDomain _ _ _ _ hd h lt, appendLess _ _ _ lt⟩
  by_cases az : a=Z
  · rw [ite_eq_left az,rankPair]
    have res := go Z (zeroDomain _) (lessZeroLeft _ (Equations.nz _))
    rwa [appendRightZero] at res
  · rw [ite_eq_right az]
    have fd := fundDomainD k a x ad
    have fl := fundDrop a x az
    by_cases st : succM a x=Z
    · rw [ite_eq_left st,rankPair,reverseCons]
      exact go _ ((domainConsIff _ _ _).mpr ⟨fd,zeroDomain _,.inl rfl⟩) (headLower _ _ _ _ fl)
    · rw [ite_eq_right st,rankPair,reverseCopies]
      exact go _ (copiesDomain _ _ _ fd) (by rw [copiesSucc];exact headLower _ _ _ _ fl)

theorem towerDomainD (n : M) : domainM (S n) (at1 towerPR n)=O := by
  apply Model.induction (fun n=>domainM (S n) (at1 towerPR n)=O) (by unfold domainM;pra_matrix)
  · rw [towerZeroModel]
    exact (domainConsIff _ _ _).mpr ⟨zeroDomain _,zeroDomain _,.inl rfl⟩
  · intro i ih
    rw [towerSuccModel]
    exact (domainConsIff _ _ _).mpr ⟨ih,zeroDomain _,.inl rfl⟩

theorem runRankDomainD (n t : M) :
    domainM (S (S (S n))) (rankM (at2 runPR t n))=O := by
  apply Model.induction (fun t=>domainM (S (S (S n))) (rankM (at2 runPR t n))=O)
    (by unfold domainM rankM;pra_matrix)
  · rw [runModelZero,startModel,rankPair,reverseCons,reverseZero,appendZero]
    exact (domainConsIff _ _ _).mpr ⟨towerDomainD (S n),zeroDomain _,.inl rfl⟩
  · intro i ih
    rw [runModelSucc]
    by_cases h : F (at2 runPR i n)=Z
    · rw [moveEmptyModel _ h];exact ih
    · exact (rankMoveD (S (S n)) _ h ih).1

#print axioms rankMoveD
#print axioms runRankDomainD
end Aperture.PRA.LiteralDiagonal.Model
