import OrdinalAnalysisAdaptersPAClockReflection436.StackReverseModel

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

theorem moveConsModel (a r x : M) :
    at1 movePR (pairN (consN a r) x)=
      if a=Z then pairN r (S x) else
        pairN (if succM a x=Z then consN (fundM a x) r else copiesM (S x) (fundM a x) r) x := by
  unfold at1 movePR pushPR
  simp only [chooseE,oneE,twoE,threeE,incE,pairE,fE,gE,predE,Equations.proj]
  change cond (F (pairN (consN a r) x)) (pairN (consN a r) x) _ = _
  rw [fstPair,condNZ (show consN a r≠Z from Equations.nz _)]
  change cond (F (P (F (pairN (consN a r) x)))) _ _ = _
  -- Reduce all literal vector projections to the same state.
  simp only [show push (pairN (consN a r) x) Fin.elim0 0=pairN (consN a r) x from rfl]
  simp only [sndPair,predS,consN,sndPair,fstPair]
  change cond a (pairN r (S x)) (pairN (cond (succM a x) (consN (fundM a x) r) (copiesM (S x) (fundM a x) r)) x)=_
  by_cases az : a=Z
  · rw [ite_eq_left az,az,condZ]
  · rw [ite_eq_right az,condNZ az]
    by_cases s : succM a x=Z
    · rw [ite_eq_left s,s,condZ];rfl
    · rw [ite_eq_right s,condNZ s]

def rankPR : PR 1 := one reversePR (one first (.proj 0))
def rankM (s : M) := at1 rankPR s

theorem rankExact (s : M) : rankM s=reverseM (F s) := by
  unfold rankM rankPR at1
  rw [oneE,oneE,Equations.proj,fE];rfl

theorem rankPair (w x : M) : rankM (pairN w x)=reverseM w := by rw [rankExact,fstPair]

theorem rankMove (k : Nat) (s : M) (hs : F s≠Z)
    (hd : domainM (lit (k+1)) (rankM s)=O) :
    domainM (lit (k+1)) (rankM (at1 movePR s))=O ∧ lessM (rankM (at1 movePR s)) (rankM s)=O := by
  obtain ⟨a,r,w⟩ := (splitWord (F s)).resolve_left hs
  have eq : s=pairN (consN a r) (G s) := by
    rw [← w];exact (decodePair s).symm
  let x := G s
  change s=pairN (consN a r) x at eq
  rw [eq,rankPair,reverseCons] at hd
  rw [eq,rankPair,reverseCons,moveConsModel]
  have ad : domainM (lit k) a=O := by
    have h := (appendDomainParts (reverseM r) (consN a Z) (lit k) hd).2
    exact (domainConsParts a Z (lit k) h).1
  have go (t : M) (h : domainM (lit (k+1)) t=O) (lt : lessM t (consN a Z)=O) :
      domainM (lit (k+1)) (appendM (reverseM r) t)=O ∧
      lessM (appendM (reverseM r) t) (appendM (reverseM r) (consN a Z))=O :=
    ⟨replaceDomain _ _ _ _ hd h lt, appendLess _ _ _ lt⟩
  by_cases az : a=Z
  · rw [ite_eq_left az,rankPair]
    have res := go Z (zeroDomain _) (lessZeroLeft _ (Equations.nz _))
    rwa [appendRightZero] at res
  · rw [ite_eq_right az]
    have fd := fundDomain k a x ad
    have fl := fundDrop a x az
    by_cases st : succM a x=Z
    · rw [ite_eq_left st,rankPair,reverseCons]
      exact go _ ((domainConsIff _ _ _).mpr ⟨fd,zeroDomain _,.inl rfl⟩) (headLower _ _ _ _ fl)
    · rw [ite_eq_right st,rankPair,reverseCopies]
      exact go _ (copiesDomain _ _ _ fd) (by rw [copiesSucc];exact headLower _ _ _ _ fl)

#print axioms rankMove
end Aperture.PRA.LiteralDiagonal.Model
