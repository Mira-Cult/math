import OrdinalAnalysisAdaptersPAClockReflection436.LiteralFundDomain

/-! Preserve the original CNF finite-depth numerical domain even when
the depth index itself is a nonstandard PRA model numeral. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

theorem fundDomainD (k a n : M) (h : domainM k a=O) : domainM k (fundM a n)=O := by
  let test : PR 2 :=
    let a:=one first (.proj 0)
    let k:=one second (.proj 0)
    eqIf (two domainCode k a) (constant 1)
      (two domainCode k (one second (two dataPR a (.proj 1)))) (constant 1)
  have ex (a k : M) : at2 test (pairN a k) n=O ↔ (domainM k a=O→domainM k (fundM a n)=O) := by
    unfold test at2
    simp only [eqIfE',twoE,oneE,fE,gE,Equations.proj,constE]
    change (if domainM (G (pairN a k)) (F (pairN a k))=O then domainM (G (pairN a k)) (fundM (F (pairN a k)) n) else O)=O ↔ _
    rw [fstPair,sndPair]
    by_cases d : domainM k a=O
    · rw [ite_eq_left d];exact ⟨fun x _=>x,fun x=>x d⟩
    · rw [ite_eq_right d];exact ⟨fun _ d'=>False.elim (d d'),fun _=>rfl⟩
  apply (ex a k).mp _ h
  apply strongBool
  intro i ih
  let a:=F i
  let k:=G i
  have eq : pairN a k=i := decodePair _
  rw [←eq]
  apply (ex a k).mpr
  intro ha
  rcases casesZS k with kz|⟨j,kj⟩
  · rw [kz] at ha ⊢
    rw [domainZeroOnly a ha,fundZero];exact zeroDomain _
  · rcases splitWord a with az|⟨e,r,ac⟩
    · rw [az,fundZero];exact zeroDomain _
    · rw [kj,ac] at ha ⊢
      obtain ⟨he,hr,hord⟩ := (domainConsIff _ _ _).mp ha
      have ep : pairN e j<ₚ i := by
        rw [←eq,ac,kj];exact pairStrictBoth _ _ _ _ (leSucc (fstSmall e r)) (leR _)
      have rp : pairN r (S j)<ₚ i := by
        rw [←eq,ac,kj];exact pairStrictLeft _ _ _ (consGrows e r)
      rw [fundCons]
      by_cases rz : r=Z
      · rw [ite_eq_left rz]
        by_cases ez : e=Z
        · rw [ite_eq_left ez];exact zeroDomain _
        · rw [ite_eq_right ez]
          have hf := (ex e j).mp (ih _ ep) he
          by_cases bs : succM e n=Z
          · rw [ite_eq_left bs];exact (domainConsIff _ _ _).mpr ⟨hf,zeroDomain _,.inl rfl⟩
          · rw [ite_eq_right bs];exact copiesDomain _ _ _ hf
      · rw [ite_eq_right rz]
        have hfr := (ex r (S j)).mp (ih _ rp) hr
        apply (domainConsIff _ _ _).mpr
        refine ⟨he,hfr,?_⟩
        by_cases fz : fundM r n=Z
        · exact .inl fz
        · exact .inr (leLower _ _ _ (hord.resolve_left rz) ((headBound _ _ fz rz (fundDrop _ _ rz)).imp Eq.symm id))

#print axioms fundDomainD
end Aperture.PRA.LiteralDiagonal.Model
