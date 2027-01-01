import OrdinalAnalysisAdaptersPAClockReflection436.StackControlledDescent
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
def domainBelowCheck : PR 1 :=
  let a:=one first (.proj 0)
  let j:=one second (.proj 0)
  eqIf (two domainCode j a) (constant 1) (two rawLess a (one towerMarkerProgram j)) (constant 1)
theorem domainBelowCheckExact (a j:M):at1 domainBelowCheck (pairN a j)=O ↔
    (domainM j a=O→lessM a (towerMarkerM j)=O) := by
  unfold domainBelowCheck at1
  simp only [eqIfE',twoE,oneE,constE,Equations.proj,fE,gE]
  change (if domainM (G (pairN a j)) (F (pairN a j))=O then lessM (F (pairN a j)) (towerMarkerM (G (pairN a j))) else O)=O↔_
  rw [fstPair,sndPair]
  by_cases h:domainM j a=O <;> simp [h]
theorem domainBelowTower (a j:M)(h:domainM j a=O):lessM a (towerMarkerM j)=O := by
  have all:∀ p:M,at1 domainBelowCheck p=O := by
    apply strongBool1
    intro p ih
    let a:=F p
    let j:=G p
    have eq:pairN a j=p:=decodePair _
    rw [←eq]
    apply (domainBelowCheckExact _ _).mpr
    intro h
    rcases splitWord a with az|⟨e,r,ac⟩
    · rw [az];exact lessZeroLeft _ (towerMarkerNZ _)
    · rcases casesZS j with jz|⟨k,kz⟩
      · rw [jz] at h
        have z:=domainZeroOnly _ h
        rw [ac] at z;exact False.elim (Equations.nz _ z)
      · rw [kz,ac] at h ⊢
        obtain ⟨he,hr,ho⟩:=(domainConsIff _ _ _).mp h
        apply (towerCutCons _ _ _).mpr
        exact (domainBelowCheckExact e k).mp (ih _ (eq ▸ pairStrictBoth e k a j (ac ▸ leSucc (fstSmall _ _)) (kz ▸ leR _))) he
  exact (domainBelowCheckExact _ _).mp (all _) h
theorem diagonalRankInitial (n:M):diagonalRank n Z=towerMarkerM (S (S n)) := by
  unfold diagonalRank
  rw [runModelZero,startModel,rankPair,reverseCons,reverseZero,appendZero]
  rw [towerMarkerSucc]
  rfl
/-- An explicit primitive-recursive challenge from a valid initial
ordinal marker and any desired base parameter. It is not a proof search. -/
def challengeForPR : PR 2 :=
  add (.proj 1) (add (one depthCode (.proj 0)) (one second (one normDataPR (.proj 0))))
def challengeFor (a base:M):M:=at2 challengeForPR a base
theorem challengeForExact (a base:M):challengeFor a base=base⊕ₚ(depthM a⊕ₚnormM a) := by
  unfold challengeFor at2 challengeForPR
  simp only [Aperture.PRA.addE,Aperture.PRA.addE,oneE,oneE,oneE,Equations.proj,gE]
  rfl
theorem challengeBaseLe (a base:M):base≤ₚchallengeFor a base := by rw [challengeForExact];exact leParts _ _
theorem challengeNormLe (a base:M):normM a≤ₚchallengeFor a base := by
  rw [challengeForExact];exact leTrans (leParts' _ _) (leParts' _ _)
theorem challengeDepthLe (a base:M):depthM a≤ₚchallengeFor a base := by
  rw [challengeForExact];exact leTrans (leParts _ _) (leParts' _ _)
theorem challengeInitial (a base:M)(ha:validM a=O):
    lessM a (diagonalRank (challengeFor a base) Z)=O := by
  rw [diagonalRankInitial]
  apply domainBelowTower
  apply (domainCheckIff _ _).mpr
  exact ⟨ha,leTrans (challengeDepthLe _ _) (leTrans (leStep _) (leStep _))⟩
#print axioms domainBelowTower
#print axioms challengeInitial
end Aperture.PRA.LiteralDiagonal.Model
