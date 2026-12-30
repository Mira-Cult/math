import OriginalSeedRecoder.Transport.ReviewNumTransport
import OriginalSeedRecoder.Transport.ReviewChange

/-! Weakening and substitution preserve the arithmetic term checker.
    Set arguments are variables; arithmetic arguments are recursively
    evaluated expressions. No well-ordering assumption enters. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk
open Exec (leOrLt less small large eqv eqvHit eqvMiss)

theorem typeOf {c s x : M} (h : hasM c s x ≠ Z) : F x = s := by
  rw [hasM,andNZ,sameNZ] at h
  exact h.2

theorem liftHas {c u x : M} (s k : M) (hc : ContextOK c) (h : hasM c u x ≠ Z) :
    hasM (pushM c s) u (termLift s k x) ≠ Z := by
  obtain ⟨t,i,rfl⟩ : ∃ t i, x = pairN t i := ⟨_,_,(pair_decode _).symm⟩
  rcases peel t with rfl|⟨t,rfl⟩
  · rw [hasNum] at h
    obtain ⟨a,rfl⟩ := h
    rw [termLift,fstPair,sndPair,condZ]
    by_cases e : s = Z
    · rw [e,condZ,hasNum]
      exact ⟨liftNum _ _ _ hc a,rfl⟩
    · rw [condNZ e,hasNum]
      exact ⟨nCongr (ctxWidth c s).symm (depthMiss hc e).symm _ a,rfl⟩
  · rw [hasSet] at h
    obtain ⟨⟨g,l⟩,rfl⟩ := h
    rw [termLift,fstPair,sndPair,condS]
    by_cases e : s = S t
    · rw [e,eqvHit _ _ rfl]
      rcases leOrLt k i with b|b
      · rw [large b,hasSet,ctxWidth,depthHit hc g]
        exact ⟨⟨g,leSucc l⟩,rfl⟩
      · rw [small b,hasSet,ctxWidth,depthHit hc g]
        exact ⟨⟨g,leTrans l (leStep _)⟩,rfl⟩
    · rw [eqvMiss _ _ e,hasSet,ctxWidth,depthMiss hc e]
      exact ⟨⟨g,l⟩,rfl⟩

theorem subHas {c s k u w x : M} (hc : ContextOK c) (b : k ≤ₚ depth c s)
    (hw : hasM c s w ≠ Z) (h : hasM (pushM c s) u x ≠ Z) :
    hasM c u (termSub s k w x) ≠ Z := by
  obtain ⟨t,i,rfl⟩ : ∃ t i, x = pairN t i := ⟨_,_,(pair_decode _).symm⟩
  rcases peel t with rfl|⟨t,rfl⟩
  · rw [hasNum] at h
    obtain ⟨a,rfl⟩ := h
    rw [termSub,fstPair,sndPair,condZ]
    by_cases e : s = Z
    · subst s
      have v := typeOf hw
      have r : nWf c (G w) ≠ Z := by
        rw [hasM,v,condZ,andNZ] at hw
        exact hw.1
      rw [v,condZ,condZ,hasNum]
      exact ⟨subNum _ _ _ _ hc b r a,rfl⟩
    · rw [condNZ e,hasNum]
      exact ⟨nCongr (ctxWidth c s) (depthMiss hc e) _ a,rfl⟩
  · rw [hasSet,ctxWidth] at h
    obtain ⟨⟨g,l⟩,rfl⟩ := h
    rw [termSub,fstPair,sndPair,condS]
    by_cases e : s = S t
    · subst s
      rw [depthHit hc g] at l
      rw [eqvHit _ _ rfl]
      rcases leOrLt i k with z|z
      · rcases ltOrEq z with r|r
        · rw [eqvMiss _ _ (ltNe r),large z,hasSet]
          exact ⟨⟨g,leTrans r b⟩,rfl⟩
        · rw [eqvHit _ _ r];exact hw
      · rw [eqvMiss _ _ (ltNe z).symm,small z,hasSet]
        exact ⟨⟨g,lowered z l⟩,rfl⟩
    · rw [depthMiss hc e] at l
      rw [eqvMiss _ _ e,hasSet]
      exact ⟨⟨g,l⟩,rfl⟩

#print axioms liftHas
#print axioms subHas
end Aperture.PRA.Finite.Checker
