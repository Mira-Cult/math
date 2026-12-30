import OriginalSeedRecoder.Transport.SourcePermit
import OriginalSeedRecoder.Transport.PortDelayLift

/-! Transporting a PR predicate along the unique right spine consumes
    exactly the numerical delay. The argument applies to malformed
    labels as well, avoiding a second rank argument about canonicality. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

namespace Relay
open View (arr neg double conj disj quant equal interp tm lookup wkScope Normal depth)
open Checker (bin substM underM)
open Exec (ltLit less large small)


open Cursor (triples tri toBin)

theorem chosenCases (b x : M) : chosen b x = Z ∨ chosen b x = O := by
  rw [chosen,chosenN]
  rcases Checker.peel (F x) with h|⟨j,h⟩
  · left;rw [h,condZ]
  rw [h,condS]
  by_cases hj : S (A b) = S j
  · rw [eqvHit _ _ hj]
    by_cases hi : I b = G x
    · right;rw [eqvHit _ _ hi]
    · left;rw [eqvMiss _ _ hi]
  · left;rw [eqvMiss _ _ hj]

theorem growNormal (z t : M) : Normal (scope (grow z t)) := by
  rw [scopeGrow];exact View.normalScope ..

theorem carry (p : M → M → M → Prop) (check : checks p)
    (step : ∀ z i a t, Normal (scope z) → Good t → p z i a → p (grow z t) (S i) a)
    (x b z i a : M) : route p x b z i a := by
  refine bySpine p check ?_ x b z i a
  intro x b z i a ih en h
  obtain ⟨t,d,rfl⟩ : ∃ t d, x = pairN t d := ⟨_,_,(pair_decode _).symm⟩
  rcases fmCases t with lo|rfl|⟨lo,hi⟩|⟨_,bound⟩
  · obtain ⟨u,y,w,rfl⟩ : ∃ u y w, d = pairN u (pairN y w) :=
      ⟨F d,F (G d),G (G d),by rw [pair_decode,pair_decode]⟩
    rcases Cursor.tri lo with rfl|rfl|rfl
    · rw [sinkZero,offset,delayZero,addZ];exact h
    · rw [toBin,sinkEq,offset,delayEq,←chosen]
      rcases chosenCases b y with t|t
      · rw [t,condZ,addZ];exact h
      · rw [t,O,condS,addS,addZ];exact step _ _ _ _ en (relationGood en ..) h
    · rw [toBin,sinkMem,offset,delayMem,addZ];exact h
  · rw [sinkNeg,offset,delayNeg,O,addS,addZ];exact step _ _ _ _ en (targetGood en ..) h
  · obtain ⟨y,w,rfl⟩ : ∃ y w, d = pairN y w := ⟨_,_,(pair_decode _).symm⟩
    rcases triples lo hi with rfl|rfl|rfl
    · have q := ih (fstPair ..)
      simp only [descend,fstPair,sndPair,parsed] at q
      rw [toBin,sinkImp,offset,delayImp,addS,←addSucc]
      exact q (growNormal ..) (step _ _ _ _ en (targetGood en ..) h)
    · rw [toBin,sinkAnd,offset,delayAnd,O,addS,addZ]
      exact step _ _ _ _ en ((targetGood en ..).arr (targetGood en ..).neg) h
    · rw [toBin,sinkOr,offset,delayOr,show (lit 2:M)=S (S Z) from rfl,addS,addS,addZ]
      exact step _ _ _ _ (growNormal ..) (targetGood en ..).neg.weaker
        (step _ _ _ _ en (targetGood en ..).neg h)
  · obtain ⟨y,w,rfl⟩ : ∃ y w, d = pairN y w := ⟨_,_,(pair_decode _).symm⟩
    rcases ltOrEq bound with lt|rfl
    · have h8 : lit 8 ≤ₚ t := lt
      rw [sinkEx' h8,offset,delayEx' _ _ h8,O,addS,addZ]
      exact step _ _ _ _ en (boxGood ..) h
    · rw [toBin,sinkAll,offset,delayAll,addZ];exact h

#print axioms carry
end Relay
end Aperture.PRA.Finite.Expr.Plain
