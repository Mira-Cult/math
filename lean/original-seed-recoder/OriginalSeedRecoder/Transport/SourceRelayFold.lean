import OriginalSeedRecoder.Transport.SourceRelayCases

/-! A numerical transport certificate for every canonical formula accepted
    by the source checker. The table L is needed only on atomic inputs. -/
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


open JourneyLaw
variable {L : PR 1} {v d c n f r b z w x y : M}

theorem allStep (ih : Sub L d c (bin 7 x y) (bag v n f r b z w)) :
    want L d c (bin 7 x y) (bag v n f r b z w) := by
  have a := ih .all (by
    simp only [call,binderCall,bin,stage,fstPair,sndPair]
    exact leTrans (leSucc (by simpa only [sndPair] using fieldR (pairN x y)))
      (Checker.smaller (leLiteral (show 3 ≤ 7 by decide))))
  simp only [call,binderCall,bin,atStage,restored,want,grab,fstPair,sndPair] at a
  have t : Arm (lit 7 : M) 7 := low (by decide)
  rw [bin,want,restored,quantJ _ (leR (lit 7))]
  simp only [takeFirst L t,takeSingle L t,grab,splice,fstPair,sndPair]
  exact universalT a

theorem exStep {u : M} (h : lit 8 ≤ₚ u)
    (ih : Sub L d c (pairN u (pairN x y)) (bag v n f r b z w)) :
    want L d c (pairN u (pairN x y)) (bag v n f r b z w) := by
  have a := ih .ex (by
    simp only [call,binderCall,stage,fstPair,sndPair]
    exact leTrans (leSucc (by simpa only [sndPair] using fieldR (pairN x y)))
      (Checker.smaller (leTrans (leLiteral (show 3 ≤ 8 by decide)) h)))
  simp only [call,binderCall,atStage,restored,want,grab,fstPair,sndPair] at a
  rw [want,restored,quantJ _ (leTrans (leStep _) h)]
  rcases ltOrEq h with e|e
  · have t := high e
    simp only [takeFirst L t,takeSingle L t,grab,splice,fstPair,sndPair]
    exact existentialT h a
  · subst u
    have t : Arm (lit 8 : M) 8 := low (by decide)
    simp only [takeFirst L t,takeSingle L t,grab,splice,fstPair,sndPair]
    exact existentialT h a

theorem bagAll (u : M) : ∃ v n f r b z w, u = bag v n f r b z w := by
  let q := G (G (G (G u)))
  exact ⟨F u,F (G u),F (G (G u)),F (G (G (G u))),F q,F (G q),G (G q),
    by simp only [bag,q,pair_decode]⟩

theorem certify (base : BaseCase L M) (v d c n f r b z x w : M) :
    Permit v d c n f r b z x w (make L v n f r b z x w) := by
  have step : ∀ d c x p : M, Sub L d c x p → want L d c x p := by
    intro d c x p ih
    obtain ⟨v,n,f,r,b,z,w,rfl⟩ := bagAll p
    obtain ⟨t,a,rfl⟩ : ∃ t a, x = pairN t a := ⟨_,_,(pair_decode _).symm⟩
    rcases fmCases t with h|rfl|⟨h,k⟩|⟨_,k⟩
    · exact atomStep base h
    · exact negStep ih
    · obtain ⟨x,y,rfl⟩ : ∃ x y, a = pairN x y := ⟨_,_,(pair_decode _).symm⟩
      rcases Cursor.triples h k with rfl|rfl|rfl
      · exact impStep ih
      · exact andStep ih
      · exact orStep ih
    · obtain ⟨x,y,rfl⟩ : ∃ x y, a = pairN x y := ⟨_,_,(pair_decode _).symm⟩
      rcases ltOrEq k with hi|rfl
      · exact exStep hi ih
      · exact allStep ih
  have q := byCursor L step d c x (bag v n f r b z w)
  rw [want,restored] at q
  exact q

#print axioms exStep
#print axioms certify
end Relay
end Aperture.PRA.Finite.Expr.Plain
