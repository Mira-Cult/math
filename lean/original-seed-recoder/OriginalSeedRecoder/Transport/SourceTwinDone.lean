import OriginalSeedRecoder.Transport.SourceTwinLocal

/-! A synchronized pair of computations gets a single induction, with
    identical child formula codes and possibly different ghost rows. -/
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

theorem twinAll (op : Transparent M) (x p q : M) : twin leafTable x p q := by
  refine twinInd leafTable ?_ x p q
  intro x p q ih
  obtain ⟨t,y,rfl⟩ : ∃ t y, x = pairN t y := ⟨_,_,(pair_decode _).symm⟩
  rcases fmCases t with lo|rfl|⟨lo,hi⟩|⟨_,hi⟩
  · rcases Cursor.tri lo with rfl|rfl|rfl
    · exact twinLeaf lo (low (show 0 ≤ 8 by decide))
    · exact twinLeaf lo (low (show 1 ≤ 8 by decide))
    · exact twinLeaf lo (low (show 2 ≤ 8 by decide))
  · exact twinNeg op ih
  · have data := Checker.smaller (d:=y) (leTrans (leStep _) lo)
    have left := leTrans (leSucc (fieldL y)) data
    have right := leTrans (leSucc (fieldR y)) data
    rcases Cursor.triples lo hi with rfl|rfl|rfl
    · have a := ih .impL (by simp only [twins,call,firstCall,stage,duo,fstPair,sndPair];exact left)
      have e := ih .impR (by simp only [twins,call,secondCall,stage,duo,fstPair,sndPair];exact right)
      simp only [twins,call,firstCall,secondCall,stage,duoRead,fstPair,sndPair] at a e
      exact twinBinary op lo hi (low (show 4 ≤ 8 by decide)) a e
    · have a := ih .andL (by simp only [twins,call,firstCall,stage,duo,fstPair,sndPair];exact left)
      have e := ih .andR (by simp only [twins,call,secondCall,stage,duo,fstPair,sndPair];exact right)
      simp only [twins,call,firstCall,secondCall,stage,duoRead,fstPair,sndPair] at a e
      exact twinBinary op lo hi (low (show 5 ≤ 8 by decide)) a e
    · have a := ih .orL (by simp only [twins,call,firstCall,stage,duo,fstPair,sndPair];exact left)
      have e := ih .orR (by simp only [twins,call,secondCall,stage,duo,fstPair,sndPair];exact right)
      simp only [twins,call,firstCall,secondCall,stage,duoRead,fstPair,sndPair] at a e
      exact twinBinary op lo hi (low (show 6 ≤ 8 by decide)) a e
  · have data := Checker.smaller (d:=y) (leTrans (leLiteral (show 3 ≤ 7 by decide)) hi)
    have right := leTrans (leSucc (fieldR y)) data
    rcases ltOrEq hi with e|rfl
    · have a := ih .ex (by simp only [twins,call,binderCall,stage,duo,fstPair,sndPair];exact right)
      simp only [twins,call,binderCall,stage,duoRead,fstPair,sndPair] at a
      rcases ltOrEq (show lit 8 ≤ₚ t from e) with s|s
      · exact twinBinder op hi (high s) a
      · subst t;exact twinBinder op hi (low (show 8 ≤ 8 by decide)) a
    · have a := ih .all (by simp only [twins,call,binderCall,stage,duo,fstPair,sndPair];exact right)
      simp only [twins,call,binderCall,stage,duoRead,fstPair,sndPair] at a
      exact twinBinder op hi (low (show 7 ≤ 8 by decide)) a

theorem follows (op : Transparent M) (v n f r b x w : M) {z z' : M}
    (h : scope z = scope z' ∧ ports z = ports z') :
    make leafTable v n f r b z x w = make leafTable v n f r b z' x w :=
  twinAll op x _ _ (coBag.mpr ⟨rfl,rfl,rfl,rfl,rfl,h,rfl⟩)

#print axioms follows
end Relay
end Aperture.PRA.Finite.Expr.Plain
