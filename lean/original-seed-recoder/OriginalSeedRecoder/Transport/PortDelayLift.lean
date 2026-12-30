import OriginalSeedRecoder.Transport.PortCongr
import OriginalSeedRecoder.Transport.PortDelay
import OriginalSeedRecoder.Transport.SourceReindex

/-! Weakening just above the selected slot does not change that slot or its displacement. This holds also for malformed labels. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
open Checker (liftM termLift liftAtomM liftNegM liftPairM liftQuantM underM bin)
open Exec (leOrLt small large ltLit)
theorem termRise (s k x : M) :
    termLift (S s) k x = x ∨ (F x = S s ∧ k ≤ₚ G x ∧ termLift (S s) k x = pairN (S s) (S (G x))) := by
  by_cases t : F x = Z
  · left;rw [termLift,t,condZ,condS]
  rw [termLift,condNZ t]
  by_cases b : S s = F x
  · rw [eqvHit _ _ b]
    rcases leOrLt k (G x) with h|h
    · rw [large h];exact .inr ⟨b.symm,h,by rw [b]⟩
    · rw [small h];exact .inl rfl
  · rw [eqvMiss _ _ b];exact .inl rfl

theorem chosenLift (s i x : M) :
    chosenN (S s) i (termLift (S s) (S i) x) = chosenN (S s) i x := by
  rcases termRise s (S i) x with e|⟨p,h,q⟩
  · rw [e]
  have a : i ≠ G x := ltNe h
  have b : i ≠ S (G x) := ltNe (leTrans h (leStep _))
  simp only [q,chosenN,fstPair,sndPair,p,eqvMiss _ _ a,eqvMiss _ _ b]

theorem applyLift (s k x v n l p w : M) :
    applyN v n l (termLift (S s) k x) p w = applyN v n l x p w := by
  rcases termRise s k x with e|⟨t,_,q⟩
  · rw [e]
  simp only [q,applyN,fstPair,t,condS]
theorem nextUnder (s i t : M) :
    underM s (S i) t = S (underM s i t) := by
  by_cases h : s = t
  · simp only [underM,eqvHit _ _ h]
  · simp only [underM,eqvMiss _ _ h]

namespace Cursor
theorem tri {t : M} (h : t <ₚ lit 3) : t = lit 0 ∨ t = lit 1 ∨ t = lit 2 := by
  rcases ltOrEq (show t ≤ₚ lit 2 from lePred h) with e|e
  · rcases ltOrEq (show t ≤ₚ lit 1 from lePred e) with k|k
    · rcases ltOrEq (show t ≤ₚ lit 0 from lePred k) with p|p
      · exact (noSuccZ _ p).elim
      · exact .inl p
    · exact .inr (.inl k)
  · exact .inr (.inr e)

theorem triples {t : M} (h : lit 3 <ₚ t) (b : t <ₚ lit 7) :
    t = lit 4 ∨ t = lit 5 ∨ t = lit 6 := by
  rcases ltOrEq (show t ≤ₚ lit 6 from lePred b) with e|e
  · rcases ltOrEq (show t ≤ₚ lit 5 from lePred e) with k|k
    · rcases ltOrEq (show t ≤ₚ lit 4 from lePred k) with p|p
      · exact (ltNe (show t <ₚ t from leTrans p h) rfl).elim
      · exact .inl p
    · exact .inr (.inl k)
  · exact .inr (.inr e)

omit [Model M] in
theorem toBin (n : Nat) (x y : M) : pairN (lit n) (pairN x y) = bin n x y := rfl

def delta (x p : M) := delayN (S (F p)) (G p) (liftM (S (F p)) (S (G p)) x) =
  delayN (S (F p)) (G p) x
def deltaTest : Test (M:=M) fun u => delta (F u) (G u) := by
  refine Test.eq ⟨delayN (S (F (G sym))) (G (G sym))
    (liftM (S (F (G sym))) (S (G (G sym))) (F sym)),?_⟩
    ⟨delayN (S (F (G sym))) (G (G sym)) (F sym),?_⟩
  · intro u;simp only [Checker.liftM,readN,result,sym,omega_quote]
  · intro u;simp only [sym,omega_quote]

theorem deltaAll (x p : M) : delta x p := by
  refine Checker.byForm _ deltaTest (fun _ x => x) Num.arg.snd ?_ ?_ ?_ ?_ x p
  · intro t d q h
    unfold delta
    obtain ⟨u,a,b,rfl⟩ : ∃ u a b, d = pairN u (pairN a b) :=
      ⟨F d,F (G d),G (G d),by rw [pair_decode,pair_decode]⟩
    rcases tri h with h|h|h
    · subst t
      rw [Checker.liftM,readLeaf _ (ltLit (show 0 < 3 by decide))]
      simp only [DescentReview.Q.liftF,DescentReview.Q.change,at1,pra_eval,lit,condZ]
    · subst t
      rw [liftAtomM (ltLit (show 1 < 3 by decide)) (Equations.nz _)]
      simp only [toBin,delayEq,chosenLift]
    · subst t
      rw [liftAtomM (ltLit (show 2 < 3 by decide)) (Equations.nz _)]
      simp only [toBin,delayMem]
  · intro d q _
    rw [delta,liftNegM,delayNeg,delayNeg]
  · intro t d q h k _ hb
    obtain ⟨a,b,rfl⟩ : ∃ a b, d = pairN a b := ⟨_,_,(pair_decode d).symm⟩
    rw [sndPair,delta] at hb
    rw [delta,liftPairM h k]
    rcases triples h k with rfl|rfl|rfl
    · simp only [toBin,delayImp,hb]
    · simp only [toBin,delayAnd]
    · simp only [toBin,delayOr]
  · intro t d q h _
    obtain ⟨a,b,rfl⟩ : ∃ a b, d = pairN a b := ⟨_,_,(pair_decode d).symm⟩
    rw [delta,liftQuantM h]
    rcases ltOrEq h with e|e
    · have r : lit 8 ≤ₚ t := e
      rw [delayEx' _ _ r,delayEx' _ _ r]
    · subst t;simp only [toBin,delayAll]
end Cursor

theorem delayLift (s i x : M) :
    delayN (S s) i (liftM (S s) (S i) x) = delayN (S s) i x := by
  simpa only [Cursor.delta,fstPair,sndPair] using Cursor.deltaAll x (pairN s i)

#print axioms delayLift
end Aperture.PRA.Finite.Expr.Plain
