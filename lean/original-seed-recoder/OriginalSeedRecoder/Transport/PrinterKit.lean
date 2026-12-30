import OriginalSeedRecoder.Transport.PrinterTrace

/-! Constructor equations for both passes of the compiler and for
    *any* other direct user of the 29-rule Kit. No hypothesis that
    the child, its environment or its arithmetic size is standard. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]

open Exec (litInjective eqvLit ltLit small large eqvE eqvHit eqvMiss)

theorem menuAt (f : Nat → E) (x : E) (i : M) {k n : Nat}
    (h : at1 x i = lit k) (b : k ≤ n) :
    at1 (Walk.menu x f n) i = at1 (f k) i := by
  induction n with
  | zero => rw [show k = 0 by omega,Walk.menu]
  | succ n ih =>
    unfold at1
    rw [Walk.menu,eqvE,constE]
    change Exec.eqv (at1 x i) _ _ _ = _
    rw [h]
    by_cases e : k = n+1
    · rw [e,eqvHit _ _ rfl]
    · rw [eqvMiss _ _ (fun t => e (litInjective _ _ t))]
      exact ih (by omega)

theorem transferEq {t : Nat} {i : M} (e : tagN i = lit t) (h : t ≤ 29) (f : Nat → E) :
    at1 (transfer f) i = at1 (f t) i := by
  apply menuAt _ _ _ _ h
  simp only [at1,pra_eval];exact e

theorem combineEq (K : Kit) {t : Nat} {i : M} (e : tagN i = lit t) (h : t ≤ 29) (y z : M) :
    combine K i y z = at1 (K.finish t) (pairN i (pairN y z)) := by
  apply menuAt _ _ _ _ h
  simp only [at1,pra_eval];exact e

theorem leLiteral {a b : Nat} (h : a ≤ b) : (lit a : M) ≤ₚ lit b := by
  rcases Nat.eq_or_lt_of_le h with e|e
  · subst b;exact leR _
  · exact leTrans (leStep _) (ltLit e)

theorem noKids {t : Nat} (h : t < 3 ∨ 24 ≤ t) : Rule0 (lit t : M) := by
  intro u v
  rcases h with h|h
  · rw [branch,small (ltLit h)]
  · rw [branch,large (leLiteral (show 3 ≤ t by omega)),large (leLiteral h)]

theorem hasKids {t : Nat} (h : 3 ≤ t ∧ t < 24) : More (lit t : M) := by
  intro u v
  rw [branch,large (leLiteral h.1),small (ltLit h.2)]

theorem twoKids {t : Nat} (h : Walk.Binary t) : Two (lit t : M) := by
  intro u v
  simp only [twice,eqvLit]
  unfold Walk.Binary at h
  repeat' split
  all_goals first | rfl | omega

theorem oneKid {t : Nat} (h : ¬Walk.Binary t) : One (lit t : M) := by
  intro u v
  simp only [twice,eqvLit]
  unfold Walk.Binary at h
  repeat' split
  all_goals first | rfl | omega

def nodeN (t d p q : M) := pairN t (pairN d (pairN p q))
def taskN (t d p q e : M) := pairN (nodeN t d p q) e

@[pra_eval] theorem taskTag (t d p q e : M) : tagN (taskN t d p q e) = t := by
  rw [tagN,taskN,nodeN,fstPair,fstPair]
@[pra_eval] theorem taskBlock (t d p q e : M) : blockN (taskN t d p q e) = pairN p q := by
  rw [blockN,taskN,nodeN,fstPair,sndPair,sndPair]

variable (K : Kit) {t : Nat} (d p q e : M)

theorem visitLeaf (h : t < 3 ∨ 24 ≤ t) (b : t ≤ 29) :
    let i := taskN (lit t) d p q e
    visit K (nodeN (lit t) d p q) e = at1 (K.finish t) (pairN i (pairN Z Z)) := by
  let i := taskN (lit t) d p q e
  have tag : tagN i = lit t := taskTag ..
  have k : Rule0 (tagN i) := tag.symm ▸ noKids h
  rw [visitEq]
  change answer K i = _
  rw [answer,skipEq K k,sndPair,combineEq K tag b]

theorem visitUnary (h : 3 ≤ t ∧ t < 24) (b : ¬Walk.Binary t) :
    let i := taskN (lit t) d p q e
    let y := visit K p (at1 (K.first t) i)
    visit K (nodeN (lit t) d p q) e = at1 (K.finish t) (pairN i (pairN y Z)) := by
  let i := taskN (lit t) d p q e
  have tag : tagN i = lit t := taskTag ..
  have k : More (tagN i) := tag.symm ▸ hasKids h
  have r : One (tagN i) := tag.symm ▸ oneKid b
  have hi : t ≤ 29 := by omega
  rw [visitEq]
  change answer K i = _
  rw [answer,singleEq K k r,sndPair,combineEq K tag hi,childA,transferEq tag hi,taskBlock,fstPair,visitEq]

theorem visitBinary (h : 3 ≤ t ∧ t < 24) (b : Walk.Binary t) :
    let i := taskN (lit t) d p q e
    let y := visit K p (at1 (K.first t) i)
    let z := visit K q (at1 (K.second t) i)
    visit K (nodeN (lit t) d p q) e = at1 (K.finish t) (pairN i (pairN y z)) := by
  let i := taskN (lit t) d p q e
  have tag : tagN i = lit t := taskTag ..
  have k : More (tagN i) := tag.symm ▸ hasKids h
  have r : Two (tagN i) := tag.symm ▸ twoKids b
  have hi : t ≤ 29 := by omega
  rw [visitEq]
  change answer K i = _
  rw [answer,doubleEq K k r,sndPair,combineEq K tag hi,childA,childB,
    transferEq tag hi,transferEq tag hi,taskBlock,fstPair,sndPair,visitEq,visitEq]

#print axioms visitLeaf
#print axioms visitUnary
#print axioms visitBinary
end Aperture.PRA.Finite.Printer