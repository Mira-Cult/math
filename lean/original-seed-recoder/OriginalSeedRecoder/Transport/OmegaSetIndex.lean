import OriginalSeedRecoder.Transport.OmegaAgeLogic
import OriginalSeedRecoder.Transport.OmegaNumForm
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Rows
open Aperture.Graded.PrimitiveDescent
open Aperture.Graded.PrimitiveDescent.Walk (Diagram)
open Exec (ltLit small large)
open Aperture.PRA.Finite.Printer (result readN quadruple)

/-! Sorted insertion. The syntactic cutoff counts only the requested
sort; physical age counts every entry. Both are calculated from the
same finite prefix. -/

def relay (z p : M) := point (F p ⊕ₚ z) (G p)
theorem relayZero (p : M) : relay Z p = p := by rw [relay,addZ];exact pair_decode _
theorem relayNext (z p : M) : relay (S z) p = older (relay z p) := by
  simp only [relay,older,point,fstPair,sndPair,addS]
theorem skipOlder (z t p : M) : skip (S z) (S t) (older p) = older (skip z (S t) p) := by
  simp only [skipS,older,point,fstPair,sndPair,laterBoth]
theorem skipInit (t p : M) : skip Z (S t) p = older p := by
  rw [skipS,laterZero];rfl

def cut (s t i k : M) := eqv s t (less k i (P i) i) i
def pick (s t i k v a : M) := eqv s t (eqv i k v a) a
def post (t i p s v l : M) := pick s t i (countAt p s) (point (width p) v)
  (skip (width p) (S t) (lookup t (cut s t i (countAt p s)) (cat p l)))

theorem postOther {s t : M} (h : s ≠ t) (i p v l : M) :
    post t i p s v l = skip (width p) (S t) (lookup t i (cat p l)) := by
  rw [post,pick,eqvMiss _ _ h,cut,eqvMiss _ _ h]
theorem postTop (s p v l : M) :
    post s (countAt p s) p s v l = point (width p) v := by
  rw [post,pick,eqvHit _ _ rfl,eqvHit _ _ rfl]
theorem postSame {i k : M} (h : i ≠ k) {p s : M} (e : countAt p s = k) (v l : M) :
    post s i p s v l =
      skip (width p) (S s) (lookup s (less k i (P i) i) (cat p l)) := by
  rw [post,pick,e,eqvHit _ _ rfl,eqvMiss _ _ h,cut,eqvHit _ _ rfl]
theorem countHere (s x p : M) :
    countAt (consN (pairN s x) p) s = S (countAt p s) := by
  rw [countCons,fstPair,eqvHit _ _ rfl]
theorem countOther {u s : M} (h : u ≠ s) (x p : M) :
    countAt (consN (pairN u x) p) s = countAt p s := by
  rw [countCons,fstPair,eqvMiss _ _ h]

theorem lookupSuffix (p t i l : M) :
    lookup t (i ⊕ₚ countAt p t) (cat p l) = relay (width p) (lookup t i l) := by
  have q := byList (fun p k =>
      lookup (F k) (F (G k) ⊕ₚ countAt p (F k)) (cat p (G (G k))) =
        relay (width p) (lookup (F k) (F (G k)) (G (G k))))
    (by unfold lookup countAt cat spineAt relay point;cert_matrix)
    (fun _ k => k) Num.arg.snd
    (by intro k;rw [countNil,addZ,catNil,widthNil,relayZero])
    (by intro h p k ih
        obtain ⟨u,x,rfl⟩ : ∃ u x, h = pairN u x := ⟨_,_,(pair_decode _).symm⟩
        rw [catCons,widthCons,relayNext]
        by_cases e : u = F k
        · subst u;rw [countHere,addS,lookupSame,ih]
        · rw [countOther e,lookupOther (Ne.symm e),ih])
    p (pairN t (pairN i l))
  simpa only [fstPair,sndPair] using q

theorem postNil (t i s v l : M) : lookup t i (consN (pairN s v) l) = post t i Z s v l := by
  by_cases e : s = t
  · subst s
    rcases casesZS i with rfl|⟨i,rfl⟩
    · have r := postTop t Z v l
      rw [countNil,widthNil] at r
      rw [lookupHere,r]
    · rw [postSame (Equations.nz _) (countNil _),small (leSucc (leZ _)),predS,
        catNil,widthNil,skipInit,lookupSame]
  · rw [postOther e,catNil,widthNil,skipInit,lookupOther (Ne.symm e)]

theorem postHere (t x p s v l : M) :
    post t Z (consN (pairN t x) p) s v l = point Z x := by
  by_cases h : s = t
  · subst s
    rw [postSame (Ne.symm (Equations.nz _)) (countHere ..),large (leZ _),catCons,lookupHere]
    simp only [skipS,point,widthCons,fstPair,sndPair,laterNow]
  · rw [postOther h,catCons,lookupHere]
    simp only [skipS,point,widthCons,fstPair,sndPair,laterNow]

theorem postNext (t i x p s v l : M) :
    post t (S i) (consN (pairN t x) p) s v l = older (post t i p s v l) := by
  by_cases h : s = t
  · subst s
    by_cases e : i = countAt p t
    · subst i;rw [← countHere t x p,postTop,postTop,widthCons]
      simp only [older,point,fstPair,sndPair]
    have k : S i ≠ S (countAt p t) := fun j => e (by simpa only [predS] using congrArg P j)
    rw [postSame k (countHere ..),postSame e rfl,catCons,widthCons]
    rcases leOrLt i (countAt p t) with u|u
    · rw [large (leSucc u),large u,lookupSame,skipOlder]
    · have nz : i ≠ Z := by intro r;rw [r] at u;exact noSuccZ _ u
      rw [small (leSucc u),small u,predS]
      exact (congrArg (skip (S (width p)) (S t)) (congrArg
        (fun k => lookup t k (consN (pairN t x) (cat p l))) (pos nz).symm)).trans
          (by rw [lookupSame,skipOlder])
  · rw [postOther h,postOther h,catCons,lookupSame,widthCons,skipOlder]

theorem postOff {t u : M} (q : t ≠ u) (i x p s v l : M) :
    post t i (consN (pairN u x) p) s v l = older (post t i p s v l) := by
  by_cases h : s = t
  · subst s
    by_cases e : i = countAt p t
    · subst i
      have k := postTop t (consN (pairN u x) p) v l
      rw [countOther (Ne.symm q)] at k
      rw [k,postTop,widthCons];simp only [older,point,fstPair,sndPair]
    rw [postSame e (countOther (Ne.symm q) ..),postSame e rfl,
        catCons,widthCons,lookupOther q,skipOlder]
  · rw [postOther h,postOther h,catCons,widthCons,lookupOther q,skipOlder]


def seekMore (h k : M) := pairN (F k) (pairN (seek (F k) (F (G k)) h) (G (G k)))
def seekCase (p k : M) :=
  lookup (F k) (F (G k))
    (cat p (consN (pairN (F (G (G k))) (F (G (G (G k))))) (G (G (G (G k)))))) =
    post (F k) (F (G k)) p (F (G (G k))) (F (G (G (G k)))) (G (G (G (G k))))

theorem lookupInsert (t i p s v l : M) :
    lookup t i (cat p (consN (pairN s v) l)) = post t i p s v l := by
  have q := byList seekCase
    (by unfold seekCase post pick cut skip later point eqv less lookup cat countAt spineAt;cert_matrix)
    seekMore ⟨seekMore (head (F sym)) (G sym),by intro u;simp only [seekMore,omega_quote]⟩
    (by intro k;rw [seekCase,catNil,postNil])
    (by intro h p k ih
        obtain ⟨u,x,rfl⟩ : ∃ u x, h = pairN u x := ⟨_,_,(pair_decode _).symm⟩
        simp only [seekCase,seekMore,seek,fstPair,sndPair] at ih ⊢
        rw [catCons]
        by_cases e : F k = u
        · subst u;rw [eqvHit _ _ rfl] at ih
          rcases casesZS (F (G k)) with r|⟨i,r⟩
          · rw [r,lookupHere,postHere]
          · rw [r,predS] at ih
            rw [r,lookupSame,postNext,ih]
        · rw [eqvMiss _ _ e] at ih
          rw [lookupOther e,postOff e,ih])
    p (pairN t (pairN i (pairN s (pairN v l))))
  simpa only [seekCase,fstPair,sndPair] using q

#print axioms lookupInsert
#print axioms lookupSuffix
#print axioms postOff
end Aperture.PRA.Finite.View
