import OriginalSeedRecoder.Transport.OmegaScope
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Rows

def seek (s i h : M) := eqv s (F h) (P i) i
def found (s i h y : M) := eqv s (F h) (cond i (point Z (G h)) y) y
def older (p : M) := point (S (F p)) (G p)
def lInput (u : M) := pairN (tail (F u)) (pairN (F (G u))
    (seek (F (G u)) (G (G u)) (head (F u))))
def lFold : Fold where
  rank := F sym
  base := point Z (number Z)
  left := lInput sym
  right := lInput sym
  combine := found (F (G (F sym))) (G (G (F sym))) (head (F (F sym))) (older (F (G sym)))
def lookup (s i l : M) := at1 lFold.term (pairN l (pairN s i))

@[omega_quote] theorem qseek (a b c : PR 1) (u : M) :
    at1 (seek a b c) u = seek (at1 a u) (at1 b u) (at1 c u) := by simp only [seek,omega_quote]
@[omega_quote] theorem qlookup (a b c : PR 1) (u : M) :
    at1 (lookup a b c) u = lookup (at1 a u) (at1 b u) (at1 c u) := by simp only [lookup,omega_quote]
@[omega_quote] theorem qolder (a : PR 1) (u : M) :
    at1 (older a) u = older (at1 a u) := by simp only [older,omega_quote]

theorem lookupGood : lFold.Good M := by
  intro u h
  simp only [Fold.weight,lFold,lInput,omega_quote,fstPair] at *
  exact ⟨shortTail h,shortTail h⟩
theorem lookupNil (s i : M) : lookup s i Z = point Z (number Z) := by
  rw [lookup,Fold.leaf _ (by simp only [Fold.weight,lFold,omega_quote,fstPair])]
  simp only [lFold,omega_quote]
theorem lookupCons (s i h l : M) : lookup s i (consN h l) =
    found s i h (older (lookup s (seek s i h) l)) := by
  rw [lookup,Fold.node _ lookupGood (by simp only [Fold.weight,lFold,omega_quote,fstPair];exact Equations.nz _)]
  simp only [Binary.merge,lFold,lInput,found,omega_quote,fstPair,sndPair,tailCons,headCons,lookup]

theorem lookupHere (s x l : M) : lookup s Z (consN (pairN s x) l) = point Z x := by
  rw [lookupCons,found,fstPair,eqvHit _ _ rfl,condZ,sndPair]
theorem lookupSame (s i x l : M) : lookup s (S i) (consN (pairN s x) l) =
    older (lookup s i l) := by
  rw [lookupCons,found,seek,fstPair,eqvHit _ _ rfl,eqvHit _ _ rfl,condS,predS]
theorem lookupOther {s t : M} (h : s ≠ t) (i x l : M) :
    lookup s i (consN (pairN t x) l) = older (lookup s i l) := by
  rw [lookupCons,found,seek,fstPair,eqvMiss _ _ h,eqvMiss _ _ h]

theorem byList (p : M → M → Prop) (w : Test (fun u => p (F u) (G u)))
    (d : M → M → M) (c : Num (fun u => d (head (F u)) (G u)))
    (start : ∀ e, p Z e)
    (step : ∀ h l e, p l (d h e) → p (consN h l) e)
    (l a : M) : p l a := by
  let fc := pairN (tail (F sym)) c.code
  have T : ∀ u : M, at1 w.code u = O := by
    apply treeInduction (F sym) w.code [fc]
    intro u ih
    have m := ih fc (by simp)
    rw [w.eval]
    have eq (k : M) : at1 (F sym) k = F k := by simp only [omega_quote]
    have lf : at1 fc u = pairN (tail (F u)) (d (head (F u)) (G u)) := by
      simp only [fc,omega_quote,c.eval]
    rw [lf,eq,eq,w.eval,fstPair,sndPair] at m
    by_cases h : F u = Z
    · rw [h];exact start _
    · have a := step _ _ _ (m (shortTail h))
      rw [cons_decode h] at a;exact a
  have j := (w.eval _).mp (T (pairN l a))
  simpa only [fstPair,sndPair] using j

theorem chOlder (u x : M) : onPt u (older x) = older (onPt u x) := by
  simp only [older,point,onPair,onAge,onTerm]

theorem chFound (u s i h y : M) : onPt u (found s i h y) = found s i (onPt u h) (onPt u y) := by
  rw [found,found,onAge,onTerm]
  by_cases e : s = F h
  · rw [eqvHit _ _ e,eqvHit _ _ e]
    rcases casesZS i with rfl|⟨j,rfl⟩
    · rw [condZ,condZ,point,onPair,point]
    · rw [condS,condS]
  · rw [eqvMiss _ _ e,eqvMiss _ _ e]

def chLookupN (l e : M) :=
  let s := F e
  let i := F (G e)
  let u := G (G e)
  BoolCode.test (onPt u (lookup s i l)) (lookup s i (xs u l))

def seekChild (h e : M) := pairN (F e) (pairN (seek (F e) (F (G e)) h) (G (G e)))

theorem chLookup (u s i l : M) : onPt u (lookup s i l) = lookup s i (xs u l) := by
  have k := byList (fun l e =>
      onPt (G (G e)) (lookup (F e) (F (G e)) l) =
        lookup (F e) (F (G e)) (xs (G (G e)) l))
    ⟨chLookupN (F sym) (G sym),
      by intro v;simp only [chLookupN,xs,omega_quote,BoolCode.test_iff]⟩
    seekChild ⟨seekChild (head (F sym)) (G sym),by intro v;simp only [seekChild,omega_quote]⟩
    (by intro e;rw [xsNil,lookupNil,point,onPair,chNumber]) (by
      intro h l e ih
      simp only [seekChild,fstPair,sndPair] at ih
      rw [xsCons,lookupCons,lookupCons,chFound,chOlder,ih]
      simp only [seek,onAge]) l (pairN s (pairN i u))
  simpa only [fstPair,sndPair] using k

#print axioms lookupGood
#print axioms lookupCons
#print axioms chLookup
end Aperture.PRA.Finite.View
