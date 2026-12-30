import OriginalSeedRecoder.Transport.OmegaPrefix
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Rows
open Aperture.Graded.PrimitiveDescent
open Aperture.Graded.PrimitiveDescent.Walk (Diagram)
open Exec (ltLit small large)
open Aperture.PRA.Finite.Printer (result readN quadruple)

/-- Substitution reads the inserted slot exactly once. This identity
also specifies variables beyond the represented numerical stack. -/
def readIx (k v g i : M) :=
  eqv i k v (less k i (nth g (P i)) (nth g i))
theorem readIxZero (v g : M) : readIx Z v g Z = v := eqvHit _ _ rfl
theorem readIxInc (i v g : M) : readIx Z v g (S i) = nth g i := by
  rw [readIx,eqvMiss _ _ (Equations.nz _),small (leSucc (leZ _)),predS]
theorem readIxTop (k v g x : M) : readIx (S k) v (consN x g) Z = x := by
  rw [readIx,eqvMiss _ _ (Equations.nz _).symm,large (leZ _),nthHere]
theorem readIxStep (k v g x i : M) : readIx (S k) v (consN x g) (S i) = readIx k v g i := by
  rw [readIx,readIx]
  rcases leOrLt i k with h|h
  · rcases ltOrEq h with a|rfl
    · rw [eqvMiss _ _ (ltNe (leSucc a : S i <ₚ S k)),eqvMiss _ _ (ltNe a),
        large (leSucc h),large h,nthThere]
    · rw [eqvHit _ _ rfl,eqvHit _ _ rfl]
  · rw [eqvMiss _ _ (ltNe (leSucc h : S k <ₚ S i)).symm,eqvMiss _ _ (ltNe h).symm,
      small (leSucc h),small h,predS]
    have b : i ≠ Z := by intro j;rw [j] at h;exact noSuccZ _ h
    rw [←pos b,nthThere,predS]

def insertN (p v g i : M) :=
  BoolCode.test (nth (cat p (consN v g)) i) (readIx (width p) v (cat p g) i)
theorem nthInsert (p v g i : M) :
    nth (cat p (consN v g)) i = readIx (width p) v (cat p g) i := by
  have k := byList (fun p e =>
      nth (cat p (consN (F e) (F (G e)))) (G (G e)) =
        readIx (width p) (F e) (cat p (F (G e))) (G (G e)))
    ⟨insertN (F sym) (F (G sym)) (F (G (G sym))) (G (G (G sym))),
      by intro u;simp only [insertN,readIx,omega_quote,BoolCode.test_iff]⟩
    (fun _ e => pairN (F e) (pairN (F (G e)) (P (G (G e))))) (by cert_matrix)
    (by intro e
        rw [catNil,catNil,widthNil]
        rcases casesZS (G (G e)) with h|⟨j,h⟩
        · rw [h,nthHere,readIxZero]
        · rw [h,nthThere,readIxInc])
    (by intro x p e h
        simp only [fstPair,sndPair] at h
        rw [catCons,catCons,widthCons]
        rcases casesZS (G (G e)) with b|⟨j,b⟩
        · rw [b,nthHere,readIxTop]
        · rw [b,predS] at h;rw [b,nthThere,readIxStep,h]) p (pairN v (pairN g i))
  simpa only [fstPair,sndPair] using k

def pre (p e : M) := pairN (cat p (F e)) (G e)
def ins (p v e : M) := pre p (push e Z v)
theorem preNil (e : M) : pre Z e = e := by rw [pre,catNil,pair_decode]
theorem insNil (v e : M) : ins Z v e = push e Z v := preNil _
theorem preCons (x p e : M) : pre (consN x p) e = push (pre p e) Z x := by
  simp only [pre,pushZ,catCons,fstPair,sndPair]
theorem insCons (x p v e : M) : ins (consN x p) v e = push (ins p v e) Z x := preCons ..
@[omega_quote] theorem qpre (a b : PR 1) (u : M) :
    at1 (pre a b) u = pre (at1 a u) (at1 b u) := by simp only [pre,omega_quote]
@[omega_quote] theorem qins (a b c : PR 1) (u : M) :
    at1 (ins a b c) u = ins (at1 a u) (at1 b u) (at1 c u) := by simp only [ins,omega_quote]

theorem numInserted (p v e i : M) :
    num (ins p v e) (pairN Z i) = readIx (width p) v (F (pre p e)) i := by
  rw [numVar,ins,pre,pushZ,fstPair,fstPair,pre,fstPair,nthInsert]
theorem varLift (p v e i : M) :
    num (ins p v e) (Checker.nLift (width p) (pairN Z i)) = num (pre p e) (pairN Z i) := by
  rw [Checker.liftVar,numVar]
  rcases leOrLt (width p) i with h|h
  · rw [large h,numInserted,readIx,eqvMiss _ _ (ltNe (leSucc h : width p <ₚ S i)).symm,
      small (leSucc h),predS]
  · rw [small h,numInserted,readIx,eqvMiss _ _ (ltNe h),large (leTrans (leStep _) h)]

theorem varSub (p e w i : M) :
    num (pre p e) (Checker.nSub (width p) w (pairN Z i)) =
      num (ins p (num (pre p e) w) e) (pairN Z i) := by
  rw [Checker.subVar,numInserted,readIx]
  by_cases k : i = width p
  · rw [eqvHit _ _ k,eqvHit _ _ k]
  rw [eqvMiss _ _ k,eqvMiss _ _ k]
  rcases leOrLt i (width p) with h|h
  · rw [large h,large h,numVar]
  · rw [small h,small h,numVar]

#print axioms nthInsert
#print axioms varLift
#print axioms varSub
end Aperture.PRA.Finite.View
