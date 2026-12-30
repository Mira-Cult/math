import OriginalSeedRecoder.Transport.OmegaStamp
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Aperture.PRA.Finite.Printer (arrN blankN hitN boxN cardHeight maximumN maxLeft maxRight)
open Aperture.PRA.Finite.Expr.Plain (nativeB Wired hitWN)
local notation "printW" => Aperture.PRA.Finite.Printer.cardN
variable {v d w u z a b x y c i s t r f : M}
open Aperture.PRA.Finite.Expr.Plain (noWire dblWN andWN orWN bothWN quantWN memberWN equalWN)

open Aperture.PRA.Finite.Expr.Plain (basisN rootMN rootBN expandN specWireN unboxWireN markN)
open Aperture.Graded.PrimitiveDescent.Walk (grow)

open Checker (termSub termLift underM liftM substM pushM wfM)
open Exec (ltLit small large eqvE)
open Aperture.PRA.Finite.Printer (readN readLeaf readNeg readPair readQuant closeD shiftD)
open Aperture.Graded.PrimitiveDescent.Walk (marking chosen occ incAt)

open Rows (width)
variable {e p j : M}

open Exec (liftAt linkAt)
variable {h m k : M}

theorem laterAway (z i : M) : later z i ≠ z := by
  rcases leOrLt z i with a|a
  · rw [later,large a];exact Ne.symm (ltNe (leSucc a : z <ₚ S i))
  · rw [later,small a];exact ltNe a

theorem stampTerm (q : Checker.hasM c t x ≠ Z) (p s v e : M) :
    Stamp s (width p) t (tm (insX p s v e) x) := by
  obtain ⟨r,i,rfl⟩ : ∃ r i, x = pairN r i := ⟨_,_,(pair_decode _).symm⟩
  rcases casesZS r with rfl|⟨r,rfl⟩
  · obtain ⟨_,rfl⟩ := (Checker.hasNum ..).mp q
    exact stampZ ..
  obtain ⟨_,rfl⟩ := (Checker.hasSet ..).mp q
  rw [stampS]
  by_cases b : s = r
  · exact fun _ => b.symm
  · rw [tmSet,insX,preX,pushS,sndPair,sndPair,lookupInsert,postOther b,skipS,point,fstPair]
    exact fun h => (laterAway _ _ h).elim

theorem protectLeaf (h : t ≠ Z) (p : Stamp k z s x)
    (q : Stamp k z (Checker.slotType t s) y) : Protected k z (leaf t s x y) := by
  rw [Checker.slotType] at q
  rw [leaf,condNZ h]
  by_cases e : t = O
  · rw [eqvHit _ _ e] at q
    rw [eqvHit _ _ e];exact protectEqual p q
  · rw [eqvMiss _ _ e] at q
    rw [eqvMiss _ _ e];exact protectMem p q

theorem protectConn (p : Protected k z x) (q : Protected k z y) (t : M) :
    Protected k z (connective t x y) := by
  rw [connective]
  by_cases e : t = lit 4
  · rw [eqvHit _ _ e];exact p.arr q
  rw [eqvMiss _ _ e]
  by_cases f : t = lit 5
  · rw [eqvHit _ _ f];exact p.conj q
  · rw [eqvMiss _ _ f];exact p.disj q

theorem protectQuant (p : Protected k (more s z) x) (t : M) :
    Protected k z (quantify t s x) := by
  rw [quantify]
  by_cases f : t = lit 7
  · rw [eqvHit _ _ f];exact p.quant
  · rw [eqvMiss _ _ f];exact p.neg.quant.neg

def protectCheck (a k : M) :=
  let s := F k
  let p := F (G k)
  let v := F (G (G k))
  let e := G (G (G k))
  protectedN s (width p) (interp (insX p s v e) a)

theorem supportAll (s p v e : M) (h : wfM c a ≠ Z) :
    Protected s (width p) (interp (insX p s v e) a) := by
  have q := byChange
    (fun x k => wfM (F k) x ≠ Z → Protected (F (G k)) (width (F (G (G k))))
      (interp (insX (F (G (G k))) (F (G k)) (F (G (G (G k)))) (G (G (G (G k))))) x))
    ((Checker.wfTest Num.arg.snd.fst Num.arg.fst).imp
      ⟨protectCheck (F sym) (G (G sym)),by
        intro u;simp only [protectCheck,omega_quote,Protected]⟩)
    slopeShift ((Checker.pushTerm Num.arg.snd.fst Num.arg.fst.snd.fst).pairCode
      ⟨slopeTail (F (G (F sym))) (G (G sym)),by intro u;simp only [slopeTail,omega_quote]⟩)
    (by intro d k _
        simp only [interpLeaf (t:=Z) (ltLit (show 0 < 3 by decide)),leaf,condZ]
        exact Protected.rigid _)
    (by intro t u x y k m n w
        rw [Checker.wfPairM m n] at w
        simp only [interpLeaf m,fstPair,sndPair]
        exact protectLeaf n (stampTerm w.1.2 _ _ _ _) (stampTerm w.2 _ _ _ _))
    (by intro d k ih w
        rw [Checker.wfNeg] at w
        rw [interpNeg];exact (ih w).neg)
    (by intro t x y k lo hi l r w
        rw [Checker.wfBinary lo hi] at w
        simp only [interpPair lo hi,fstPair,sndPair]
        exact protectConn (l w.1) (r w.2) _)
    (by intro t u x k m ih w
        rw [Checker.wfQuant m] at w
        have z := ih (by rw [slopeShift,fstPair];exact w.2)
        simp only [slopeShift,slopeTail,fstPair,sndPair,widthSetP] at z
        simp only [interpQuant m,fstPair,sndPair,enterXIns]
        exact protectQuant z t)
    a (pairN c (pairN s (pairN p (pairN v e))))
  simp only [fstPair,sndPair] at q
  exact q h

theorem support (s v e : M) (h : wfM c a ≠ Z) :
    Protected s Z (interp (push e (S s) v) a) := by
  simpa only [insXNil,Rows.widthNil] using supportAll s Z v e h

#print axioms support
#print axioms stampTerm
end Aperture.PRA.Finite.View
