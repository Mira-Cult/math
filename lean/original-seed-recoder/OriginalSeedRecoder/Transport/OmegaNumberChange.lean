import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaInsert
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Rows
open Aperture.Graded.PrimitiveDescent
open Aperture.Graded.PrimitiveDescent.Walk (Diagram)
open Exec (ltLit small large)
open Aperture.PRA.Finite.Printer (result readN quadruple)

open Checker (nLift nSub termLift termSub)
theorem sameNum {e b : M} (h : F e = F b) (a : M) : num e a = num b a := by
  have clear : ∀ x e : M, num e x = num (pairN (F e) Z) x := by
    intro x e
    refine byNum (fun a e => num e a = num (pairN (F e) Z) a)
      ⟨BoolCode.test (num (G sym) (F sym)) (num (pairN (F (G sym)) Z) (F sym)),
        by intro u;simp only [omega_quote,BoolCode.test_iff]⟩ ?_ ?_ ?_ ?_ x e
    · intro i m;rw [numVar,numVar,fstPair]
    · intro i m;rw [numZero,numZero]
    · intro i m k;rw [numSucc,numSucc,k]
    · intro t d m q k l;rw [numPair q,numPair q,k,l]
  rw [clear a e,clear a b,h]

@[omega_quote] theorem qnLift (a b : PR 1) (u : M) :
    at1 (nLift a b) u = nLift (at1 a u) (at1 b u) := by simp only [nLift,omega_quote]
@[omega_quote] theorem qnSub (a b c : PR 1) (u : M) :
    at1 (nSub a b c) u = nSub (at1 a u) (at1 b u) (at1 c u) := by simp only [nSub,omega_quote]
declare_model_quote qtermSub for termSub [a, b, c, d]

def numChangeN (p v e w a : M) := BoolCode.both
  (BoolCode.test (num (ins p v e) (nLift (width p) a)) (num (pre p e) a))
  (BoolCode.test (num (pre p e) (nSub (width p) w a)) (num (ins p (num (pre p e) w) e) a))

theorem numChange (p v e w a : M) :
    num (ins p v e) (nLift (width p) a) = num (pre p e) a ∧
    num (pre p e) (nSub (width p) w a) = num (ins p (num (pre p e) w) e) a := by
  have h := byNum (fun a k =>
      let p := F k
      let v := F (G k)
      let e := F (G (G k))
      let w := G (G (G k))
      num (ins p v e) (nLift (width p) a) = num (pre p e) a ∧
      num (pre p e) (nSub (width p) w a) = num (ins p (num (pre p e) w) e) a)
    ⟨numChangeN (F (G sym)) (F (G (G sym))) (F (G (G (G sym)))) (G (G (G (G sym)))) (F sym),
      by intro u;simp only [numChangeN,omega_quote,BoolCode.both_iff,BoolCode.test_iff]⟩
    (by intro i k;exact ⟨varLift ..,varSub ..⟩)
    (by intro i k;simp only [Checker.liftZero,Checker.subZeroN,numZero,and_self])
    (by intro d k h;simp only [Checker.liftSucc,Checker.subSucc,numSucc,h.1,h.2,and_self])
    (by intro t d k h x y
        obtain ⟨a,b,rfl⟩ : ∃ a b, d = pairN a b := ⟨_,_,(pair_decode _).symm⟩
        simp only [fstPair,sndPair] at x y
        simp only [Checker.liftOp h,Checker.subOp h,numPair h,fstPair,sndPair,x.1,x.2,y.1,y.2,and_self])
    a (pairN p (pairN v (pairN e w)))
  simpa only [fstPair,sndPair] using h

theorem numLift (p v e a : M) :
    num (ins p v e) (nLift (width p) a) = num (pre p e) a := (numChange p v e Z a).1
theorem numSub (p e a w : M) :
    num (pre p e) (nSub (width p) w a) = num (ins p (num (pre p e) w) e) a :=
  (numChange p Z e w a).2

theorem tmLiftN (p v e a : M) :
    tm (ins p v e) (termLift Z (width p) a) = tm (pre p e) a := by
  obtain ⟨t,i,rfl⟩ : ∃ t i, a = pairN t i := ⟨_,_,(pair_decode _).symm⟩
  rcases casesZS t with rfl|⟨t,rfl⟩
  · simp only [termLift,fstPair,sndPair,condZ,tmNum,numLift]
  · simp only [termLift,fstPair,sndPair,condS,eqvMiss _ _ (Equations.nz _).symm,tmSet,ins,pre,pushZ]

theorem tmSubN (p e a w : M) :
    tm (pre p e) (termSub Z (width p) (pairN Z w) a) = tm (ins p (num (pre p e) w) e) a := by
  obtain ⟨t,i,rfl⟩ : ∃ t i, a = pairN t i := ⟨_,_,(pair_decode _).symm⟩
  rcases casesZS t with rfl|⟨t,rfl⟩
  · simp only [termSub,fstPair,sndPair,condZ,tmNum,numSub]
  · simp only [termSub,fstPair,sndPair,condS,eqvMiss _ _ (Equations.nz _).symm,tmSet,ins,pre,pushZ]

#print axioms sameNum
#print axioms numChange
#print axioms tmLiftN
#print axioms tmSubN
end Aperture.PRA.Finite.View
