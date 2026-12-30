import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaLogicHeight
import OriginalSeedRecoder.Transport.OmegaLogicLaws
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

/-! Rank is the *source sort*, not an external recursion on a Lean
natural. Even when the sort is nonstandard the two children are calls
of the same PR symbol at its predecessor. -/

def mH (s : M) := S (S (prodN (lit 7) s))
def eH (s : M) := cond s (lit 2) (prodN (lit 7) s)

def argL (t x : M) := pairN fresh (over t (over (S t) x))
def argR (t : M) := pairN fresh (over t fresh)
def mer (t f a b : M) := uni (arr (quant t (equiv a b))
    (double (atom (S t) (over (S t) f) (variableN Z))))
def atm (x f : M) := double (atom Z f (G x))

def memFold : Fold where
  rank := F sym
  base := atm (F (G sym)) (G (G sym))
  left := pairN (P (F sym)) (argL (P (F sym)) (F (G sym)))
  right := pairN (P (F sym)) (argR (P (F sym)))
  combine := mer (P (F (F sym))) (G (G (F sym))) (F (G sym)) (G (G sym))

def mem (s x f : M) := at1 memFold.term (pairN s (pairN x f))
def equal (s x y : M) := cond s (double (eqt (G x) (G y)))
  (quant (P s) (equiv (mem (P s) fresh (over (P s) x)) (mem (P s) fresh (over (P s) y))))

@[omega_quote] theorem qmH (a : PR 1) (u : M) :
    at1 (mH a) u = mH (at1 a u) := by simp only [mH,prodN,omega_quote]
@[omega_quote] theorem qeH (a : PR 1) (u : M) :
    at1 (eH a) u = eH (at1 a u) := by simp only [eH,prodN,omega_quote]
declare_model_quote qmem for mem [a, b, c]
declare_model_quote qequal for equal [a, b, c] unfolding [equal, eqt, op]

theorem memGood : memFold.Good M := by
  intro u h
  simp only [Fold.weight,memFold,omega_quote] at h
  simp only [Fold.weight,memFold,argL,argR,omega_quote,fstPair]
  have e : P (F u) <ₚ F u := by unfold LTh;rw [pos h];exact leR _
  exact ⟨e,e⟩

theorem memZero (x f : M) : mem Z x f = double (atom Z f (G x)) := by
  rw [mem,Fold.leaf _ (by simp only [Fold.weight,memFold,omega_quote,fstPair])]
  simp only [memFold,atm,omega_quote,fstPair,sndPair]

theorem eqZero (x y : M) : equal Z x y = double (eqt (G x) (G y)) := condZ ..
theorem eqSucc (t x y : M) : equal (S t) x y =
    quant t (equiv (mem t fresh (over t x)) (mem t fresh (over t y))) := by
  rw [equal,condS,predS]

theorem memSucc (t x f : M) : mem (S t) x f =
    uni (arr (equal (S t) (over (S t) x) fresh)
      (double (atom (S t) (over (S t) f) (variableN Z)))) := by
  rw [mem,Fold.node _ memGood (by simp only [Fold.weight,memFold,omega_quote,fstPair];exact Equations.nz _),
    eqSucc]
  simp only [Binary.merge,memFold,mer,argL,argR,omega_quote,fstPair,sndPair,predS,mem]

/-- A changing-parameter two-child induction for numeric sorts. -/
theorem bySort (p : M → M → Prop)
    (w : Test (fun u => p (F u) (G u)))
    (a b : M → M → M)
    (ac : Num (fun u => a (F u) (G u))) (bc : Num (fun u => b (F u) (G u)))
    (start : ∀ e, p Z e)
    (step : ∀ t e, p t (a t e) → p t (b t e) → p (S t) e)
    (s e : M) : p s e := by
  let fc := pairN (P (F sym)) (at1 ac.code (pairN (P (F sym)) (G sym)))
  let gc := pairN (P (F sym)) (at1 bc.code (pairN (P (F sym)) (G sym)))
  have T : ∀ u : M, at1 w.code u = O := by
    apply treeInduction (F sym) w.code [fc,gc]
    intro u ih
    have l := ih fc (by simp)
    have r := ih gc (by simp)
    rw [w.eval]
    have eq (k : M) : at1 (F sym) k = F k := by simp only [omega_quote]
    have lf : at1 fc u = pairN (P (F u)) (a (P (F u)) (G u)) := by
      simp only [fc,omega_quote,ac.eval,fstPair,sndPair]
    have rg : at1 gc u = pairN (P (F u)) (b (P (F u)) (G u)) := by
      simp only [gc,omega_quote,bc.eval,fstPair,sndPair]
    rw [lf,eq,eq,w.eval,fstPair,sndPair] at l
    rw [rg,eq,eq,w.eval,fstPair,sndPair] at r
    rcases casesZS (F u) with h|⟨j,h⟩
    · rw [h];exact start _
    · rw [h,predS] at l r
      rw [h];exact step _ _ (l (leR _)) (r (leR _))
  have j := (w.eval _).mp (T (pairN s e))
  simpa only [fstPair,sndPair] using j

#print axioms memGood
#print axioms memSucc
#print axioms bySort
end Aperture.PRA.Finite.View
