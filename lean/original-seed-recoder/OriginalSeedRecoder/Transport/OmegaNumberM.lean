import OriginalSeedRecoder.Transport.OmegaScope
import OriginalSeedRecoder.Transport.ReviewTerm
import OriginalSeedRecoder.Transport.ReviewFormInd
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Rows
open Aperture.Graded.PrimitiveDescent
open Aperture.Graded.PrimitiveDescent.Walk (Diagram)
open Exec (ltLit small large)
open Aperture.PRA.Finite.Printer (result readN quadruple)

/-- Out-of-range variables denote the literal 0, rather than Z
(which is not necessarily the code of a normal expression). -/
def nth (g i : M) := less i (width g) (slot i g) (number Z)
def mix (t x y : M) := eqv t (lit 3) (sum x y) (times x y)
def numberFold : DescentReview.Q.NumFold where
  atom := cond (F (F sym)) (nth (F (G sym)) (G (F sym))) (number Z)
  close := eqv (F sym) (lit 2) (sn (G (G sym))) (mix (F sym) (F (G sym)) (G (G sym)))
def num (e a : M) := Checker.numM numberFold e a

@[omega_quote] theorem qnth (a b : PR 1) (u : M) :
    at1 (nth a b) u = nth (at1 a u) (at1 b u) := by simp only [nth,omega_quote]
@[omega_quote] theorem qmix (a b c : PR 1) (u : M) :
    at1 (mix a b c) u = mix (at1 a u) (at1 b u) (at1 c u) := by simp only [mix,omega_quote]
@[omega_quote] theorem qnumM (f : DescentReview.Q.NumFold) (a b : PR 1) (u : M) :
    at1 (Checker.numM f a b) u = Checker.numM f (at1 a u) (at1 b u) := by
  simp only [Checker.numM,result,quadruple,omega_quote]
@[omega_quote] theorem qnum (a b : PR 1) (u : M) :
    at1 (num a b) u = num (at1 a u) (at1 b u) := by simp only [num,omega_quote]

theorem numVar (e i : M) : num e (pairN Z i) = nth (F e) i := by
  rw [num,Checker.nAtom _ (t:=Z) (ltLit (show 0 < 2 by decide))]
  simp only [numberFold,omega_quote,fstPair,sndPair,condZ]
theorem numZero (e i : M) : num e (pairN O i) = number Z := by
  rw [num,Checker.nAtom _ (t:=O) (ltLit (show 1 < 2 by decide))]
  simp only [numberFold,omega_quote,fstPair,sndPair,O,condS]
theorem numSucc (e a : M) : num e (pairN (lit 2) a) = sn (num e a) := by
  rw [num,Checker.nSucc]
  simp only [Checker.nClose,numberFold,omega_quote,fstPair,sndPair,eqvHit _ _ rfl,num]
theorem numPair {t : M} (h : lit 2 <ₚ t) (e d : M) :
    num e (pairN t d) = mix t (num e (F d)) (num e (G d)) := by
  rw [num,Checker.nPair _ h]
  simp only [Checker.nClose,numberFold,omega_quote,fstPair,sndPair,eqvMiss _ _ (ltNe h).symm,num]

theorem byNum (p : M → M → Prop)
    (test : Test fun u => p (F u) (G u))
    (var : ∀ i a, p (pairN Z i) a)
    (zero : ∀ i a, p (pairN O i) a)
    (succ : ∀ d a, p d a → p (pairN (lit 2) d) a)
    (binary : ∀ t d a, lit 2 <ₚ t → p (F d) a → p (G d) a → p (pairN t d) a)
    (x a : M) : p x a := by
  let d := (Num.arg (M:=M)).fst.snd
  let n := d.pairCode Num.arg.snd
  let l := d.fst.pairCode Num.arg.snd
  let r := d.snd.pairCode Num.arg.snd
  have all : ∀ v : M, at1 test.code v = O := by
    apply treeInduction (F sym) _ [n.code,l.code,r.code]
    intro v ih
    rw [test.eval]
    have fE (k : M) : at1 (F sym) k = F k := by simp only [omega_quote]
    have child {f g : M → M} (t : Num fun u => pairN (f u) (g u))
        (hit : t.code ∈ [n.code,l.code,r.code]) (lt : f v <ₚ F v) : p (f v) (g v) := by
      have h := ih _ hit
      rw [t.eval,fE,fstPair,fE,test.eval,fstPair,sndPair] at h
      exact h lt
    obtain ⟨t,u,e⟩ : ∃ t u, F v = pairN t u := ⟨_,_,(pair_decode _).symm⟩
    rw [e]
    rcases casesZS t with rfl|⟨k,rfl⟩
    · exact var _ _
    rcases casesZS k with rfl|⟨k,rfl⟩
    · exact zero _ _
    have z : u <ₚ pairN (S (S k)) u := by
      have h := Printer.strictData (x:=pairN (S (S k)) u) (by rw [fstPair];exact leSucc (leZ _))
      rw [sndPair] at h;exact h
    rcases casesZS k with rfl|⟨k,rfl⟩
    · have q := child n (by simp) (by rw [e,sndPair];exact z)
      rw [e,sndPair] at q;exact succ _ _ q
    · have w := child l (by simp) (by rw [e,sndPair];exact leTrans (leSucc (Printer.fieldL _)) z)
      have j := child r (by simp) (by rw [e,sndPair];exact leTrans (leSucc (Printer.fieldR _)) z)
      rw [e,sndPair] at w j
      exact binary _ _ _ (leSucc (leSucc (leSucc (leZ _)))) w j
  have out := (test.eval _).mp (all (pairN x a))
  rw [fstPair,sndPair] at out
  exact out

#print axioms numVar
#print axioms numPair
#print axioms byNum
end Aperture.PRA.Finite.View
