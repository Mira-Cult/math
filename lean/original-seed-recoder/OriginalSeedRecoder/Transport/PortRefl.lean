import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.PortPairs

/-! A reflexive higher-sort equality is a quantified conjunction of two identity arrows on the same membership type. The argument need not be normal. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
open View (arr neg double quant conj equiv mem fresh over equal eH mH eqSucc hMem hEquiv hArr vMem)
open Pairing
variable {B : Backend} {v d D g : M}

def apart (s x : M) := mem s fresh (over s x)
def reflSetCert (_g s x : M) :=
  let a := apart s x
  let b := arr a a
  quantCert s (bothCert b b (idCert (wk a)) (idCert (wk a)))

theorem apartGood (s x : M) : Good (apart s x) := by
  refine ⟨View.nMem s ?_ ?_,mMem ..⟩
  · rw [fresh,View.point,sndPair];exact PA.normalVar _
  · rw [over,View.point,sndPair];exact machine.normalShift ..

theorem heightEqvRefl {a : M} (h : valid a) :
    height (equiv a a) = S (S (S (S (height a)))) := by
  rw [hEquiv h h,View.supSame]

theorem reflSetT (ok : Clean g) (s x : M) (k : eH (S s) ≤ₚ d) :
    Proves B v d D g (reflSetCert g s x) (reflN (S s) (width g)) (equal (S s) x x) := by
  let a := apart s x
  have u : Good a := apartGood s x
  have z := (ok.enterB s)
  have h : height (equiv a a) ≤ₚ d := by
    rw [heightEqvRefl u.validity,show height a = mH s from hMem ..]
    rw [View.eHSucc] at k
    exact leTrans (leStep _) k
  have r : height (arr (wk a) (wk a)) ≤ₚ d := by
    rw [hArr u.weaker.validity u.weaker.validity,View.supSame,View.hWk u.validity]
    rw [heightEqvRefl u.validity] at h
    exact leTrans (leStep _) (leTrans (leStep _) (leTrans (leStep _) h))
  have p : height (equal (S s) x x) ≤ₚ d := by rw [View.hEqual];exact k
  rw [eqSucc] at p
  rw [reflN,condS,eqSucc]
  refine abstractB (a:=equiv a a) ok (u.equiv u).validity p ?_
  have y := u.arr u
  have b := forkClean z y y
  have i : Proves B v d (consN O (ghostB s D)) (Pairing.fork (ctxB s g) (arr a a) (arr a a))
      (idCert (wk a)) ident (wk (arr a a)) := by
    rw [View.wkArr];exact identT b u.weaker.validity r
  exact bothT z y y h i i

@[omega_quote] theorem qApart (s x : PR 1) (u : M) :
    at1 (apart s x) u = apart (at1 s u) (at1 x u) := by simp only [apart,omega_quote]
declare_model_quote qReflSetCert for reflSetCert [g, s, x]

#print axioms reflSetT
end Aperture.PRA.Finite.Expr.Plain
