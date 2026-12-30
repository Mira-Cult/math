import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceStableLeaf

/-! Certificate manufacture is a numerical right-spine fold, not
    metatheoretic recursion on an external syntax tree. The two
    recursive cases are implication (two weakenings) and universal
    quantification (one weakening and one fresh typed point). -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
open View
namespace Stable
open PA (plus plusNeat prev previous last newest abstractNeg wkBot normalBot nIntro moreN numN)
variable {M : Type} [Ops M] [Model M]
variable {B : Backend} {v d D s h e g a b x y p q u w t : M}


def rightScope (t s e : M) :=
  eqv t (lit 4) (wkScope (wkScope e)) (View.enter (wkScope e) s)

def pairCert (t a b c : M) :=
  eqv t (lit 4) (arrCert a b c) (eqv t (lit 5)
     (negCert (arr a (neg b))) (anCert (neg a) (neg b)))

def binderCert (t s b c : M) :=
  eqv t (lit 7) (qCert s b c) (negCert (quant s (neg b)))

def assemble (t a e c : M) :=
  Exec.less t (lit 3)
    (atomCert t (F a) (tm e (F (G a))) (tm e (G (G a))))
    (eqv t (lit 3) (negCert (interp e a))
      (Exec.less t (lit 7) (pairCert t (interp e (F a)) (interp e (G a)) c)
        (binderCert t (F a) (interp (View.enter e (F a)) (G a)) c)))

def stepArg (x e : M) := pairN (G (G x)) (rightScope (F x) (F (G x)) e)
def cost (x : M) := cond (F x) Z x

declare_model_quote qrightScope for rightScope [a, b, c] at z
declare_model_quote qpairCert for pairCert [a, b, c, d] at z
declare_model_quote qbinderCert for binderCert [a, b, c, d] at z
declare_model_quote qassemble for assemble [a, b, c, d] at z
declare_model_quote qstepArg for stepArg [a, b] at z
declare_model_quote qcost for cost [a] at z


def reading : Fold where
  rank := cost (F sym)
  left := stepArg (F sym) (G sym)
  right := Z
  base := botCert
  combine := assemble (F (F (F sym))) (G (F (F sym))) (G (F sym)) (F (G sym))

def cert (e x : M) := at1 reading.term (pairN x e)

@[omega_quote] theorem qCertFold (a b : PR 1) (z : M) :
    at1 (cert a b) z = cert (at1 a z) (at1 b z) := by simp only [cert,omega_quote]

theorem nonzeroCost (c : cost x ≠ Z) : F x ≠ Z := by
  intro h; apply c;rw [cost,h,condZ]

theorem rightLess (h : F x ≠ Z) : G (G x) <ₚ x := by
  have m : O ≤ₚ F x := by rw [←pos h];exact leSucc (leZ _)
  exact leTrans (leSucc (fieldR _)) (strictData m)

theorem below (x : M) : cost x ≤ₚ x := by
  rw [cost]
  rcases casesZS (F x) with a|⟨i,a⟩
  · rw [a,condZ];exact leZ _
  · rw [a,condS];exact leR _

theorem measured : reading.Good M := by
  intro w m
  simp only [Fold.weight,reading,omega_quote] at m ⊢
  have h := nonzeroCost m
  have l := rightLess h
  have t : cost (F w) = F w := condNZ h _ _
  simp only [stepArg,fstPair,fstZ,t]
  exact ⟨leTrans (leSucc (below _)) l,leTrans (leSucc (leTrans (below _) (leZ _))) l⟩

theorem compute (e t a : M) :
    cert e (pairN t a) = assemble t a e (cert (rightScope t (F a) e) (G a)) := by
  by_cases h : t = Z
  · subst t
    rw [cert,Fold.leaf _ (by simp only [Fold.weight,reading,omega_quote,fstPair,cost,condZ])]
    simp only [reading,omega_quote,assemble,Exec.small (show (Z:M) <ₚ lit 3 from
      Exec.ltLit (show 0 < 3 by decide)),atomCert,condZ]
  have n : pairN t a ≠ Z := by
    intro m; apply h; rw [← fstPair t a,m,fstZ]
  have z : reading.weight (pairN (pairN t a) e) ≠ Z := by
    simp only [Fold.weight,reading,omega_quote,fstPair,cost,condNZ h];exact n
  rw [cert,Fold.node _ measured z]
  simp only [Binary.merge,reading,omega_quote,stepArg,fstPair,sndPair,cert]

#print axioms measured
#print axioms compute
end Stable
end Aperture.PRA.Finite.Expr.Plain
