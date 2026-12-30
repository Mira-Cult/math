import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.PortEnv
import OriginalSeedRecoder.Transport.SourceGood

/-! Identity, conjunction and quantification, with their exact proof packets and height assumptions. The two parts of conjunction share the same shifted context. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
open View (arr neg double quant conj wkArr wkNeg vWk vNeg vBot vArr)
namespace Pairing
variable {B : Backend} {v d D g a b x y p q s : M}

def idCert (a : M) := lamAt a (PA.last (wk a))
def need (a b : M) := arr a (neg b)
def fork (g a b : M) := PA.plus g (need a b)
def bothN (p q : M) := bindN (feedN (feedN (varN Z) p) q)
def bothCert (a b x y : M) :=
  lamAt (need a b) (appAt (appAt (PA.last (wk (need a b))) x) y)
def quantCert (s x : M) :=
  cond s (introA (View.numeral (variableN Z)) x) (introU x)

theorem identT (ok : Clean g) (u : valid a) (k : height (arr a a) ≤ₚ d) :
    Proves B v d D g (idCert a) ident (arr a a) :=
  Proves.lam (a:=a) (b:=a) (PA.newest _ _) ok.1 u u k

theorem forkClean (ok : Clean g) (u : Good a) (w : Good b) :
    Clean (fork g a b) := ok.next (u.arr w.neg).weaker

theorem bothT (ok : Clean g) (u : Good a) (w : Good b) (k : height (conj a b) ≤ₚ d)
    (h : Proves B v d (consN O D) (fork g a b) x p (wk a))
    (r : Proves B v d (consN O D) (fork g a b) y q (wk b)) :
    Proves B v d D g (bothCert a b x y) (bothN p q) (conj a b) := by
  refine Proves.lam (a:=need a b) (b:=bot) ?_ ok.1 (u.arr w.neg).validity vBot k
  rw [PA.wkBot]
  have m : Proves B v d (consN O D) (fork g a b) (PA.last (wk (need a b))) (varN Z)
      (arr (wk a) (neg (wk b))) := by
    rw [←wkNeg,←wkArr];exact PA.newest _ _
  exact (m.app h u.weaker.1 w.weaker.neg.1).app r w.weaker.1 PA.normalBot

theorem abstractB (ok : Clean g) (u : valid a) (k : height (quant s a) ≤ₚ d)
    (h : Proves B v d (ghostB s D) (ctxB s g) x p a) :
    Proves B v d D g (quantCert s x) (bindN p) (quant s a) := by
  rcases Checker.peel s with rfl|⟨r,rfl⟩
  · rw [ghostB,condZ,ctxB,condZ] at h
    rw [quantCert,condZ];exact PA.nIntro ok.1 u k h
  · rw [ghostB,condS,ctxB,condS] at h
    rw [View.quantSucc] at k
    rw [quantCert,condS,View.quantSucc];exact h.bindU ok u k

@[omega_quote] theorem qIdCert (a : PR 1) (u : M) :
    at1 (idCert a) u = idCert (at1 a u) := by simp only [idCert,omega_quote]
@[omega_quote] theorem qNeed (a b : PR 1) (u : M) :
    at1 (need a b) u = need (at1 a u) (at1 b u) := by simp only [need,omega_quote]
@[omega_quote] theorem qFork (g a b : PR 1) (u : M) :
    at1 (fork g a b) u = fork (at1 g u) (at1 a u) (at1 b u) := by simp only [fork,omega_quote]
@[omega_quote] theorem qBothN (p q : PR 1) (u : M) :
    at1 (bothN p q) u = bothN (at1 p u) (at1 q u) := by simp only [bothN,omega_quote]
declare_model_quote qBothCert for bothCert [a, b, x, y]
@[omega_quote] theorem qQuantCert (s x : PR 1) (u : M) :
    at1 (quantCert s x) u = quantCert (at1 s u) (at1 x u) := by simp only [quantCert,omega_quote]

#print axioms bothT
#print axioms abstractB
end Pairing
end Aperture.PRA.Finite.Expr.Plain
