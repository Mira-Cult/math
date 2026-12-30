import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaChannels
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

/-! Logical constructors in the arithmetic coding. All exposed
binders introduce a de Bruijn index; only a universal at positive
sort also introduces a physical name. -/

def arr (a b : M) := arrow (wk a) (wk b)
def neg (a : M) := arr a bot
def double (a : M) := neg (neg a)
def conj (a b : M) := neg (arr a (neg b))
def disj (a b : M) := arr (neg a) (double b)
def equiv (a b : M) := conj (arr a b) (arr b a)
def atNum (p i : M) := tagged Z Z (args p i)
def numeral (i : M) :=
  uni (arr (arrow (atNum (variableN O) (variableN Z))
      (atNum (variableN O) (sn (variableN Z))))
    (arr (atNum (variableN Z) (number Z)) (atNum (variableN Z) (wk i))))
def quant (s a : M) := cond s (arrow (numeral (variableN Z)) a) (uni a)

def point (i t : M) := pairN i t
def fresh : M := point Z (variableN Z)
def more (s i : M) := cond s i (S i)
def over (s p : M) := point (more s (F p)) (wk (G p))
def atom (c f x : M) := tagged c (F f) (args (G f) x)
def qH (s h : M) := cond s (S (supN (lit 3) h)) (S h)

theorem quantZero (a : M) : quant Z a = arrow (numeral (variableN Z)) a := condZ ..
theorem quantSucc (s a : M) : quant (S s) a = uni a := condS ..
theorem moreZero (i : M) : more Z i = i := condZ ..
theorem moreSucc (s i : M) : more (S s) i = S i := condS ..

declare_model_quote qvariableN for variableN [a] at v

declare_model_quote qarr for arr [a, b] at v

declare_model_quote qneg for neg [a] at v

declare_model_quote qdouble for double [a] at v

declare_model_quote qconj for conj [a, b] at v

declare_model_quote qdisj for disj [a, b] at v

declare_model_quote qequiv for equiv [a, b] at v

declare_model_quote qatNum for atNum [a, b] at v

declare_model_quote qnumeral for numeral [a] at v

declare_model_quote qquant for quant [a, b] at v

declare_model_quote qpoint for point [a, b] at v

declare_model_quote qfresh for fresh [] at v

declare_model_quote qmore for more [a, b] at v

declare_model_quote qover for over [a, b] at v

declare_model_quote qatom for atom [a, b, c] at v

declare_model_quote qqH for qH [a, b] at v


#print axioms qquant
#print axioms qatom
end Aperture.PRA.Finite.View
