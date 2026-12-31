import OriginalSeedRecoder.Transport.ReviewNumTransport
import OriginalSeedRecoder.Transport.ReviewCanonNum
import StockProvability.NumeralCode

/-! Nonstandard internal numeral codes: the concrete recursive
numeral encoder produces canonical, well-formed closed terms and is
unchanged by all numerical lift and substitution operations. These
are prerequisites for an internal computation-proof printer. -/
namespace StockProvability.Numerals
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Finite.Checker
open Aperture.PRA.Finite.Printer
open StockProvability.NumeralCode
variable {M : Type} [Ops M] [Model M]

def quote (n : M) : M := at1 numeralCode n

theorem quoteZero : quote (Z : M) = pairN O Z := by
  unfold quote at1 numeralCode
  rw [Equations.recZ,constE,litPair]
  rfl

theorem quoteSucc (n : M) : quote (S n) = pairN (lit 2) (quote n) := by
  unfold quote at1 numeralCode
  rw [Equations.recS,pairE,constE,Equations.proj]
  rfl

theorem quoteCanonical (n : M) : normN (quote n)=quote n := by
  refine Model.induction (fun i => normN (quote i)=quote i)
    (by unfold normN quote; pra_matrix) ?_ ?_ n
  · rw [quoteZero,show (O:M)=lit 1 from rfl,numShape (j:=1) (by decide)]
    rfl
  · intro i ih
    rw [quoteSucc,numShape (j:=2) (by decide)]
    exact congrArg (pairN (lit 2)) ih

theorem quoteWf (c n : M) (hc : Z <ₚ F c) : nWf c (quote n)≠Z := by
  refine Model.induction (fun i => nWf c (quote i)≠Z)
    (by unfold nWf numM result quadruple quote; pra_matrix) ?_ ?_ n
  · rw [quoteZero,wfZero]; exact hc
  · intro i ih
    rw [quoteSucc,wfSucc]; exact ih

theorem quoteLift (k n : M) : nLift k (quote n)=quote n := by
  refine Model.induction (fun i => nLift k (quote i)=quote i)
    (by unfold nLift numM result quadruple quote; pra_matrix) ?_ ?_ n
  · rw [quoteZero,liftZero]
  · intro i ih
    rw [quoteSucc,liftSucc,ih]

theorem quoteSub (k w n : M) : nSub k w (quote n)=quote n := by
  refine Model.induction (fun i => nSub k w (quote i)=quote i)
    (by unfold nSub numM result quadruple quote; pra_matrix) ?_ ?_ n
  · rw [quoteZero,subZeroN]
  · intro i ih
    rw [quoteSucc,subSucc,ih]

theorem termCanonical (n : M) : normT (pairN Z (quote n))=pairN Z (quote n) := by
  rw [normTermM,condZ,quoteCanonical]

theorem termWf (c n : M) (hc : Z <ₚ F c) :
    hasM c Z (pairN Z (quote n))≠Z :=
  (hasNum _ _ _).mpr ⟨quoteWf c n hc,rfl⟩

#print axioms quoteCanonical
#print axioms quoteWf
#print axioms quoteLift
#print axioms quoteSub
#print axioms termCanonical
#print axioms termWf
end StockProvability.Numerals
