import StockProvability.CanonicalInstantiation
import StockProvability.RawUniversal

/-! Fully checked raw universal instantiation at an arbitrary
internal numeral: both syntactic canonicality and scope are
derived from the original source all-formula, not supplied for the
result. -/
namespace StockProvability.InternalInstantiation
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Finite.Checker Aperture.PRA.Finite.Printer
open StockProvability.Numerals StockProvability.CanonicalInstantiation
open StockProvability.RawProofTools
variable {M : Type} [Ops M] [Model M]

theorem allCanonical {a : M} (ha : normF (bin 7 Z a)=bin 7 Z a) : normF a=a := by
  unfold bin at ha
  rw [formShape (j:=7) (by decide)] at ha
  simpa only [FormData,fstPair,sndPair,Aperture.PRA.Finite.Checker.pairEq,true_and] using ha

theorem allWf {c a : M} (h : wfM c (bin 7 Z a)≠Z) :
    Z <ₚ F c ∧ wfM (pushM c Z) a≠Z := by
  unfold bin at h
  exact (wfQuant (leR _) _ _ _).mp h

def forallNum {c a : M} (n : M) (hc : ContextOK c)
    (can : normF (bin 7 Z a)=bin 7 Z a) (wf : wfM c (bin 7 Z a)≠Z)
    (p : Checked c Z (single (bin 7 Z a))) :
    Checked c Z (single (substM Z Z (pairN Z (quote n)) a)) :=
  instNum n hc (allWf wf).1 (allCanonical can) (allWf wf).2 can wf
    (normSubForm a Z n (allCanonical can)) p

#print axioms forallNum
end StockProvability.InternalInstantiation
