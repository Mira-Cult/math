import FiniteRankMajorant
import DecoratedFiniteness
import ArithmeticCodingMathlib.PrimrecBridge
import NativeSelectedSemantics
set_option autoImplicit false
namespace OrdinalAnalysis.Continuation
open Ordinal
open Nat.Partrec (Code)
open ReturnTree

theorem decoratedRankLoss (D : DecoratedRank) (m : Code→Nat) (hm : Computable m)
    (hv : ∀ c,D.valid (m c))
    (hmajor : ∀ c,profile (haltRankTree c) (fun _=>0)≤D.value (m c)) :
    ∃ c,profile (haltRankTree c) (fun _=>0)=1 ∧ Ordinal.omega0≤D.value (m c) :=
  finiteMajorantObstruction m D.value (fun c=>D.finiteResult (hv c))
    (D.familyFiniteComp m hm hv) (fun c k=>D.finiteResultExact (hv c) k) hmajor

/-- One literal PR circuit takes an actual standard machine code index
and a bounded reply number. This is the numerical part of the rank-loss
reader, and the compiler below preserves its result as a numeral.
No whole-reader query count is asserted by this numeral theorem. -/
theorem firstSeenLiteral : ∃ p : Aperture.Bridge.PR 2,∀ c n,
    Aperture.Bridge.test p c n=firstSeen (Denumerable.ofNat Code c) n :=
  Aperture.ComputabilityBridge.literalPR₂ ((firstSeenPrim.comp ((Primrec.ofNat Code).comp Primrec.fst) Primrec.snd).to₂)

open NativeLongAsk NativeQuery.NativeTypedBuilders NativeQuery.NativeChurchBuilders
open NativeQuery.NativePrimitiveRecursion NativeQuery.NativeSelectedSemantics

def boundedCount (p : Aperture.Bridge.PR 2) (c n : Nat) : Tm 0 [] [] CN :=
  compilePR p (Fin.cases (numeral c) (Fin.cases (numeral n) Fin.elim0))
theorem boundedCountRep (p : Aperture.Bridge.PR 2) (c n : Nat)
    (h : ∀ a b,Aperture.Bridge.test p a b=firstSeen (Denumerable.ofNat Code a) b) :
    NumRep (firstSeen (Denumerable.ofNat Code c) n) (boundedCount p c n).term := by
  unfold boundedCount
  rw [←h]
  apply compilePRRep
  intro i
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>k.elim0) j) i
  · change NumRep c (numeral c : Tm 0 [] [] CN).term
    rw [numeralBuilderTerm]
    exact canonicalNumRep c
  · change NumRep n (numeral n : Tm 0 [] [] CN).term
    rw [numeralBuilderTerm]
    exact canonicalNumRep n

#print axioms decoratedRankLoss
#print axioms firstSeenLiteral
#print axioms boundedCountRep
end OrdinalAnalysis.Continuation
