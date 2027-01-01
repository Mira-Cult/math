import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.GeneralIndexPresentation
import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.NormalizedIndex
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLongAsk.OrderSemantic.OrbitPosition
open ClassicalBuchholz.GeneralNumeric
open Aperture.Bridge Aperture.Code Aperture.Batch

def IsBit (n : Nat) : Prop := n=0∨n=1
structure IndexViewBits {I : Index} (P : PRIndexPresentation I) : Prop where
  mask : ∀ a,IsBit (unary P.valid a)
  cmp : ∀ a b,IsBit (test P.cmp a b)

theorem validProgramExact {I : Index} (P : PRIndexPresentation I) (h : IndexViewBits P) (n : Nat) :
    unary P.valid n= (if I.valid n then 1 else 0) := by
  split
  · rename_i hn;exact (P.validExact n).mpr hn
  · rename_i hn;exact (h.mask n).resolve_right (fun q=>hn ((P.validExact n).mp q))

theorem cmpProgramExact {I : Index} (P : PRIndexPresentation I) (h : IndexViewBits P) (a b : Nat)
    (ha : I.valid a=true) (hb : I.valid b=true) : test P.cmp a b= (if I.before a b then 1 else 0) := by
  split
  · rename_i hlt;exact (P.compareExact a b ha hb).mpr hlt
  · rename_i hlt;exact (h.cmp a b).resolve_right (fun q=>hlt ((P.compareExact a b ha hb).mp q))

theorem padIsBit (p : PR 2) (v : PR 1) (h : ∀ a b,IsBit (test p a b)) : ∀ a b,IsBit (test (pad p v) a b) := by
  intro a b
  rw [padEval]
  repeat' first | split | exact h _ _ | exact Or.inl rfl | exact Or.inr rfl

theorem omegaIndexBits : IndexViewBits omegaPresentation := by
  constructor
  · intro a;change IsBit (unary omegaValid a);rw [omegaValidEval];repeat' first | split | exact Or.inl rfl | exact Or.inr rfl
  · change ∀ a b,IsBit (test (pad omegaRawCmp omegaValid) a b)
    apply padIsBit
    intro a b;rw [omegaRawCmpEval];repeat' first | split | exact Or.inl rfl | exact Or.inr rfl

theorem prependTopRawCmpEval (cmp : PR 2) (a b : Nat) :
    test (prependTopRawCmp cmp) a b=test (prependRawCmp cmp) (unary prependSwap a) (unary prependSwap b) := by
  unfold test prependTopRawCmp
  simp only [runTwo,runOne]
  rfl

theorem prependIndexBits {I : Index} (e : Encoding I) (P : PRIndexPresentation I) (h : IndexViewBits P) :
    IndexViewBits (prependNormalizedPresentation e P) := by
  constructor
  · intro a;change IsBit (unary (prependTopValid P.valid I.bottom) a)
    rw [prependTopValidEval,prependValidEval]
    repeat' first | split | exact h.mask _ | exact Or.inl rfl | exact Or.inr rfl
  · change ∀ a b,IsBit (test (pad (prependTopRawCmp P.cmp) (prependTopValid P.valid I.bottom)) a b)
    apply padIsBit
    intro a b;rw [prependTopRawCmpEval,prependRawCmpEval]
    repeat' first | split | exact h.cmp _ _ | exact Or.inl rfl | exact Or.inr rfl

theorem collapseIndexBits {I : Index} (e : Encoding I) (P : PRIndexPresentation I) : IndexViewBits (collapsePresentation e P) := by
  constructor
  · intro a;change IsBit (unary (collapsedValid P.cmp P.valid I.bottom) a)
    rw [collapsedValidEval]
    split
    · exact Or.inr rfl
    · split
      · rw [rawCountableEval];repeat' first | split | exact Or.inl rfl | exact Or.inr rfl
      · exact Or.inl rfl
  · change ∀ a b,IsBit (test (pad (collapsedRawCmp P.cmp) (collapsedValid P.cmp P.valid I.bottom)) a b)
    apply padIsBit
    intro a b;rw [collapsedRawCmpEval]
    split
    · exact Or.inl rfl
    · split
      · exact Or.inr rfl
      · rw [comparePRExact];split <;> first | exact Or.inl rfl | exact Or.inr rfl

#print axioms omegaIndexBits
#print axioms prependIndexBits
#print axioms collapseIndexBits
end NativeLongAsk.IterativeCollapseTerms
