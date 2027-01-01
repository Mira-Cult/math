import OrdinalAnalysisAdaptersPAClockReflection436.ModelFoldArithmetic
/-! Literal PR moduli and pair-inverse rows, with QF induction composing
their finite product inverse modulo the next beta modulus. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace Aperture.PRA.Packed
open Aperture.PRA Aperture.Bridge Aperture.Code
open L2Logic.CodedOmega.Literal
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

local instance : Std.Associative (timesM : M→M→M) := ⟨mulMAssoc⟩
local instance : Std.Commutative (timesM : M→M→M) := ⟨mulMComm⟩

def betaModCode : PR 2 := inc (two timesPR (inc (.proj 0)) (.proj 1))

theorem betaModCodeExact (i c : M) :
    at2 betaModCode i c=indexMod (S i) c := by
  unfold at2 betaModCode
  rw [incE,twoE,incE,Equations.proj,Equations.proj,indexModSucc]
  rfl

def gapCode : PR 3 := sub (.proj 1) (.proj 0)
def inverseQuotientCode : PR 3 := two quotientProgram (.proj 2) gapCode
def pairInverseCode : PR 3 :=
  inc (two timesPR (two timesPR (inc (.proj 1)) (.proj 2))
    (two timesPR (two timesPR (inc (.proj 0)) inverseQuotientCode) (inc (.proj 1))))

theorem pairInverseCodeExact (k i c : M) :
    at3 pairInverseCode k i c=inverseValue (S k) (S i) c (quotM c (i⊖ₚk)) := by
  unfold at3 pairInverseCode inverseQuotientCode gapCode inverseValue
  repeat' first | rw [incE] | rw [twoE] | rw [subE] | rw [Equations.proj]
  change S (timesM (timesM (S i) c) (timesM (timesM (S k) (quotM c (i⊖ₚk))) (S i)))=_
  rw [show (O:M)=S Z from rfl,addSucc,addZero]

theorem pairInverseActual (k i c : M) (lt:k<ₚi)
    (h:remM c (i⊖ₚk)=Z) :
    ModEq (indexMod (S i) c)
      (timesM (indexMod (S k) c) (at3 pairInverseCode k i c)) O := by
  rw [pairInverseCodeExact]
  apply inverseCongruence (d:=i⊖ₚk)
  · have e:=invSub k i (leTrans (leStep _) lt)
    exact (congrArg S e.symm).trans (addSucc _ _).symm
  · rw [mulMComm]
    exact (quotientDivides _ _ h).symm

def prodModM (k c : M) := prodM betaModCode k (push c Fin.elim0)
def prodInverseM (k i c : M) := prodM pairInverseCode k (push i (push c Fin.elim0))

theorem prodModZero (c : M) : prodModM Z c=O := prodZero _ _
theorem prodInvZero (i c : M) : prodInverseM Z i c=O := prodZero _ _

theorem prodModSucc (k c : M) :
    prodModM (S k) c=timesM (prodModM k c) (indexMod (S k) c) := by
  unfold prodModM
  rw [prodSucc]
  change timesM (prodM betaModCode k (push c Fin.elim0)) (at2 betaModCode k c)=_
  rw [betaModCodeExact]

theorem prodInvSucc (k i c : M) :
    prodInverseM (S k) i c=timesM (prodInverseM k i c) (at3 pairInverseCode k i c) :=
  prodSucc _ _ _

theorem gapPositive {k i : M} (lt:k<ₚi) : i⊖ₚk≠Z := by
  rw [ltDiff lt]
  exact Equations.nz _
theorem gapBound {k i : M} (lt:k<ₚi) : i⊖ₚk≤ₚi := by
  have eq:=invSub k i (leTrans (leStep _) lt)
  have e:=leParts' k (i⊖ₚk)
  rwa [eq] at e

theorem prodModDivisible (k i c : M) (h:k<ₚi) :
    remM (prodModM i c) (indexMod (S k) c)=Z := by
  unfold prodModM
  refine prodMultiple (M:=M) betaModCode (push c Fin.elim0) i k _ (indexModNZ _ _) h ?_
  change remM (at2 betaModCode k c) (indexMod (S k) c)=Z
  rw [betaModCodeExact]
  simpa only [mulMOneLeft] using remMulZero O (indexMod (S k) c) (indexModNZ _ _)

theorem productInverse (i c : M)
    (common : ∀ d,d≠Z → d≤ₚi → remM c d=Z) :
    ModEq (indexMod (S i) c) (timesM (prodModM i c) (prodInverseM i i c)) O := by
  let m:=indexMod (S i) c
  have nz:m≠Z:=indexModNZ _ _
  have inv : ∀ k:M,k≤ₚi → ModEq m (timesM (prodModM k c) (prodInverseM k i c)) O := by
    refine Model.induction (fun k=>k≤ₚi → ModEq m (timesM (prodModM k c) (prodInverseM k i c)) O) ?_ ?_ ?_
    · apply QF.imp
      · unfold LEq; pra_matrix
      · unfold ModEq remM timesM
        apply QF.eq
        · apply Term.bin
          · apply Term.bin
            · exact termProd betaModCode (push c Fin.elim0)
            · exact termProd pairInverseCode (push i (push c Fin.elim0))
          · exact Term.par m
        · exact Term.par (remM O m)
    · intro _
      rw [prodModZero,prodInvZero,mulMOneLeft]
      rfl
    · intro k ih ki
      have prev:=ih (leTrans (leStep _) ki)
      have pair:=pairInverseActual k i c ki (common _ (gapPositive ki) (gapBound ki))
      have both:=modEqMulBoth nz prev pair
      rw [mulMOneLeft] at both
      rw [prodModSucc,prodInvSucc]
      have eq : timesM (timesM (prodModM k c) (indexMod (S k) c))
          (timesM (prodInverseM k i c) (at3 pairInverseCode k i c))=
        timesM (timesM (prodModM k c) (prodInverseM k i c))
          (timesM (indexMod (S k) c) (at3 pairInverseCode k i c)) := by ac_rfl
      rw [eq]
      exact both
  exact inv i (leR _)

#print axioms productInverse
end Aperture.PRA.Packed
