import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCombinedHostGrammar
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders HenkinCollapseWellFounded HenkinCollapseInsertion
noncomputable section
variable {B : Base}
namespace Parameter
/-- Externally finite ordered sum of a roster (no separator between blocks). -/
def natBlocks (F : Nat→Parameter B) : Nat→Parameter B
  | 0=>F 0
  | n+1=>sum (natBlocks F n) (F (n+1))

def diagonalRow (d : Nat) (bound : d+2≤B.level) : Parameter B :=
  natBlocks (fun g=>PrefixSum.parameter
    (HenkinDecoratedWords.fixedParameter (min g d) (d-min g d) (by omega)) (empty B)) d

def masterBlocks (N : Nat) (bound : N+2≤B.level) : Parameter B :=
  natBlocks (fun d=>diagonalRow (min d N) (by omega)) N

def masterCut (N : Nat) (bound : N+2≤B.level) : Parameter B :=
  sum (omega B) (masterBlocks N bound)
end Parameter

namespace NumericInterpretation
namespace Codes
def natBlocks (F : Nat→Codes) : Nat→Codes
  | 0=>F 0
  | n+1=>sum (natBlocks F n) (F (n+1))
def diagonalRow (d : Nat) : Codes :=
  natBlocks (fun g=>prefixed (history (min g d) (d-min g d)) empty) d
def masterBlocks (N : Nat) : Codes := natBlocks (fun d=>diagonalRow (min d N)) N
def masterCut (N : Nat) : Codes := sum omega (masterBlocks N)
def combinedMaster (N : Nat) : Codes := prefixed U (masterCut N)
def masterComparator (N : Nat) : PR 2 := finalPR (rule (combinedMaster N))
def masterAdmission (N : Nat) : PR 1 := admissionPR (rule (combinedMaster N))
end Codes

def natBlocks {F : Nat→Parameter B} (C : ∀ n,NumericInterpretation (F n)) :
    ∀ n,NumericInterpretation (Parameter.natBlocks F n)
  | 0=>C 0
  | n+1=>sum (natBlocks C n) (C (n+1))

theorem natBlocksCodes {F : Nat→Parameter B} (C : ∀ n,NumericInterpretation (F n)) (n : Nat) :
    codes (natBlocks C n)=Codes.natBlocks (fun i=>codes (C i)) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>change codes (sum (natBlocks C n) (C (n+1)))=_
               rw [sumCodes,ih];rfl

def diagonalRow (d : Nat) (bound : d+2≤B.level) : NumericInterpretation (Parameter.diagonalRow d bound) :=
  natBlocks (fun g=>prefixSum (HenkinDecoratedWords.fixedNumeric (min g d) (d-min g d) (by omega)) (empty B)) d

def masterBlocks (N : Nat) (bound : N+2≤B.level) : NumericInterpretation (Parameter.masterBlocks N bound) :=
  natBlocks (fun d=>diagonalRow (min d N) (by omega)) N

def masterCut (N : Nat) (bound : N+2≤B.level) : NumericInterpretation (Parameter.masterCut N bound) :=
  sum (omega B) (masterBlocks N bound)

theorem diagonalRowCodes (d : Nat) (bound : d+2≤B.level) :
    codes (diagonalRow d bound)=Codes.diagonalRow d := by
  exact (natBlocksCodes (fun g=>prefixSum (HenkinDecoratedWords.fixedNumeric (min g d) (d-min g d) (B:=B) (by omega)) (empty B)) d).trans rfl

theorem masterBlocksCodes (N : Nat) (bound : N+2≤B.level) :
    codes (masterBlocks N bound)=Codes.masterBlocks N := by
  apply (natBlocksCodes (fun d=>diagonalRow (min d N) (B:=B) (by omega)) N).trans
  exact congrArg (fun f=>Codes.natBlocks f N) (funext (fun d=>diagonalRowCodes _ _))

theorem masterCutCodes (N : Nat) (bound : N+2≤B.level) :
    codes (masterCut N bound)=Codes.masterCut N := by
  change codes (sum (omega B) (masterBlocks N bound))=Codes.masterCut N
  rw [sumCodes,omegaCodes,masterBlocksCodes]
  rfl

def combinedMasterNumeric (T : ExposureTables B) (K : (boundSpec B).Scan) (E : (extSpec B).Scan)
    (N : Nat) (bound : N+2≤B.level) := prefixSum (Literal.uNumeric T K E) (masterCut N bound)

theorem combinedMasterCodes (T : ExposureTables B) (K : (boundSpec B).Scan) (E : (extSpec B).Scan)
    (N : Nat) (bound : N+2≤B.level) :
    codes (combinedMasterNumeric T K E N bound)=Codes.combinedMaster N := by
  unfold combinedMasterNumeric Codes.combinedMaster
  rw [prefixCodes,uCodes,masterCutCodes]

theorem combinedMasterNoBad (N : Nat) (bound : N+2≤B.level) :
    NoBad B (FiniteOrderAnalysis.HenkinOrderProduct.below (Codes.masterComparator N)) := by
  let T : ExposureTables B := ⟨Classical.choice ((childrenSpec B).existsScan),
    Classical.choice ((exposureSpec B).existsScan),Classical.choice ((generatorSpec B).existsScan)⟩
  let K:=Classical.choice ((boundSpec B).existsScan)
  let E:=Classical.choice ((extSpec B).existsScan)
  let C:=combinedMasterNumeric T K E N bound
  have eq : C.codeRule=Codes.rule (Codes.combinedMaster N) := by
    change Codes.rule (codes C)=_
    rw [combinedMasterCodes]
  have h:=finalNoBad C
  rw [eq] at h
  exact h

theorem combinedMasterStock (N k : Nat) (bound : N+2≤k) :
    ∃ q : Pf,infer (Ctx.empty k) q=some ⟨[],[WO (formula (Codes.masterComparator N))]⟩ := by
  have hk:2≤k:=by omega
  exact noBadStock hk _ (fun M=>combinedMasterNoBad (B:=⟨k,hk,M⟩) N bound)

namespace Host
open FiniteOrderAnalysis.HenkinStandardNumerals

theorem combinedMasterGrammar (N : Nat) : Grammar (Codes.combinedMaster N) := by
  let M:=Classical.choice (someDiagram (N+2))
  let B : Base:=⟨N+2,by omega,M⟩
  let T : ExposureTables B := ⟨Classical.choice ((childrenSpec B).existsScan),
    Classical.choice ((exposureSpec B).existsScan),Classical.choice ((generatorSpec B).existsScan)⟩
  let K:=Classical.choice ((boundSpec B).existsScan)
  let E:=Classical.choice ((extSpec B).existsScan)
  let C:=combinedMasterNumeric T K E N (Nat.le_refl _)
  obtain ⟨R⟩:=(PrefixSum.parameter (uParameter T K E) (Parameter.masterCut N (Nat.le_refl _))).evaluator.existsBank
  obtain ⟨H,hH⟩:=Parameter.Bank.globalExists R
  have h:=grammar C R hH
  rw [combinedMasterCodes] at h
  exact h
end Host
#print axioms combinedMasterStock
#print axioms combinedMasterNoBad
#print axioms Host.combinedMasterGrammar
end NumericInterpretation
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder

