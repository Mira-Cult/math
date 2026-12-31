import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCollapseNumericFinal
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinUNumeric
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinNumericClockSum
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinDecoratedNumericValid
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinCollapseNumericRules
noncomputable section
variable {B : Base} {L : Parameter B}

structure Codes where
  support : PR 2
  valid : PR 3→PR 2
  before : PR 3→PR 3

def codes (C : NumericInterpretation L) : Codes := ⟨C.supportCode,C.validCode,C.beforeCode⟩

namespace Codes
def prefixed (A C : Codes) : Codes :=
  ⟨supportSum A.support C.support,fun r=>validSum (A.valid r) (C.valid r),fun r=>beforeSum (A.before r) (C.before r)⟩

def sum (A C : Codes) : Codes :=
  ⟨supportSum A.support C.support,fun r=>cutValid noSeparator (validSum (A.valid r) (C.valid r)),
    fun r=>beforeSum (A.before r) (C.before r)⟩
def empty : Codes := ⟨.zero,fun _=>Aperture.Code.one .zero (.proj 1),fun _=>numericBefore⟩
def omega : Codes := ⟨.zero,fun _=>Aperture.Code.one (Aperture.Code.inc .zero) (.proj 1),fun _=>numericBefore⟩
def U : Codes := ⟨Literal.supportPR,Literal.validPR,Literal.labelBeforePR⟩
def history (g d : Nat) : Codes := ⟨ClassicalBuchholz.DecoratedWordNumeric.supportPR,
  HenkinDecoratedWords.validPR g d,HenkinDecoratedWords.historyPR⟩
def clockBlocks (g : Nat) : Nat→Codes
  | 0=>prefixed (history g 0) empty
  | n+1=>sum (clockBlocks g n) (prefixed (history g (n+1)) empty)
def clockCut (g n : Nat) : Codes := sum omega (clockBlocks g n)
def combined (g n : Nat) : Codes := prefixed U (clockCut g n)
def rule (C : Codes) : PR 3 := rulePR C.support (C.valid basePR) (C.before basePR)
def comparator (g n : Nat) : PR 2 := finalPR (rule (combined g n))
def admission (g n : Nat) : PR 1 := admissionPR (rule (combined g n))
end Codes

theorem prefixCodes {A C : Parameter B} (a : NumericInterpretation A) (c : NumericInterpretation C) :
    codes (prefixSum a c)=Codes.prefixed (codes a) (codes c) := rfl
theorem sumCodes {A C : Parameter B} (a : NumericInterpretation A) (c : NumericInterpretation C) :
    codes (sum a c)=Codes.sum (codes a) (codes c) := rfl
theorem emptyCodes : codes (empty B)=Codes.empty := rfl
theorem omegaCodes : codes (omega B)=Codes.omega := rfl
theorem uCodes (T : ExposureTables B) (K : (boundSpec B).Scan) (E : (extSpec B).Scan) :
    codes (Literal.uNumeric T K E)=Codes.U := rfl
theorem historyCodes (g d : Nat) (bound : g+2≤B.level) :
    codes (HenkinDecoratedWords.fixedNumeric g d bound)=Codes.history g d := rfl
theorem blocksCodes (g : Nat) (bound : g+2≤B.level) :
    ∀ n,codes (clockBlocks g bound (fun d=>HenkinDecoratedWords.fixedNumeric g d bound) n)=Codes.clockBlocks g n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change codes (sum (clockBlocks g bound (fun d=>HenkinDecoratedWords.fixedNumeric g d bound) n)
      (prefixSum (HenkinDecoratedWords.fixedNumeric g (n+1) bound) (empty B)))= _
    rw [Codes.clockBlocks,sumCodes,ih,prefixCodes,historyCodes,emptyCodes]
theorem cutoffCodes (g n : Nat) (bound : g+2≤B.level) :
    codes (clockCut g n bound (fun d=>HenkinDecoratedWords.fixedNumeric g d bound))=Codes.clockCut g n := by
  change codes (sum (omega B) (clockBlocks g bound (fun d=>HenkinDecoratedWords.fixedNumeric g d bound) n))=_
  rw [Codes.clockCut,sumCodes,omegaCodes,blocksCodes]

def combinedNumeric (T : ExposureTables B) (K : (boundSpec B).Scan) (E : (extSpec B).Scan)
    (g n : Nat) (bound : g+2≤B.level) :=
  prefixSum (Literal.uNumeric T K E)
    (clockCut g n bound (fun d=>HenkinDecoratedWords.fixedNumeric g d bound))

theorem combinedCodes (T : ExposureTables B) (K : (boundSpec B).Scan) (E : (extSpec B).Scan)
    (g n : Nat) (bound : g+2≤B.level) :
    codes (combinedNumeric T K E g n bound)=Codes.combined g n := by
  unfold combinedNumeric Codes.combined
  rw [prefixCodes,uCodes,cutoffCodes]

theorem combinedNoBad (g n : Nat) (bound : g+2≤B.level) :
    NoBad B (FiniteOrderAnalysis.HenkinOrderProduct.below (Codes.comparator g n)) := by
  let T : ExposureTables B := ⟨Classical.choice ((childrenSpec B).existsScan),
    Classical.choice ((exposureSpec B).existsScan),Classical.choice ((generatorSpec B).existsScan)⟩
  let K:=Classical.choice ((boundSpec B).existsScan)
  let E:=Classical.choice ((extSpec B).existsScan)
  let C:=combinedNumeric T K E g n bound
  have eq : C.codeRule=Codes.rule (Codes.combined g n) := by
    change Codes.rule (codes C)=_
    rw [combinedCodes]
  have h:=finalNoBad C
  rw [eq] at h
  exact h

/-- The combined numerical codes are a presentation of the actual
finite-support U+1+J argument language: the real name H is exactly
the full padded code order. Admission and the BH comparison law
are the literal recursive formation and ordering equations. -/
theorem combinedRawGrammar (T : ExposureTables B) (K : (boundSpec B).Scan) (E : (extSpec B).Scan)
    (g n : Nat) (bound : g+2≤B.level) :
    let L := PrefixSum.parameter (uParameter T K E) (Parameter.clockCut g n bound)
    ∃ H : Nat,
      (∀ a b,BaseRel (B:=B) H a b↔Aperture.PRA.at2 (Codes.comparator g n) a b=Aperture.PRA.O) ∧
      (∀ t,Aperture.PRA.at1 (Codes.admission g n) t=Aperture.PRA.O↔
        L.valid H t∧∀ a,L.support a t→Aperture.PRA.at1 (Codes.admission g n) a=Aperture.PRA.O) ∧
      (∀ a b,Aperture.PRA.at1 (Codes.admission g n) a=Aperture.PRA.O→
        Aperture.PRA.at1 (Codes.admission g n) b=Aperture.PRA.O→
        (Aperture.PRA.at2 (Codes.comparator g n) a b=Aperture.PRA.O↔
          (L.before H a b∧∀ s,L.support s a→Aperture.PRA.at2 (Codes.comparator g n) s b=Aperture.PRA.O)∨
          ∃ s,L.support s b∧(a=s∨Aperture.PRA.at2 (Codes.comparator g n) a s=Aperture.PRA.O))) := by
  let C:=combinedNumeric T K E g n bound
  obtain ⟨R⟩:=(PrefixSum.parameter (uParameter T K E) (Parameter.clockCut g n bound)).evaluator.existsBank
  obtain ⟨H,hH⟩:=Parameter.Bank.globalExists R
  have eq : C.codeRule=Codes.rule (Codes.combined g n) := by
    change Codes.rule (codes C)=_
    rw [combinedCodes]
  have hg:=literalGrammar C R hH
  rw [eq] at hg
  refine ⟨H,?_,hg⟩
  intro a b
  have c:=finalExact C R a b
  rw [eq] at c
  exact (hH a b).trans c.symm

#print axioms combinedRawGrammar
/-- A literal fixed-cut comparison formula is accepted by the original
finite-order source calculus at the same grade as its clock blocks. -/
theorem combinedStock (g n k : Nat) (bound : g+2≤k) :
    ∃ q : Pf,infer (Ctx.empty k) q=some ⟨[],[WO (formula (Codes.comparator g n))]⟩ := by
  have hk:2≤k:=by omega
  exact noBadStock hk _ (fun M=>combinedNoBad (B:=⟨k,hk,M⟩) g n bound)

#print axioms combinedStock
#print axioms combinedCodes
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation

