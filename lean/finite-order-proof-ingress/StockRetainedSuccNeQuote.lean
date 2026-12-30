import SourceProofTransport.Source.StockRetainedTheory
import StockPAProfileQuote
import StockLiteralBitBound

/-! Source-derived exact material cost and conservative code-bit quote
for the unchanged actual Succ-Ne-Zero PA family, at every valid retained
source occurrence. The field-width quote never invokes material emission. -/
namespace StockRetainedSuccNeQuote
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope
open StockQuoteSyntaxSizes (units)
open StockReceiptFieldBound (highest)
open StockLiteralBitBound (treeExpr lineExpr treeFields materialBits)
open StockNumberProfileCore (cost)
open StockPALeavesSymbolicThree (succNe natOuter impF)

def fieldWidth (r : Request) : Nat := bound r.target+9

def quote (r : Request) : Nat :=
  let w := fieldWidth r
  9*(4+2*w+2*((4+2*w)*200))

theorem localOperands (C : Br) (e : E) (seen : e ∈ treeExpr (succNe C)) :
    units e ≤ 200 ∧ highest e ≤ bound C+8 := by
  simp only [succNe,natOuter,impF,treeExpr,lineExpr,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals
    subst e
    constructor
    · simp [units,E.number,E.arr,E.equality,E.iff,E.invariant,E.induct,E.up2,E.plug,E.up]
    · simp [highest,E.number,E.arr,E.equality,E.iff,E.invariant,E.induct,E.up2,E.plug,E.up] <;> omega

theorem operandFits (r : Request) (e : E) (seen : e ∈ treeExpr (succNe r.target)) :
    highest e < 2^(fieldWidth r) := by
  have h := (localOperands r.target e seen).2
  have small : highest e ≤ fieldWidth r := by unfold fieldWidth; omega
  exact Nat.lt_of_le_of_lt small Nat.lt_two_pow_self

/-- An explicitly separate linear simultaneous scan of two canonical
request codes of bounded length. Not a Lean VM cost for deriving Eq. -/
def withRequestScan (r : Request) (requestCodeBound : Nat) : Nat :=
  quote r + 2*requestCodeBound + 1

theorem literalBound (r : Request) :
    materialBits (fieldWidth r) (succNe r.target) ≤ quote r := by
  have dim : cost (succNe r.target) = 9 := StockPAProfileQuote.exact r.target .succNeZero
  have h := StockLiteralBitBound.uniform (succNe r.target) 200 (fieldWidth r)
    (fun e he => (localOperands _ e he).1)
  rw [dim,Nat.mul_comm _ 9] at h
  exact h

theorem selected {R : Root} {p : Site} (s : Sealed R p)
    (rule : s.request.rule = .pa .succNeZero) :
    StockRetainedTheory.produce s = some ⟨s.request,StockLogicalBase.embed (succNe s.request.target)⟩ ∧
    cost (succNe s.request.target) = 9 ∧
    materialBits (fieldWidth s.request) (succNe s.request.target) ≤ quote s.request := by
  refine ⟨?_,StockPAProfileQuote.exact _ .succNeZero,literalBound _⟩
  simp [StockRetainedTheory.eqHistorical,StockAllTheoryReadyUnified.policy,StockAllTheoryDirect.knownTheory,
    StockTheoryNatCovKits.knownTheory,StockTheoryRelationAdapters.theory,StockTheoryLeafInitial.initial,
    StockPALeavesSymbolicSix.kit,rule]

theorem selectedAccepted {R : Root} {p : Site} (s : Sealed R p)
    (hk : 1 < s.request.context.length) (rule : s.request.rule = .pa .succNeZero) :
    StockRetainedTheory.constructRetained s =
      some ⟨s.request,StockLogicalBase.embed (succNe s.request.target)⟩ ∧
    materialBits (fieldWidth s.request) (succNe s.request.target) ≤ quote s.request := by
  obtain ⟨t,_,old,get⟩ := StockUnifiedSourceReceipt.returned s hk
  have got := (StockRetainedTheory.eqHistorical s).symm.trans (selected s rule).1
  have same := Option.some.inj (old.symm.trans got)
  rw [StockRetainedTheory.constructExact,get,same]
  exact ⟨rfl,literalBound s.request⟩

#print axioms localOperands
#print axioms literalBound
#print axioms selected
#print axioms operandFits
#print axioms selectedAccepted
end StockRetainedSuccNeQuote
