import ParameterFreeReadersCoding.GoodExtensionProof

namespace ParameterFreeReaders.ObjectID

def allThree (p : Formula) : Formula := .all (.all (.all p))

def prefixPrincipalClause : Formula := .atom 0 [.lit 2,.var 1,.var 4]
def prefixGraphClause : Formula := .atom 0 [.lit 7,.var 5,.var 1,.var 0,.var 2]
def boundClause : Formula := .atom 0 [.lit 8,.var 1,.var 5,.var 2]

/-- S is the smaller-principal domain formula in the innermost
v,b,z,w,a,u context. The lower BoundClosure case has been specialized
to its prefix and target word, leaving its exact premise formulas. -/
def lowerPrepared (S M P : Formula) : Formula :=
  allThree (.imp prefixPrincipalClause (.imp S
    (.imp (goodU M P).shift.shift.shift (.imp M.shift.shift
      (.imp boundClause P.shift.shift)))))

def memberPrepared (S M : Formula) : Formula :=
  allThree (.imp M.shift.shift (.imp prefixGraphClause S))

def boundPrepared : Formula := allThree (.imp prefixGraphClause boundClause)

def principalDNE : Formula := allThree (dneStatement prefixPrincipalClause)
def graphDNE : Formula := allThree (dneStatement prefixGraphClause)

def smallContext (S M P : Formula) : List Formula :=
  [goodU M P,lowerPrepared S M P,memberPrepared S M,boundPrepared,principalDNE,graphDNE]

namespace ScopedProof

/-- Literal smaller-principal case of good-prefix extension. This
discharges both witnesses into an actual lower-bound induction call;
the remaining prepared-domain and lower-bound premises are explicit
source formulas, not rank or accessibility assumptions. -/
def smallCaseProof (S M P : Formula) :
    ScopedProof (smallContext S M P) (smallCase M P) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := smallContext S M P
  let Γ' := prefixConclusion::M.shift.shift::((Γ.map Formula.shift).map Formula.shift).map Formula.shift
  change ScopedProof Γ' P.shift.shift 3
  have hdP : ScopedProof Γ' (dneStatement prefixPrincipalClause) 3 :=
    weakenLeft (weakenLeft (openThree (show ScopedProof Γ principalDNE 0 from .hypMem (by simp [Γ,smallContext]))))
  have hdG : ScopedProof Γ' (dneStatement prefixGraphClause) 3 :=
    weakenLeft (weakenLeft (openThree (show ScopedProof Γ graphDNE 0 from .hypMem (by simp [Γ,smallContext]))))
  have hc : ScopedProof Γ' (prefixPrincipalClause.conj prefixGraphClause) 3 := .hyp 0 rfl
  have hM : ScopedProof Γ' M.shift.shift 3 := .hyp 1 rfl
  have hP := conjLeft hdP hc
  have hG := conjRight hdG hc
  have hmem : ScopedProof Γ' (.imp M.shift.shift (.imp prefixGraphClause S)) 3 :=
    weakenLeft (weakenLeft (openThree (show ScopedProof Γ (memberPrepared S M) 0 from
      .hypMem (by simp [Γ,smallContext]))))
  have hbound : ScopedProof Γ' (.imp prefixGraphClause boundClause) 3 :=
    weakenLeft (weakenLeft (openThree (show ScopedProof Γ boundPrepared 0 from .hypMem (by simp [Γ,smallContext]))))
  have hS := ScopedProof.impE (ScopedProof.impE hmem hM) hG
  have hB := ScopedProof.impE hbound hG
  have hgood : ScopedProof Γ' (goodU M P).shift.shift.shift 3 :=
    weakenLeft (weakenLeft (shiftThree (show ScopedProof Γ (goodU M P) 0 from .hypMem (by simp [Γ,smallContext]))))
  have hlo : ScopedProof Γ'
      (.imp prefixPrincipalClause (.imp S (.imp (goodU M P).shift.shift.shift
        (.imp M.shift.shift (.imp boundClause P.shift.shift))))) 3 :=
    weakenLeft (weakenLeft (openThree (show ScopedProof Γ (lowerPrepared S M P) 0 from
      .hypMem (by simp [Γ,smallContext]))))
  exact .impE (.impE (.impE (.impE (.impE hlo hP) hS) hgood) hM) hB

/-- Specialize the actual closed arithmetic prefix-bound implication
to the three outer parameters and three inner binders, using only
ordinary first-order quantifier rules. -/
def boundPreparedProof {Γ n} (h : ScopedProof Γ prefixBoundStatement n) (hn : 3≤n) :
    ScopedProof Γ boundPrepared n := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  have hs := shiftThree h
  exact .allE 2 (by omega) (.allE 0 (by omega) (.allE 1 (by omega) (.allE 5 (by omega) hs)))

end ScopedProof

namespace ProofData

def smallCaseProof (S M P : Formula) : Proof (smallContext S M P) (smallCase M P) :=
  (ScopedProof.smallCaseProof S M P).proof

end ProofData

theorem smallCaseNeed (S M P : Formula) : (ProofData.smallCaseProof S M P).need=0 :=
  Nat.eq_zero_of_le_zero (ScopedProof.smallCaseProof S M P).need

#print axioms ProofData.smallCaseProof
#print axioms smallCaseNeed
#print axioms ScopedProof.boundPreparedProof

end ParameterFreeReaders.ObjectID
