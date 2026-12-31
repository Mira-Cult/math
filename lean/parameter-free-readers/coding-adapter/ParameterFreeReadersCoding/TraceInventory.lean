import ParameterFreeReadersCoding.RNAllRows

namespace ParameterFreeReaders.ObjectID

mutual
/-- Exact finite leaf roster of a materialized proof trace. A numeric
leaf retains the actual source axiom (including its checked witness plan),
rather than merely its name. -/
def ProofTrace.leaves {m p} : ProofTrace m p → List (Sigma (TraceAxiom m))
  | .axiom a => [⟨_,a⟩]
  | .linked _ r => r.leaves
  | .direct _ _ => []
  | .app f a => f.leaves++a.leaves
  | .cast _ d => d.leaves

def ProofTraceRoster.leaves {m Γ} : ProofTraceRoster m Γ → List (Sigma (TraceAxiom m))
  | .nil => []
  | .cons h r => h.leaves++r.leaves
end

def numericLeaf {m} (a : Sigma (TraceAxiom m)) :
    Option (ExtendedIDAxiom prefixSignature m) :=
  match a with
  | ⟨_,.arithmetic b⟩ => some b
  | _ => none

def ProofTrace.numericLeaves {m p} (d : ProofTrace m p) :
    List (ExtendedIDAxiom prefixSignature m) :=
  d.leaves.filterMap numericLeaf

/-- All arithmetic facts used in the actual finite-cut derivation,
with their exact formulas, true-QF matrices and computational witnesses. -/
def finiteCutArithmeticRoster (m k : Nat) (hm : 0<m) (P : Formula) :
    List (ExtendedIDAxiom prefixSignature m) :=
  (finiteCutProofTrace m k hm P).numericLeaves

def finiteCutArithmeticStatements (m k : Nat) (hm : 0<m) (P : Formula) : List Formula :=
  (finiteCutArithmeticRoster m k hm P).map ExtendedIDAxiom.formula

#print axioms finiteCutArithmeticRoster

end ParameterFreeReaders.ObjectID
