import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.ScopedProofs
import ParameterFreeReaders.ClosedLogic

namespace ParameterFreeReaders.ObjectID
open RowRealizability

/-- Exact source-theory leaf instances used by literal finite row descent.
Arithmetic leaves retain their actual witness plan and checked truth theorem;
the L2 proof backend must produce literal arithmetic derivations separately. -/
inductive TraceAxiom (grade : Nat) : Formula → Type where
  | arithmetic (a : ExtendedIDAxiom prefixSignature grade) : TraceAxiom grade a.formula
  | dne (n : Nat) (Q : Formula) : TraceAxiom grade (allClose n (dneStatement Q))
  | eqTransport (n : Nat) (P : Formula) (k e f v w : Nat)
      (h : (e=v ∧ f=w) ∨ (e=w ∧ f=v)) :
      TraceAxiom grade (allClose n (eqTransportFormula 0 P k e f v w))
  | inductionClose (n : Nat) (Q : Formula) :
      TraceAxiom grade (allClose n (inductionStatement 0 Q))
  | rowClosure (i : Nat) (hi : i<grade) :
      TraceAxiom grade (progress (guard i) orderTemplate (rowAtom i (.var 0)))
  | rowLeastness (i : Nat) (hi : i<grade) (Q : Formula) :
      TraceAxiom grade (leastness (guard i) orderTemplate (rowAtom i (.var 0)) Q)

def TraceAxiom.term {m p} : TraceAxiom m p → ParameterFreeReaders.Term
  | .arithmetic a => a.program
  | .dne n Q => closedDNEProgram n Q
  | .eqTransport n P _ _ _ _ _ _ => lamClose n (eqAtTerm P)
  | .inductionClose n _ => lamClose n (inductionTerm prefixSignature.succCode trueAtomTerm)
  | .rowClosure _ _ => rowClosureTerm
  | .rowLeastness _ _ Q => rowLeastnessTerm Q.stabilityTerm

mutual
/-- Literal finite proof trace. The linking node stores the original
kernel-checked finite ND proof and its exact typed source roster;
no existential proof search or semantic accessibility assumption. -/
inductive ProofTrace (grade : Nat) : Formula → Type where
  | axiom {p} : TraceAxiom grade p → ProofTrace grade p
  | linked {Γ p} : ScopedProof Γ p 0 → ProofTraceRoster grade Γ → ProofTrace grade p
  | direct {p} (d : Proof [] p) (closed : d.need=0) : ProofTrace grade p
  | app {p q} : ProofTrace grade (.imp p q) → ProofTrace grade p → ProofTrace grade q
  | cast {p q} : p=q → ProofTrace grade p → ProofTrace grade q

inductive ProofTraceRoster (grade : Nat) : List Formula → Type where
  | nil : ProofTraceRoster grade []
  | cons {p Γ} : ProofTrace grade p → ProofTraceRoster grade Γ → ProofTraceRoster grade (p::Γ)
end

mutual
def ProofTrace.term {m p} : ProofTrace m p → ParameterFreeReaders.Term
  | .axiom a => a.term
  | .linked d r => d.proof.linked r.terms
  | .direct d _ => d.compile id id
  | .app f a => .app f.term a.term
  | .cast _ d => d.term

def ProofTraceRoster.terms {m Γ} : ProofTraceRoster m Γ → List ParameterFreeReaders.Term
  | .nil => []
  | .cons h r => h.term::r.terms
end

namespace ProofTrace

def arithmetic {m} (a : ExtendedIDAxiom prefixSignature m) : ProofTrace m a.formula := .axiom (.arithmetic a)

def dne (m n : Nat) (Q : Formula) : ProofTrace m (allClose n (dneStatement Q)) := .axiom (.dne n Q)

def inductionClose (m n : Nat) (Q : Formula) : ProofTrace m (allClose n (inductionStatement 0 Q)) :=
  .axiom (.inductionClose n Q)

def eqTransport (m n : Nat) (P : Formula) (k e f v w : Nat)
    (h : (e=v ∧ f=w) ∨ (e=w ∧ f=v)) : ProofTrace m (allClose n (eqTransportFormula 0 P k e f v w)) :=
  .axiom (.eqTransport n P k e f v w h)

def rowClosure (m i : Nat) (hi : i<m) :
    ProofTrace m (progress (guard i) orderTemplate (rowAtom i (.var 0))) := .axiom (.rowClosure i hi)

def rowLeastness (m i : Nat) (hi : i<m) (Q : Formula) :
    ProofTrace m (leastness (guard i) orderTemplate (rowAtom i (.var 0)) Q) := .axiom (.rowLeastness i hi Q)

end ProofTrace

syntax "traceRoster![" term,* "]" : term
macro_rules
  | `(traceRoster![]) => `(ProofTraceRoster.nil)
  | `(traceRoster![$t]) => `(ProofTraceRoster.cons $t (ProofTraceRoster.nil))
  | `(traceRoster![$t,$ts,*]) => `(ProofTraceRoster.cons $t (traceRoster![$ts,*]))

#print axioms ProofTrace.term

end ParameterFreeReaders.ObjectID
