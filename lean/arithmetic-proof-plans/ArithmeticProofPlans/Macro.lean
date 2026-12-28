import ArithmeticProofPlans.Source

/-! Optional higher-level source steps: close the selected head conclusion
from any matching antecedent, and use one explicitly instantiated PA axiom.
Both construct literal local proof terms and pass the real checker; no
arbitrary complete proof is supplied to the macro. -/
namespace ProofPlans.Source
open Z3Source

private def findAssumption (a : Fm) : List Fm → Option Pf
  | [] => none
  | b::rest =>
      if b = a then
        some (rest.foldr (fun d p => .unfocusL 1 (.wkL d p)) (.id a))
      else
        (findAssumption a rest).map (.wkL b)

def assumptionProof (q : Seq) : Option Pf :=
  match q.suc with
  | [] => none
  | a::rest =>
      (findAssumption a q.ant).map (fun p =>
        rest.foldr (fun d u => .unfocusR 1 (.wkR d u)) p)

/-- Local single specialization of an actual arithmetic axiom. -/
def paInstanceProof (q : Seq) (ax : PAAxiom) (w : Tm) : Option Pf :=
  match ax.formula with
  | .all s body => do
      let child ← assumptionProof ⟨body.subst s 0 w :: q.ant,q.suc⟩
      pure (.cut ax.formula (Pf.wkAxiom q (.pa ax)) (.allL s body w child))
  | _ => none

inductive MacroAction where
  | primitive (r : Action)
  | assumption
  | paInstance (ax : PAAxiom) (w : Tm)
  deriving Repr

private def checkLocal (g : Goal) (p : Option Pf) : Option (Ticket Checked g) :=
  p.bind (fun q => rule g (.exact q))

def macroRule (g : Goal) : MacroAction → Option (Ticket Checked g)
  | .primitive r => rule g r
  | .assumption => checkLocal g (assumptionProof g.seq)
  | .paInstance ax w => checkLocal g (paInstanceProof g.seq ax w)

abbrev MacroScript := Recipe MacroAction

def chain (steps : List Action) (tail : MacroScript) : MacroScript :=
  steps.foldr (fun s p => .unary (.primitive s) p) tail

def derive (g : Goal) (s : MacroScript) : Option (Plan Checked g) :=
  compile Checked macroRule g s

end ProofPlans.Source
