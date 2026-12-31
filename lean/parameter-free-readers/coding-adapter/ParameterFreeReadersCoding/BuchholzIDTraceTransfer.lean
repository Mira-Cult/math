import ParameterFreeReaders.BuchholzIDSourceAxioms
import ParameterFreeReadersCoding.SourceProofTrace
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open ParameterFreeReaders.ObjectID (TraceAxiom ProofTrace ProofTraceRoster)
variable {B : Bank} {truth : Nat→List Nat→Bool} {m : Nat}

/-- Exact axioms backend. Each literal source-theory leaf must be
supplied by a proof in the target, rather than by host truth. -/
abbrev LeafBackend (A : Nat→AtomKind) (bot : Nat) :=
  ∀ {p : OF}, TraceAxiom m p → StandardProof B truth [interp A bot NTerm.var p]

mutual
def trace (A : Nat→AtomKind) (bot : Nat) (leaf : @LeafBackend B truth m A bot)
    {p : OF} (d : ProofTrace m p) : StandardProof B truth [interp A bot NTerm.var p] :=
  match d with
  | .axiom a=>leaf a
  | .linked h rs=>link (traceRoster A bot leaf rs) (by
      simpa [context,List.map_map,Function.comp_def] using translate A bot h.proof NTerm.var)
  | .direct h _=>translate A bot h NTerm.var
  | .app f a=>implicationApply [] _ _ (trace A bot leaf f) (trace A bot leaf a)
  | .cast e d=>e ▸ trace A bot leaf d

def traceRoster (A : Nat→AtomKind) (bot : Nat) (leaf : @LeafBackend B truth m A bot)
    {Γ : List OF} (rs : ProofTraceRoster m Γ) : Roster B truth (Γ.map (interp A bot NTerm.var)) :=
  match rs with
  | .nil=>.nil
  | .cons d rs=>.cons (trace A bot leaf d) (traceRoster A bot leaf rs)
end
#print axioms trace
end ParameterFreeReaders.Buchholz.ID.ND
