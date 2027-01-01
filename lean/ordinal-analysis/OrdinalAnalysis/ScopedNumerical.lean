import OrdinalAnalysis.Scoped
import OrdinalAnalysis.DecisionTransfer

/-!
# Typed scopes for numerical syntax translators

Search terms · typed proof production | admissible input | family
reification | dependent proof data | numerical interpretation

The input to a proof encoder is a different representation of proof
syntax. For a family generator the source instead names the requests.
A request determines the host judgment, so its dependent packaging
requires neither choice nor an unverified judgment field.
-/
set_option autoImplicit false

namespace OrdinalAnalysis.Scoped.Numerical
open Capability.Realization Capability.Derivation

abbrev Port (C : Calculus) (A : Type) :=
  Scope (ProofCodec C) (CodeEncoding A) Unmeasured

variable (C : Calculus)

def treePort (P : ProofCodec C) (N : NumericABI) (input : CodeEncoding C.Proof) :
    Port C C.Proof :=
  ⟨.theory (.ofCalculus C), P, input, .unmeasured, .numeric N, none⟩

def familyPort {A : Type} (P : ProofCodec C) (N : NumericABI) (input : CodeEncoding A) :
    Port C A :=
  ⟨.component (.ofCalculus C), P, input, .unmeasured, .numeric N, none⟩

def Encoding (s : Port C C.Proof) : Type :=
  match s.realization with
  | .numeric N => ProofEncoderRealization C s.presentation N s.admitted
  | _ => Empty

variable {I : Type} {goal : I → C.Judgment}

def Family (F : UniformProofFamily C.accepts goal) (s : Port C I) : Type :=
  match s.realization with
  | .numeric N => NumericProofFamily F N s.admitted s.presentation.withFailure
  | _ => Empty

def Reification {H : C.Judgment → Type} (R : DerivationReification C H)
    (s : Port C ((j : C.Judgment) × H j)) : Type :=
  match s.realization with
  | .numeric N => NumericReification C R N s.admitted s.presentation.withFailure
  | _ => Empty

/-- Each legal request is an instance of a rule with a fixed conclusion.
The source must be specified independently of the proof producer. -/
abbrev RequestFor (goal : I → C.Judgment) (j : C.Judgment) := {i // goal i = j}

def reifier (F : UniformProofFamily C.accepts goal) :
    DerivationReification C (RequestFor C goal) where
  reify _ d := F.produce d.val
  accepted _ d := by obtain ⟨i,rfl⟩ := d; exact F.accepted i

def input (goal : I → C.Judgment) (E : CodeEncoding I) :
    CodeEncoding ((j : C.Judgment) × RequestFor C goal j) where
  encode x := E.encode x.2.val
  decode n := (E.decode n).map fun i => ⟨goal i, i, rfl⟩
  decodeEncode
    | ⟨_,i,rfl⟩ => by simp [E.decodeEncode]
  canonical n x h := by
    obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp h
    exact E.canonical n i hi

/-- The numerical program stays fixed, including the behavior on all
malformed inputs. The point of this transfer is the dependency of
the host input on the object judgment. -/
def reifyFamily (F : UniformProofFamily C.accepts goal) {N : NumericABI}
    {E : CodeEncoding I} {P : CodeEncoding (Option C.Proof)}
    (D : NumericProofFamily F N E P) :
    NumericReification C (reifier C F) N (input C goal E) P where
  index := D.index
  checked := D.checked
  exact n := by
    rw [D.exact]
    simp only [input]
    cases E.decode n <;> rfl

end OrdinalAnalysis.Scoped.Numerical
