import OrdinalAnalysis.EffectiveComparison
import OrdinalAnalysis.Derivations

set_option autoImplicit false
namespace OrdinalAnalysis

open Operational
universe u v w

/-! Canonical realization capability contracts. The individual obligations are independently instantiable. -/

/-- Canonical name for the previously published contract; the old type remains for existing consumers. -/
abbrev Capability.Realization.FunctionRealization := @OrdinalAnalysis.Operational.FunctionRealization

/-- Canonical name for the previously published contract; the old type remains for existing consumers. -/
abbrev Capability.Realization.PredicateRealization := @OrdinalAnalysis.Operational.PredicateRealization

/-- Canonical name for the previously published contract; the old type remains for existing consumers. -/
abbrev Capability.Realization.AritySpec := @OrdinalAnalysis.Operational.AritySpec

/-- Canonical name for the previously published contract; the old type remains for existing consumers. -/
abbrev Capability.Realization.PrimitivePredicate := @OrdinalAnalysis.Operational.PrimitivePredicate

/-- Canonical name for the previously published contract; the old type remains for existing consumers. -/
abbrev Capability.Realization.PrimitiveFunction := @OrdinalAnalysis.Operational.PrimitiveFunction

abbrev Capability.Realization.CodecRoundTrip {Code : Type u} (encode : Code → Nat) (decode : Nat → Option Code) : Prop :=
  ∀ a, decode (encode a) = some a

theorem Capability.Realization.roundTrip_ofCodec {Code : Type u} (E : CodeEncoding Code) : Capability.Realization.CodecRoundTrip E.encode E.decode :=
  E.decodeEncode

abbrev Capability.Realization.CodecCanonical {Code : Type u} (encode : Code → Nat) (decode : Nat → Option Code) : Prop :=
  ∀ n a, decode n = some a → encode a = n

theorem Capability.Realization.canonical_ofCodec {Code : Type u} (E : CodeEncoding Code) : Capability.Realization.CodecCanonical E.encode E.decode :=
  E.canonical

abbrev Capability.Realization.NumericalLegality {Code : Type u} (O : Order Code) (E : CodeEncoding Code) (N : NumericABI) (index : Nat) : Prop :=
  N.check index = true ∧ ∀ a, N.denote index (E.encode a) = 1 ↔ O.legal a

theorem Capability.Realization.numericalLegal_ofArithmeticDecision {Code : Type u} {O : Order Code} {E : CodeEncoding Code} {N : NumericABI} (D : ArithmeticDecision O E N) : Capability.Realization.NumericalLegality O E N D.legalIndex :=
  D.legalPR

abbrev Capability.Realization.NumericalComparison {Code : Type u} (O : Order Code) (E : CodeEncoding Code) (N : NumericABI) (index : Nat) : Prop :=
  N.check index = true ∧ ∀ a b, O.legal a → O.legal b →
    (N.denote index (N.pairInput (E.encode a) (E.encode b)) = 1 ↔ O.before a b)

theorem Capability.Realization.numericalCompare_ofArithmeticDecision {Code : Type u} {O : Order Code} {E : CodeEncoding Code} {N : NumericABI} (D : ArithmeticDecision O E N) : Capability.Realization.NumericalComparison O E N D.compareIndex :=
  D.comparePR

abbrev Capability.Realization.NumericalCompile {S : Signature} (M : Machine S) {Code : Type} (N : NumericABI) (E : MachineEncoding S Code) :=
  FunctionRealization N E.source E.program M.compile

def Capability.Realization.compile_ofNumericalSpec {S : Signature} {M : Machine S} {Code : Type} {O : Order Code} {R : RankSpec M O} {N : NumericABI} {E : MachineEncoding S Code} {less : Code → Code → Bool} (D : NumericalSpec M R N E less) : Capability.Realization.NumericalCompile M N E :=
  D.compile

abbrev Capability.Realization.NumericalInit {S : Signature} (M : Machine S) {Code : Type} (N : NumericABI) (E : MachineEncoding S Code) :=
  FunctionRealization N E.source E.state M.init

def Capability.Realization.init_ofNumericalSpec {S : Signature} {M : Machine S} {Code : Type} {O : Order Code} {R : RankSpec M O} {N : NumericABI} {E : MachineEncoding S Code} {less : Code → Code → Bool} (D : NumericalSpec M R N E less) : Capability.Realization.NumericalInit M N E :=
  D.init

abbrev Capability.Realization.NumericalView {S : Signature} (M : Machine S) {Code : Type} (N : NumericABI) (E : MachineEncoding S Code) :=
  FunctionRealization N E.state E.view M.view

def Capability.Realization.view_ofNumericalSpec {S : Signature} {M : Machine S} {Code : Type} {O : Order Code} {R : RankSpec M O} {N : NumericABI} {E : MachineEncoding S Code} {less : Code → Code → Bool} (D : NumericalSpec M R N E less) : Capability.Realization.NumericalView M N E :=
  D.view

abbrev Capability.Realization.NumericalUpdate {S : Signature} (M : Machine S) {Code : Type} (N : NumericABI) (E : MachineEncoding S Code) :=
  FunctionRealization N (fun x : S.State × Label S => E.updateInput x.1 x.2) E.result (fun x => M.update x.1 x.2)

def Capability.Realization.update_ofNumericalSpec {S : Signature} {M : Machine S} {Code : Type} {O : Order Code} {R : RankSpec M O} {N : NumericABI} {E : MachineEncoding S Code} {less : Code → Code → Bool} (D : NumericalSpec M R N E less) : Capability.Realization.NumericalUpdate M N E :=
  D.update

abbrev Capability.Realization.NumericalQuote {S : Signature} (M : Machine S) {Code : Type} {O : Order Code} (R : RankSpec M O) (N : NumericABI) (E : MachineEncoding S Code) :=
  FunctionRealization N E.state E.rank R.quote

def Capability.Realization.quote_ofNumericalSpec {S : Signature} {M : Machine S} {Code : Type} {O : Order Code} {R : RankSpec M O} {N : NumericABI} {E : MachineEncoding S Code} {less : Code → Code → Bool} (D : NumericalSpec M R N E less) : Capability.Realization.NumericalQuote M R N E :=
  D.quote

abbrev Capability.Realization.NumericalCompare {S : Signature} {Code : Type} (N : NumericABI) (E : MachineEncoding S Code) (less : Code → Code → Bool) :=
  FunctionRealization N (fun x : Code × Code => E.compareInput x.1 x.2) (fun b => if b then 1 else 0) (fun x => less x.1 x.2)

def Capability.Realization.compare_ofNumericalSpec {S : Signature} {M : Machine S} {Code : Type} {O : Order Code} {R : RankSpec M O} {N : NumericABI} {E : MachineEncoding S Code} {less : Code → Code → Bool} (D : NumericalSpec M R N E less) : Capability.Realization.NumericalCompare N E less :=
  D.compare

abbrev Capability.Realization.NumericalCompareMeaning {Code : Type} (O : Order Code) (less : Code → Code → Bool) : Prop :=
  ∀ a b, less a b = true ↔ O.before a b

theorem Capability.Realization.compareMeaning_ofNumericalSpec {S : Signature} {M : Machine S} {Code : Type} {O : Order Code} {R : RankSpec M O} {N : NumericABI} {E : MachineEncoding S Code} {less : Code → Code → Bool} (D : NumericalSpec M R N E less) : Capability.Realization.NumericalCompareMeaning O less :=
  D.compareExact

/-- These two contracts require actual typed PR syntax data and exact
meaning separately. They need neither a runtime nor a weak-base proof. -/
structure Capability.Realization.TypedLegalityProgram {Code : Type} (O : Order Code)
    (Program : Nat → Type) (eval : (n : Nat) → Program n → (Fin n → Nat) → Nat)
    (encode : Code → Nat) where
  program : Program 1
  exact : ∀ x, eval 1 program (fun _ => encode x) = 1 ↔ O.legal x

structure Capability.Realization.TypedComparisonProgram {Code : Type} (O : Order Code)
    (Program : Nat → Type) (eval : (n : Nat) → Program n → (Fin n → Nat) → Nat)
    (encode : Code → Nat) where
  program : Program 2
  exact : ∀ x y, O.legal x → O.legal y →
    (eval 2 program (fun i => if i.val = 0 then encode x else encode y) = 1 ↔ O.before x y)

def Capability.Realization.typedLegal_ofTypedNumericalOrder {Code : Type} {O : Order Code}
    {Program : Nat → Type} {eval : (n : Nat) → Program n → (Fin n → Nat) → Nat}
    {encode : Code → Nat} (R : TypedNumericalOrder O Program eval encode) :
    Capability.Realization.TypedLegalityProgram O Program eval encode :=
  ⟨R.legalProgram,R.legalExact⟩

def Capability.Realization.typedCompare_ofTypedNumericalOrder {Code : Type} {O : Order Code}
    {Program : Nat → Type} {eval : (n : Nat) → Program n → (Fin n → Nat) → Nat}
    {encode : Code → Nat} (R : TypedNumericalOrder O Program eval encode) :
    Capability.Realization.TypedComparisonProgram O Program eval encode :=
  ⟨R.compareProgram,R.compareExact⟩

end OrdinalAnalysis
