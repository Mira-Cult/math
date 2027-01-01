import OrdinalAnalysis.Autonomous

/-! # Countably indexed finitary ordinal operators

A finite fixed signature is a useful stronger restriction, but ordinary
trace-indexed collapses have a recursively presented alphabet of labels
with an individually finite, possibly unbounded arity. The operands here
are actual ordinary ordinal values, never higher-type functions.
-/
set_option autoImplicit false
namespace OrdinalAnalysis
universe u v w

structure IndexedOrdinalSignature where
  arity : Nat → Nat
  admitted : Nat → Prop

/-- Numerical labels with individually finite arities, and actual symbolic
ordinal variables. Label admission belongs to the interpretation domain. -/
inductive OpenIndexedOrdinalTerm (S : IndexedOrdinalSignature) (Var : Type u)
  | var : Var → OpenIndexedOrdinalTerm S Var
  | app (label : Nat)
      (args : Fin (S.arity label) → OpenIndexedOrdinalTerm S Var) :
        OpenIndexedOrdinalTerm S Var

abbrev IndexedOrdinalTerm (S : IndexedOrdinalSignature) :=
  OpenIndexedOrdinalTerm S Empty

/-- The independently nominated partial ordinal operations receive only a
natural symbol and the finite tuple of actual values of their arguments. -/
structure IndexedOrdinalInterpretation (S : IndexedOrdinalSignature) (Value : Type v) where
  apply : (label : Nat) → (Fin (S.arity label) → Value) → Option Value

def OpenIndexedOrdinalTerm.subst {S : IndexedOrdinalSignature}
    {Var : Type u} {Var' : Type w}
    (σ : Var → OpenIndexedOrdinalTerm S Var') :
    OpenIndexedOrdinalTerm S Var → OpenIndexedOrdinalTerm S Var'
  | .var x => σ x
  | .app r args => .app r fun i => (args i).subst σ

/-- A structural denotation relation. It does not use a code evaluator,
well-order proof, or semantic witness as a term constructor. -/
inductive IndexedOrdinalInterpretation.Denotes {S : IndexedOrdinalSignature}
    {Value : Type v} (I : IndexedOrdinalInterpretation S Value)
    {Var : Type u} (ρ : Var → Value) :
    OpenIndexedOrdinalTerm S Var → Value → Prop
  | var (x : Var) : Denotes I ρ (.var x) (ρ x)
  | app (r : Nat) (args : Fin (S.arity r) → OpenIndexedOrdinalTerm S Var)
      (values : Fin (S.arity r) → Value) (value : Value)
      (legal : S.admitted r)
      (children : ∀ i, Denotes I ρ (args i) (values i))
      (equation : I.apply r values = some value) :
        Denotes I ρ (.app r args) value

theorem IndexedOrdinalInterpretation.denotesUnique {S : IndexedOrdinalSignature}
    {Value : Type v} {I : IndexedOrdinalInterpretation S Value}
    {Var : Type u} {ρ : Var → Value} {t : OpenIndexedOrdinalTerm S Var} {a b : Value}
    (h : I.Denotes ρ t a) (k : I.Denotes ρ t b) : a=b := by
  induction h generalizing b with
  | var x =>
    cases k
    rfl
  | app r args values value legal children equation ih =>
    cases k with
    | app _ _ vs _ _ ch eq =>
      have e : values=vs := funext fun i => ih i (ch i)
      rw [← e, equation] at eq
      exact Option.some.inj eq

theorem IndexedOrdinalInterpretation.denotesSubst {S : IndexedOrdinalSignature}
    {Value : Type v} {I : IndexedOrdinalInterpretation S Value}
    {Var : Type u} {Var' : Type w} {ρ : Var → Value} {ρ' : Var' → Value}
    {σ : Var → OpenIndexedOrdinalTerm S Var'}
    (hσ : ∀ x, I.Denotes ρ' (σ x) (ρ x))
    {t : OpenIndexedOrdinalTerm S Var} {a : Value}
    (h : I.Denotes ρ t a) : I.Denotes ρ' (t.subst σ) a := by
  induction h with
  | var x => exact hσ x
  | app r args values value legal children equation ih =>
    exact .app r _ values value legal ih equation

/-- Exact domain and structural value semantics for the actual legal closed
term order. Canonical equality, strict comparison, well-foundedness and
effective realization are distinct general contracts. -/
structure Capability.Notation.IndexedOrdinalGeneration {S : IndexedOrdinalSignature}
    {Value : Type v} (I : IndexedOrdinalInterpretation S Value)
    (O : Order (IndexedOrdinalTerm S)) (value : O.Carrier → Value) : Prop where
  domain : ∀ t, O.legal t ↔ ∃ a, I.Denotes (fun x : Empty => nomatch x) t a
  valueExact : ∀ t : O.Carrier, I.Denotes (fun x : Empty => nomatch x) t.val (value t)

theorem Capability.Notation.IndexedOrdinalGeneration.valueUnique
    {S : IndexedOrdinalSignature} {Value : Type v}
    {I : IndexedOrdinalInterpretation S Value}
    {O : Order (IndexedOrdinalTerm S)} {value : O.Carrier → Value}
    (H : Capability.Notation.IndexedOrdinalGeneration I O value)
    (t : O.Carrier) (a : Value)
    (h : I.Denotes (fun x : Empty => nomatch x) t.val a) :
    value t = a :=
  I.denotesUnique (H.valueExact t) h

end OrdinalAnalysis

#print axioms OrdinalAnalysis.IndexedOrdinalInterpretation.denotesUnique
#print axioms OrdinalAnalysis.IndexedOrdinalInterpretation.denotesSubst
#print axioms OrdinalAnalysis.Capability.Notation.IndexedOrdinalGeneration.valueUnique
