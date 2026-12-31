import OrdinalAnalysis.Operators
import OrdinalAnalysis.Realization
import OrdinalAnalysis.Capability.Notation

/-!
# Intrinsic operator notation and finite cuts

The finite many-sorted grammar has no constructor for externally supplied
codes, proofs, programs, orders, or predicates. Its interpretation is a
structural fold through a separately nominated, fixed primitive basis.
The basis itself must be inspected mathematically: the type does not assert
the impossible general semantic criterion that a primitive cannot simulate
proof enumeration. In particular, a proof of calibration is not allowed to
be an input to the grammar or its interpretation.

The following contracts are independent of the theorems of any particular
arithmetic theory. Object-theoretic cut proofs and lower comparison maps
are supplied only after the intrinsic notation has been fixed.
-/
set_option autoImplicit false
namespace OrdinalAnalysis
universe u v

/-- Finite many-sorted operator signature. All atoms are nullary symbols.
    An operation's input and output sorts are explicit. -/
structure OperatorSymbol (S : Type) where
  input : List S
  output : S

structure OperatorSignature where
  sortCount : Nat
  symbols : List (OperatorSymbol (Fin sortCount))

abbrev OperatorSignature.Symbol (G : OperatorSignature) := Fin G.symbols.length
abbrev OperatorSignature.spec (G : OperatorSignature) (f : G.Symbol) := G.symbols.get f

/-- Free typed operator expressions in a variable context. A variable can
    only be drawn from the nominated context at the correct sort. -/
inductive OpenOperatorTerm (G : OperatorSignature)
    (Γ : Fin G.sortCount → Type v) : Fin G.sortCount → Type v
  | var {s : Fin G.sortCount} (x : Γ s) : OpenOperatorTerm G Γ s
  | app (f : G.Symbol)
      (args : (i : Fin (G.spec f).input.length) →
        OpenOperatorTerm G Γ ((G.spec f).input.get i)) :
      OpenOperatorTerm G Γ (G.spec f).output

/-- The closed expression type is the empty-context specialization of
    the same grammar. No arbitrary semantic-value constructor is present. -/
abbrev OperatorTerm (G : OperatorSignature) :=
  OpenOperatorTerm G (fun _ => Empty)

/-- Capture-free simultaneous substitution in a typed first-order
    operator expression. There are no binders in this expression layer;
    binding operators can be represented by their separately typed syntax. -/
def OpenOperatorTerm.subst {G : OperatorSignature}
    {Γ Δ : Fin G.sortCount → Type v}
    (σ : {s : Fin G.sortCount} → Γ s → OpenOperatorTerm G Δ s)
    {s : Fin G.sortCount} : OpenOperatorTerm G Γ s → OpenOperatorTerm G Δ s
  | .var x => σ x
  | .app f args => .app f (fun i => (args i).subst σ)

/-- Fixed, independently specified interpretation of the primitive basis.
    Different sorts can, for example, denote ordinal values, order functors,
    and higher operators. Every primitive's meaning is supplied exactly once. -/
structure OperatorInterpretation (G : OperatorSignature) where
  Value : Fin G.sortCount → Type u
  apply : (f : G.Symbol) →
    ((i : Fin (G.spec f).input.length) → Value ((G.spec f).input.get i)) →
    Value (G.spec f).output

abbrev OperatorInterpretation.Valuation {G : OperatorSignature}
    (I : OperatorInterpretation.{u} G) (Γ : Fin G.sortCount → Type v) :=
  (s : Fin G.sortCount) → Γ s → I.Value s

def OperatorInterpretation.evalOpen {G : OperatorSignature}
    (I : OperatorInterpretation.{u} G) {Γ : Fin G.sortCount → Type v}
    (ρ : I.Valuation Γ) {s : Fin G.sortCount} :
    OpenOperatorTerm G Γ s → I.Value s
  | .var x => ρ _ x
  | .app f args => I.apply f (fun i => I.evalOpen ρ (args i))

def OperatorInterpretation.eval {G : OperatorSignature}
    (I : OperatorInterpretation.{u} G) {s : Fin G.sortCount}
    (t : OperatorTerm G s) : I.Value s :=
  I.evalOpen (fun _ x => nomatch x) t

theorem OperatorInterpretation.eval_subst {G : OperatorSignature}
    (I : OperatorInterpretation.{u} G) {Γ Δ : Fin G.sortCount → Type v}
    (ρ : I.Valuation Δ) (σ : {s : Fin G.sortCount} → Γ s → OpenOperatorTerm G Δ s)
    {s : Fin G.sortCount} (t : OpenOperatorTerm G Γ s) :
    I.evalOpen ρ (t.subst σ) =
      I.evalOpen (fun _ x => I.evalOpen ρ (σ x)) t := by
  induction t with
  | var x => rfl
  | app f args ih =>
    simp only [OpenOperatorTerm.subst, OperatorInterpretation.evalOpen]
    congr
    funext i
    exact ih i

/-- Valid symbolic comparison under every valuation satisfying the
    nominated context assumptions. The selected semantic relation can
    be strict comparison, weak comparison, or equality. No complete
    symbolic decision procedure is presumed. -/
structure Capability.Notation.SymbolicComparison
    {G : OperatorSignature} (I : OperatorInterpretation.{u} G)
    {Γ : Fin G.sortCount → Type v} (admissible : I.Valuation Γ → Prop)
    {s : Fin G.sortCount} (relation : I.Value s → I.Value s → Prop)
    (left right : OpenOperatorTerm G Γ s) : Prop where
  valid : ∀ ρ, admissible ρ → relation (I.evalOpen ρ left) (I.evalOpen ρ right)

/-- The typed derivative of the finite polynomial term grammar: one
    distinguished hole and a sequence of enclosing operators, with every
    other operand closed. General open terms also allow repeated variables. -/
inductive OrdinalContext (G : OperatorSignature) (holeSort : Fin G.sortCount) :
    Fin G.sortCount → Type
  | hole : OrdinalContext G holeSort holeSort
  | app (f : G.Symbol) (i : Fin (G.spec f).input.length)
      (path : OrdinalContext G holeSort ((G.spec f).input.get i))
      (other : (j : Fin (G.spec f).input.length) → j ≠ i →
        OperatorTerm G ((G.spec f).input.get j)) :
      OrdinalContext G holeSort (G.spec f).output

def OrdinalContext.plug {G : OperatorSignature} {h s : Fin G.sortCount}
    (C : OrdinalContext G h s) (replacement : OperatorTerm G h) :
    OperatorTerm G s :=
  match C with
  | .hole => replacement
  | .app f i path other =>
    .app f (fun j => if eq : j = i then eq.symm ▸ path.plug replacement else other j eq)

def OperatorInterpretation.evalContext {G : OperatorSignature}
    (I : OperatorInterpretation.{u} G) {h s : Fin G.sortCount}
    (C : OrdinalContext G h s) (value : I.Value h) : I.Value s :=
  match C with
  | .hole => value
  | .app f i path other =>
    I.apply f (fun j => if eq : j = i then eq.symm ▸ I.evalContext path value
      else I.eval (other j eq))

theorem OperatorInterpretation.eval_plug {G : OperatorSignature}
    (I : OperatorInterpretation.{u} G) {h s : Fin G.sortCount}
    (C : OrdinalContext G h s) (t : OperatorTerm G h) :
    I.eval (C.plug t) = I.evalContext C (I.eval t) := by
  induction C with
  | hole => rfl
  | app f i path other ih =>
    unfold OrdinalContext.plug OperatorInterpretation.evalContext
    change I.apply f (fun j => I.eval (if eq : j = i then eq.symm ▸ path.plug t
      else other j eq)) = _
    congr
    funext j
    by_cases eq : j = i
    · subst j
      simp [ih]
    · simp [eq]

/-- The actual legal notation consists exactly of canonical terms of a
    fixed typed grammar. The normalization is defined exactly for closed
    terms with a meaning (allowing partial ordinal operators), preserves
    their independently nominated meanings, and chooses a single
    term per denoted value. The comparator agrees exactly with the denotation
    order (not merely with a proved bound). Realization of normalization
    and comparison is deliberately separate. -/
structure Capability.Notation.IntrinsicOperatorGeneration
    {G : OperatorSignature} (I : OperatorInterpretation.{u} G)
    (s : Fin G.sortCount) {Value : Type v}
    (value : I.Value s → Option Value) (before : Value → Value → Prop)
    (O : Order (OperatorTerm G s)) where
  normalize : OperatorTerm G s → Option (OperatorTerm G s)
  domain : ∀ t, (normalize t).isSome = (value (I.eval t)).isSome
  normal : ∀ t u, normalize t = some u → O.legal u
  legalExact : ∀ t, O.legal t ↔ normalize t = some t
  valuePreserved : ∀ t u, normalize t = some u →
    value (I.eval u) = value (I.eval t)
  canonicalEquality : ∀ t u, O.legal t → O.legal u →
    (value (I.eval t) = value (I.eval u) ↔ t = u)
  compare : ∀ t u a b, O.legal t → O.legal u →
    value (I.eval t) = some a → value (I.eval u) = some b →
    (O.before t u ↔ before a b)

/-- The order on the nominated subset is the literal restriction of the
    original comparison. Its numerical codes can use the same codec. -/
def Order.cut {Code : Type u} (O : Order Code) (P : Code → Prop) : Order Code :=
  { legal := P, before := O.before }

/-- The actual full order is exhausted by an increasing sequence of
    initial segments, all defined on its own code space and comparator. -/
structure Capability.Notation.InitialSegmentExhaustion {Code : Type u}
    (O : Order Code) (cut : Nat → Code → Prop) : Prop where
  subset : ∀ n a, cut n a → O.legal a
  nested : ∀ n m, n ≤ m → ∀ a, cut n a → cut m a
  initial : ∀ n a b, O.legal a → cut n b → O.before a b → cut n a
  exhaustive : ∀ a, O.legal a → ∃ n, cut n a

/-- In particular the union cannot be ill-founded when each fixed cut
    is well-founded. Initiality is essential, not just exhaustion by subsets. -/
theorem Capability.Notation.InitialSegmentExhaustion.wf
    {Code : Type u} {O : Order Code} {cut : Nat → Code → Prop}
    (H : Capability.Notation.InitialSegmentExhaustion O cut)
    (h : ∀ n, WellFoundedSpec (O.cut (cut n))) : WellFoundedSpec O := by
  constructor
  constructor
  intro a
  obtain ⟨n, hn⟩ := H.exhaustive a.val a.property
  have lift : ∀ x : (O.cut (cut n)).Carrier,
      Acc (O.cut (cut n)).lt x →
      Acc O.lt ⟨x.val, H.subset n x.val x.property⟩ := by
    intro x hx
    induction hx with
    | intro x _ ih =>
      constructor
      intro y lt
      have cy : cut n y.val := H.initial n y.val x.val y.property x.property lt
      exact ih ⟨y.val, cy⟩ lt
  exact lift ⟨a.val, hn⟩ ((h n).wf.apply ⟨a.val, hn⟩)

/-- For a single already-fixed grade-indexed family, each grade has an
    increasing exhaustive sequence of cuts and literal cut well-foundedness
    proofs in the corresponding named theory. This is *pointwise* object
    provability, not a uniform assertion of WO of the whole union in that theory.
    The order family and formulas are fixed before this contract is supplied;
    effective realization of grade and cut predicates remains separate. -/
structure Capability.Justification.UniformTheoryHierarchy
    {Code : Type u} (O : Order Code) (grade : Nat → Code → Prop)
    (cut : Nat → Nat → Code → Prop)
    (base : Nat → NamedBase)
    (truth : (k : Nat) → (base k).presentation.Formula → Prop)
    (formula : (k : Nat) → Nat → (base k).presentation.Formula) where
  grades : Capability.Notation.InitialSegmentExhaustion O grade
  cuts : ∀ k, Capability.Notation.InitialSegmentExhaustion (O.cut (grade k)) (cut k)
  cutProof : ∀ k n, Capability.Justification.ObjectWF
    (base k) (O.cut (cut k n)) (truth k) (formula k n)

/-- The cut proofs and external soundness give the well-foundedness of
    each union; no object proof of the union is fabricated. -/
theorem Capability.Justification.UniformTheoryHierarchy.toHost
    {Code : Type u} {O : Order Code} {grade : Nat → Code → Prop} {cut : Nat → Nat → Code → Prop}
    {base : Nat → NamedBase}
    {truth : (k : Nat) → (base k).presentation.Formula → Prop}
    {formula : (k : Nat) → Nat → (base k).presentation.Formula}
    (H : Capability.Justification.UniformTheoryHierarchy O grade cut base truth formula)
    (sound : ∀ k, Capability.Justification.BaseSoundness (base k) (truth k)) :
    ∀ k, WellFoundedSpec (O.cut (grade k)) :=
  fun k => (H.cuts k).wf (fun n => (H.cutProof k n).toHost (sound k))

/-- Externally, the entire grade-union order is well-founded.
    This does not produce an object derivation in any of the grades. -/
theorem Capability.Justification.UniformTheoryHierarchy.unionWF
    {Code : Type u} {O : Order Code} {grade : Nat → Code → Prop}
    {cut : Nat → Nat → Code → Prop} {base : Nat → NamedBase}
    {truth : (k : Nat) → (base k).presentation.Formula → Prop}
    {formula : (k : Nat) → Nat → (base k).presentation.Formula}
    (H : Capability.Justification.UniformTheoryHierarchy O grade cut base truth formula)
    (sound : ∀ k, Capability.Justification.BaseSoundness (base k) (truth k)) :
    WellFoundedSpec O :=
  H.grades.wf (H.toHost sound)

/-- Composition of the independent mathematical witnesses for the proposed
    autonomous-notation objective. This is a convenient bundled target,
    not another capability ID. The source clocks/proofs occur only in the
    comparison obligation, never in the term syntax or its interpretation.
    Separately fix the actual numerical presentation (codec, ABI, and pair
    decoder); require a literal decision witness for every fixed cut.
    A single uniform effective index producer can be requested separately
    through the numerical realization capability, rather than presumed
    from the existence of this Lean function. -/
structure AutonomousCalibration
    {G : OperatorSignature} (I : OperatorInterpretation.{u} G)
    (s : Fin G.sortCount) {Value : Type v}
    (value : I.Value s → Option Value) (before : Value → Value → Prop)
    (O : Order (OperatorTerm G s)) (grade : Nat → OperatorTerm G s → Prop)
    (cut : Nat → Nat → OperatorTerm G s → Prop)
    (E : CodeEncoding (OperatorTerm G s)) (N : NumericABI)
    (P : Capability.Realization.PairDecoding N)
    (base : Nat → NamedBase)
    (truth : (k : Nat) → (base k).presentation.Formula → Prop)
    (formula : (k : Nat) → Nat → (base k).presentation.Formula)
    (H : Nat → Nat → RelationalOrder.{u}) where
  generated : Capability.Notation.IntrinsicOperatorGeneration I s value before O
  hierarchy : Capability.Justification.UniformTheoryHierarchy O grade cut base truth formula
  irreflexive : Capability.Notation.OrderIrreflexive O
  transitive : Capability.Notation.OrderTransitive O
  comparable : Capability.Notation.OrderComparable O
  decision : Capability.Realization.RawArithmeticDecision O E N P
  cutDecision : ∀ k n, Capability.Realization.RawArithmeticDecision (O.cut (cut k n)) E N P
  covers : ∀ k d, Nonempty (StrictEmbedding (H k d).lt (O.cut (grade k)).lt)

#print axioms OperatorInterpretation.eval
#print axioms OperatorInterpretation.eval_subst
#print axioms OperatorInterpretation.eval_plug
#print axioms Capability.Notation.InitialSegmentExhaustion.wf
#print axioms Capability.Justification.UniformTheoryHierarchy.toHost
#print axioms Capability.Justification.UniformTheoryHierarchy.unionWF
end OrdinalAnalysis
