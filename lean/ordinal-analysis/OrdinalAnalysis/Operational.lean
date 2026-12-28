import OrdinalAnalysis.Spec

set_option autoImplicit false

/-! The source, judgments, program, runtime, query protocol and physical
certificate-state types are supplied independently. No particular calculus,
notation or clock is imported. Every capability below refers to those
same objects; no validity is implied by defining the signature. -/
namespace OrdinalAnalysis.Operational

structure Signature where
  Source : Type
  Judgment : Type
  Program : Type
  View : Type
  State : Type
  Arm : Type
  Port : Type
  Reply : Type

inductive Label (S : Signature) where
  | quiet (arm : S.Arm)
  | answer (port : S.Port) (reply : S.Reply)

structure Target (S : Signature) where
  source : S.Source → Prop
  contradiction : S.Source → Prop
  infer : S.Source → Option S.Judgment
  ordinaryWitness : ∃ p q, source p ∧ infer p = some q
  typed : S.Source → S.Program → Prop
  enters : S.Program → S.View → Prop
  step : S.View → Label S → S.View → Prop
  waiting : S.View → S.Port → Prop
  owns : S.Program → S.View → S.Port → Prop
  legalReply : S.View → S.Port → S.Reply → Prop
  finished : S.View → S.Source → Prop
  belongs : S.Program → S.View → Prop
  consumed : S.View → S.Port → Prop
  edit : S.Source → S.Port → S.Source → Prop
  owed : S.View → S.Port → S.Source → Prop
  normal : S.Source → S.Source → Prop
  observeEdit : S.Program → S.View → List (Label S) → S.View →
    S.Port → S.Source → S.Source → Prop

inductive Trace {S : Signature} (T : Target S) :
    S.View → List (Label S) → S.View → Prop where
  | nil (x : S.View) : Trace T x [] x
  | cons {x y z : S.View} {l : Label S} {ls : List (Label S)} :
      T.step x l y → Trace T y ls z → Trace T x (l :: ls) z

structure Machine (S : Signature) where
  compile : S.Source → S.Program
  init : S.Source → S.State
  view : S.State → S.View
  update : S.State → Label S → Option S.State
  valid : S.State → Prop
  invariant : S.Source → S.State → Prop

structure SourceSpec {S : Signature} (T : Target S) where
  check : S.Source → Bool
  exactCheck : ∀ p, check p = true ↔ T.source p

structure CompilationSpec {S : Signature} (T : Target S) (M : Machine S) : Prop where
  total : ∀ p, T.source p → T.typed p (M.compile p) ∧
    T.enters (M.compile p) (M.view (M.init p))

structure CorrespondenceSpec {S : Signature} (T : Target S) (M : Machine S) : Prop where
  actual : ∀ p x, M.invariant p x → T.belongs (M.compile p) (M.view x)
  forward : ∀ p x l y, M.invariant p x → M.update x l = some y →
    T.step (M.view x) l (M.view y)
  complete : ∀ p x l y, M.invariant p x → T.step (M.view x) l y →
    ∃ z, M.update x l = some z ∧ M.invariant p z ∧ M.valid z ∧ M.view z = y
  noFakeReply : ∀ p x port n y, M.invariant p x →
    T.step (M.view x) (.answer port n) y →
    T.waiting (M.view x) port ∧ T.owns (M.compile p) (M.view x) port ∧
    T.legalReply (M.view x) port n ∧ ¬ T.consumed (M.view x) port ∧ T.consumed y port
  keepsConsumed : ∀ p x l y port, M.invariant p x →
    T.step (M.view x) l y → T.consumed (M.view x) port → T.consumed y port
  allReplies : ∀ p x port n, M.invariant p x → T.waiting (M.view x) port →
    T.legalReply (M.view x) port n → ∃ y, T.step (M.view x) (.answer port n) y

structure ProgressSpec {S : Signature} (T : Target S) (M : Machine S) : Prop where
  progress : ∀ p x, M.invariant p x →
    (∃ i y, T.step (M.view x) (.quiet i) y) ∨
    (∃ port, T.waiting (M.view x) port) ∨ (∃ q, T.finished (M.view x) q)
  terminal : ∀ p x q, M.invariant p x → T.finished (M.view x) q →
    T.normal p q ∧ T.infer p = T.infer q
  badTerminal : ∀ p x q, T.contradiction p → M.invariant p x →
    ¬ T.finished (M.view x) q

structure CertificateSpec {S : Signature} (T : Target S) (M : Machine S) : Prop where
  initial : ∀ p, T.source p → M.invariant p (M.init p) ∧ M.valid (M.init p)
  preserved : ∀ p x l z, M.invariant p x → M.update x l = some z →
    M.invariant p z ∧ M.valid z

structure OperationalSpec {S : Signature} (T : Target S) (M : Machine S) : Prop where
  compilation : CompilationSpec T M
  correspondence : CorrespondenceSpec T M
  progress : ProgressSpec T M
  certificate : CertificateSpec T M
  contradictionSource : ∀ p, T.contradiction p → T.source p

/-- The actual source edit is tied to a nonempty valid history. -/
structure GentzenSpec {S : Signature} (T : Target S) (M : Machine S) where
  selected : S.Source → S.State → S.Port → S.Source → S.Source → Prop
  sound : ∀ p x port before after, selected p x port before after →
    M.invariant p x ∧ T.edit before port after ∧
    (∃ q, T.infer before = some q ∧ T.infer after = some q) ∧
    ∃ (ls : List (Label S)) (z : S.State), ls ≠ [] ∧
      Trace T (M.view x) ls (M.view z) ∧ M.invariant p z ∧
      T.observeEdit (M.compile p) (M.view x) ls (M.view z) port before after
  covers : ∀ p x port before, M.invariant p x → T.owed (M.view x) port before →
    ∃ after, selected p x port before after

structure RankSpec {S : Signature} (M : Machine S) {Code : Type}
    (O : OrdinalAnalysis.Order Code) where
  quote : S.State → Code
  legal : ∀ x, M.valid x → O.legal (quote x)
  strict : ∀ p x l y, M.invariant p x → M.update x l = some y →
    O.before (quote y) (quote x)

/-- An independently selected contradiction driver; this is not a claim
that its code is PR or that all legal plays are this driver. -/
structure DriverSpec {S : Signature} (T : Target S) (M : Machine S) where
  choose : S.Source → Nat → S.State
  selectLabel : S.State → Label S
  runZero : ∀ p, choose p 0 = M.init p
  runStep : ∀ p n, T.contradiction p →
    M.update (choose p n) (selectLabel (choose p n)) = some (choose p (n+1))

structure CalibrationTarget {S : Signature} (A : Type) where
  lt : A → A → Prop
  ceiling : A
  attainedBy : A → S.Source → Prop

structure UpperCalibration {S : Signature} {Code A : Type}
    (O : OrdinalAnalysis.Order Code) (K : CalibrationTarget (S := S) A) where
  denote : Code → A
  below : ∀ a, O.legal a → K.lt (denote a) K.ceiling
  preserves : ∀ a b, O.legal a → O.legal b →
    O.before a b → K.lt (denote a) (denote b)

structure ExactCalibration {S : Signature} {Code A : Type}
    (T : Target S) (O : OrdinalAnalysis.Order Code) (K : CalibrationTarget (S := S) A)
    extends UpperCalibration O K where
  excludesLarger : ∀ a p, T.source p → K.attainedBy a p → K.lt a K.ceiling
  cofinal : ∀ a, K.lt a K.ceiling →
    ∃ b p, T.source p ∧ K.attainedBy b p ∧ (a = b ∨ K.lt a b)

/-- A genuine limit port must have actual updated children ordered and
cofinal in an independently specified interpretation. Its numerical
realization is a separate capability. -/
structure LimitSpec {S : Signature} (T : Target S) (M : Machine S)
    {Code A : Type} {O : OrdinalAnalysis.Order Code}
    (R : RankSpec M O) (K : CalibrationTarget (S := S) A)
    (U : UpperCalibration O K) (isLimitPort : S.View → S.Port → Prop)
    (replyBefore : S.Reply → S.Reply → Prop) where
  child : S.State → S.Port → S.Reply → S.State
  realized : ∀ p x port n, M.invariant p x → T.waiting (M.view x) port →
    isLimitPort (M.view x) port → T.legalReply (M.view x) port n ∧
    M.update x (.answer port n) = some (child x port n) ∧
    O.before (R.quote (child x port n)) (R.quote x)
  increasing : ∀ p x port m n, M.invariant p x → T.waiting (M.view x) port →
    isLimitPort (M.view x) port → replyBefore m n →
    K.lt (U.denote (R.quote (child x port m))) (U.denote (R.quote (child x port n)))
  cofinal : ∀ p x port a, M.invariant p x → T.waiting (M.view x) port →
    isLimitPort (M.view x) port → K.lt a (U.denote (R.quote x)) →
    ∃ n, a = U.denote (R.quote (child x port n)) ∨
      K.lt a (U.denote (R.quote (child x port n)))

/-- Exact codes for an independently fixed numerical presentation of a
function, separate from its type correctness and source proof. -/
structure FunctionRealization {A B : Type} (N : NumericABI)
    (encodeInput : A → Nat) (encodeOutput : B → Nat) (f : A → B) where
  index : Nat
  exact : N.check index = true ∧ ∀ a,
    N.denote index (encodeInput a) = encodeOutput (f a)

/-- Encoding of the actual machine boundary. No assumption that one
pairing represents every input shape; injectivity is explicit on compound
inputs whose collisions would undermine ownership or output comparison. -/
structure MachineEncoding (S : Signature) (Code : Type) where
  source : S.Source → Nat
  program : S.Program → Nat
  state : S.State → Nat
  view : S.View → Nat
  label : Label S → Nat
  result : Option S.State → Nat
  rank : Code → Nat
  updateInput : S.State → Label S → Nat
  compareInput : Code → Code → Nat
  chooseInput : S.Source → Nat → Nat
  labelInj : ∀ l r, label l = label r → l = r
  resultInj : ∀ a b, result a = result b → a = b
  updateInj : ∀ x y l r, updateInput x l = updateInput y r → x = y ∧ l = r
  compareInj : ∀ a b c d, compareInput a b = compareInput c d → a = c ∧ b = d

structure NumericalSpec {S : Signature} (M : Machine S)
    {Code : Type} {O : OrdinalAnalysis.Order Code} (R : RankSpec M O)
    (N : NumericABI) (E : MachineEncoding S Code)
    (less : Code → Code → Bool) where
  compareExact : ∀ a b, (less a b = true ↔ O.before a b)
  compile : FunctionRealization N E.source E.program M.compile
  init : FunctionRealization N E.source E.state M.init
  view : FunctionRealization N E.state E.view M.view
  update : FunctionRealization N
    (fun x : S.State × Label S => E.updateInput x.1 x.2)
    E.result (fun x => M.update x.1 x.2)
  quote : FunctionRealization N E.state E.rank R.quote
  compare : FunctionRealization N (fun x : Code × Code => E.compareInput x.1 x.2)
    (fun b => if b then 1 else 0) (fun x => less x.1 x.2)

structure NumericDriver {S : Signature} {T : Target S} {M : Machine S}
    (D : DriverSpec T M) {Code : Type}
    (N : NumericABI) (E : MachineEncoding S Code) where
  choose : FunctionRealization N
    (fun x : S.Source × Nat => E.chooseInput x.1 x.2) E.state (fun x => D.choose x.1 x.2)
  select : FunctionRealization N E.state E.label D.selectLabel

/-- Representations of actual predicates on specified numeric values.
Underlying symbol syntax/arity is fixed separately by the chosen base. -/
structure PredicateRealization {A : Type} (N : NumericABI)
    (encode : A → Nat) (P : A → Prop) where
  index : Nat
  exact : N.check index = true ∧ ∀ a, N.denote index (encode a) = 1 ↔ P a

/-- Object-formula/proof types and the checker are independently supplied.
There is no fixed arithmetic AST in this core. -/
structure WeakBasePresentation where
  Formula : Type
  Proof : Type
  checks : Proof → Formula → Bool
  proves : Proof → Formula → Prop
  checkExact : ∀ p f, checks p f = true ↔ proves p f

/-- The progress formula is an input from the fixed weak-base presentation,
not a freely changed conclusion inside the proof witness. -/
abbrev WeakBaseSpec (W : WeakBasePresentation) (progressFormula : W.Formula) :=
  ObjectProof W.checks progressFormula

/-- Length/cost bounds concern a specified admissible history relation and
literal resource counter, rather than a rank alone. -/
structure AccountingSpec {S : Signature} (T : Target S)
    (cost : List (Label S) → Nat) (admissible : Nat → S.View → List (Label S) → S.View → Prop) where
  bound : Nat → Nat
  upper : ∀ n x ls y, Trace T x ls y → admissible n x ls y → cost ls ≤ bound n

structure SharpAccounting {S : Signature} {T : Target S}
    {cost : List (Label S) → Nat}
    {admissible : Nat → S.View → List (Label S) → S.View → Prop}
    (A : AccountingSpec T cost admissible) : Prop where
  attained : ∀ n, ∃ x ls y, Trace T x ls y ∧ admissible n x ls y ∧ cost ls = A.bound n

/-- The same accounting contract for independently specified finite
histories (which may carry explicit resource states beyond labels). -/
structure HistoryAccounting {Input History : Type}
    (admitted : Input → History → Prop) (cost : History → Nat) where
  bound : Input → Nat
  upper : ∀ n h, admitted n h → cost h ≤ bound n

structure SharpHistoryAccounting {Input History : Type}
    {admitted : Input → History → Prop} {cost : History → Nat}
    (A : HistoryAccounting admitted cost) : Prop where
  attained : ∀ n, ∃ h, admitted n h ∧ cost h = A.bound n

/-- Arity qualification is independent of an extensional function law. -/
structure AritySpec (arity : Nat → Nat) (codes : List Nat) (expected : Nat) : Prop where
  exact : ∀ i ∈ codes, arity i = expected

/-- A literal primitive symbol's arity, checker acceptance and exact
numerical meaning on a supplied typed input encoding. -/
structure PrimitivePredicate {A : Type}
    (check : Nat → Bool) (arity : Nat → Nat) (primitive : Nat → List Nat → Nat)
    (args : A → List Nat) (P : A → Prop) (v : Nat) where
  index : Nat
  expectedArity : Nat
  checked : check index = true ∧ arity index = expectedArity
  inputArity : ∀ a, (args a).length = expectedArity
  exact : ∀ a, primitive index (args a) = v ↔ P a

structure PrimitiveFunction {A : Type}
    (check : Nat → Bool) (arity : Nat → Nat) (primitive : Nat → List Nat → Nat)
    (args : A → List Nat) (f : A → Nat) where
  index : Nat
  expectedArity : Nat
  checked : check index = true ∧ arity index = expectedArity
  inputArity : ∀ a, (args a).length = expectedArity
  exact : ∀ a, primitive index (args a) = f a

structure LinearSpec {Code : Type} (O : OrdinalAnalysis.Order Code) : Prop where
  trans : ∀ a b c, O.legal a → O.legal b → O.legal c →
    O.before a b → O.before b c → O.before a c
  comparable : ∀ a b, O.legal a → O.legal b → a = b ∨ O.before a b ∨ O.before b a

structure OrderEmbedding {Code TargetCode : Type}
    (O : OrdinalAnalysis.Order Code) (L : OrdinalAnalysis.Order TargetCode) where
  map : Code → TargetCode
  legal : ∀ a, O.legal a → L.legal (map a)
  injective : ∀ a b, O.legal a → O.legal b → map a = map b → a = b
  exact : ∀ a b, O.legal a → O.legal b →
    (O.before a b ↔ L.before (map a) (map b))

/-- Canonical zero at actual successful termination is optional. -/
structure TerminalZero {S : Signature} (T : Target S) (M : Machine S)
    {Code : Type} {O : OrdinalAnalysis.Order Code} (R : RankSpec M O)
    (zero : Code) : Prop where
  legalZero : O.legal zero
  least : ∀ z, O.legal z → ¬ O.before z zero
  terminal : ∀ p x q, M.invariant p x → T.finished (M.view x) q →
    R.quote x = zero

/-- A fixed all-moves root can be accessible without asserting that
arbitrary malformed states are accessible. -/
structure RootedAccessibility {State : Type}
    (step : State → State → Prop) (root : State) : Prop where
  accessible : Acc step root

/-- A typed programme syntax may carry unary/binary arity in its type
rather than a numerical parser. Exact denotation is still explicit. -/
structure TypedNumericalOrder {Code : Type} (O : OrdinalAnalysis.Order Code)
    (Program : Nat → Type) (eval : (n : Nat) → Program n → (Fin n → Nat) → Nat)
    (encode : Code → Nat) where
  legalProgram : Program 1
  compareProgram : Program 2
  legalExact : ∀ x, eval 1 legalProgram (fun _ => encode x) = 1 ↔ O.legal x
  compareExact : ∀ x y, O.legal x → O.legal y →
    (eval 2 compareProgram (fun i => if i.val = 0 then encode x else encode y) = 1 ↔ O.before x y)

end OrdinalAnalysis.Operational
