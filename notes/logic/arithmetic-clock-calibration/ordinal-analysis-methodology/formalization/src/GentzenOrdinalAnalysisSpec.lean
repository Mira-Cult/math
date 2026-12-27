import Lean

/-! Review draft. The target and weak base are independently fixed, not supplied by the analyzer. -/
set_option autoImplicit false

namespace Gentzen.AnalysisSpec

inductive Label where
  | quiet (arm : Nat)
  | answer (port reply : Nat)
  deriving DecidableEq

/-- An agreement about *what* is to be analysed, not a witness that it is. 
All Nat objects have independently specified effective encodings. -/
structure Target where
  source : Nat → Prop
  contradiction : Nat → Prop
  infer : Nat → Option Nat
  ordinaryWitness : ∃ p q, source p ∧ infer p = some q
  /-- These are the actual chosen runtime, query protocol and source relation. -/
  typed : Nat → Nat → Prop
  enters : Nat → Nat → Prop
  step : Nat → Label → Nat → Prop
  waiting : Nat → Nat → Prop
  owns : Nat → Nat → Nat → Prop
  legalReply : Nat → Nat → Nat → Prop
  finished : Nat → Nat → Prop
  belongs : Nat → Nat → Prop
  consumed : Nat → Nat → Prop
  /-- Indep. source edit relation: (before, immutable occurrence, after). -/
  edit : Nat → Nat → Nat → Prop
  /-- Which edit/terminal observations the chosen source strategy demands. -/
  owed : Nat → Nat → Nat → Prop
  normal : Nat → Nat → Prop
  /-- Independent same-history semantics, not equality of endpoint prices. -/
  observeEdit : Nat → Nat → List Label → Nat → Nat → Nat → Nat → Prop

/-- Actual same-launch path. No empty path can discharge an edit observation. -/
inductive Trace (T : Target) : Nat → List Label → Nat → Prop where
  | nil (x : Nat) : Trace T x [] x
  | cons {x y z : Nat} {l : Label} {ls : List Label} :
      T.step x l y → Trace T y ls z → Trace T x (l::ls) z

/-- Exact numerical encoding furnished by the approved target ABI. -/
structure ABI where
  updateInput : Nat → Label → Nat
  chooseInput : Nat → Nat → Nat
  compareInput : Nat → Nat → Nat
  result : Option Nat → Nat
  encodeLabel : Label → Nat
  labelInj : ∀ {l r}, encodeLabel l = encodeLabel r → l = r
  updateInj : ∀ {x y l l'}, updateInput x l = updateInput y l' → x = y ∧ l = l'
  compareInj : ∀ {a b u v}, compareInput a b = compareInput u v → a = u ∧ b = v
  resultInj : ∀ {a b}, result a = result b → a = b

/-- Fixed object syntax, not host Prop and not a caller-supplied conclusion. -/
inductive Term where
  | v (index : Nat)
  | n (value : Nat)
  | app (symbol : Nat) (args : List Term)
  deriving Repr

inductive Formula where
  | equal (a b : Term)
  | both (p q : Formula)
  | implies (p q : Formula)
  | all (p : Formula)
  | truth
  deriving Repr

/-- The standard PR term symbols and actual target's numerical recognizers.
The semantic laws in WeakBasePresentation prevent these symbols from silently
denoting a different compiler, transition relation, source or bad roof. -/
structure Symbols where
  pair : Nat
  someCode : Nat
  successor : Nat
  source : Nat
  bad : Nat
  terminal : Nat
  actual : Nat
  valid : Nat

structure FunctionCodes where
  run : Nat
  compile : Nat
  init : Nat
  update : Nat
  decode : Nat
  select : Nat
  quote : Nat
  compare : Nat

/-- Literal challenge sentence: ∀ p n, bad(p) → initial state equation,
next-state equation, valid code, actual target edge, strict decrease and
no terminal. The approved PRA kernel, not this module, checks derivations. -/
def progressFormula (s : Symbols) (f : FunctionCodes) : Formula :=
  let p := Term.v 1
  let n := Term.v 0
  let app (i : Nat) (x : Term) := Term.app i [x]
  let pair (x y : Term) := Term.app s.pair [x,y]
  let cur := app f.run (pair p n)
  let nxt := app f.run (pair p (app s.successor n))
  let dec := app f.decode cur
  let dec' := app f.decode nxt
  let q := app f.quote cur
  let q' := app f.quote nxt
  let event := app f.select cur
  let cmp := app f.compare (pair q' q)
  let one (x : Term) := Formula.equal x (.n 1)
  let checks : List Formula :=
    [one (app s.source p),
     .equal (app f.run (pair p (.n 0))) (app f.init p),
     .equal (app f.update (pair cur event)) (app s.someCode nxt),
     one (app s.valid q),
     one (Term.app s.actual [app f.compile p,dec,event,dec']),
     one cmp]
  .all (.all (.implies (one (app s.bad p)) (checks.foldr Formula.both
    (.equal (app s.terminal dec) (.n 0)))))

theorem progressIsNotPlaceholder (s : Symbols) (f : FunctionCodes) :
    progressFormula s f ≠ .truth := by
  intro h
  cases h

/-- This is a fixed trusted dependency for an instantiation, not something an
analyzer may implement by saying that its requested sentence is provable.
In the PRA instantiation, named replay must point to the actual PRA parser,
primitive recursion checker, proof checker, and corresponding proof relation.
Lean can check ABI correspondence below; it cannot attest that an arbitrarily
chosen checker merits the external name "PRA". -/
structure WeakBase (T : Target) where
  abi : ABI
  symbols : Symbols
  prCheck : Nat → Bool
  prArity : Nat → Nat
  prDenote : Nat → Nat → Nat
  primitive : Nat → List Nat → Nat
  formulaCode : Formula → Nat
  formulaCodeInj : ∀ {a b}, formulaCode a = formulaCode b → a = b
  proves : Nat → Formula → Prop
  checkProof : Nat → Nat → Bool
  checkExact : ∀ p φ, checkProof p (formulaCode φ) = true ↔ proves p φ

/-- All object-level symbols are assumed the independently selected base
presentation. These equations are checked against the actual target, not a
retrospectively weakened observer. -/
structure WeakBasePresentation (T : Target) (W : WeakBase T) where
  checkedSymbols : ∀ (i j : Nat), (i,j) ∈
    [(W.symbols.pair,2),(W.symbols.someCode,1),(W.symbols.successor,1),
     (W.symbols.source,1),(W.symbols.bad,1),(W.symbols.terminal,1),
     (W.symbols.actual,4),(W.symbols.valid,1)] →
    W.prCheck i = true ∧ W.prArity i = j
  pair : Nat → Nat → Nat
  pairCompare : ∀ a b, pair a b = W.abi.compareInput a b
  pairRun : ∀ p n, pair p n = W.abi.chooseInput p n
  pairUpdate : ∀ x l, pair x (W.abi.encodeLabel l) = W.abi.updateInput x l
  primitivePair : ∀ a b, W.primitive W.symbols.pair [a,b] = pair a b
  primitiveSome : ∀ a, W.primitive W.symbols.someCode [a] = W.abi.result (some a)
  primitiveSucc : ∀ n, W.primitive W.symbols.successor [n] = n+1
  unarySymbol : ∀ i x, W.prCheck i = true → W.prArity i = 1 →
    W.primitive i [x] = W.prDenote i x
  source : ∀ p, W.primitive W.symbols.source [p] = 1 ↔ T.source p
  bad : ∀ p, W.primitive W.symbols.bad [p] = 1 ↔ T.contradiction p
  terminal : ∀ x, W.primitive W.symbols.terminal [x] = 0 ↔ ∀ q, ¬ T.finished x q
  actual : ∀ b x l y, W.primitive W.symbols.actual [b,x,W.abi.encodeLabel l,y] = 1 ↔
    T.belongs b x ∧ T.step x l y

/-- Run edges are synchronized; owners are indexed by current state, never by
printed formula or port number alone. Source completeness is not an input subset
that the analyzer may choose after seeing which examples pass. -/
structure Operational (T : Target) where
  compile : Nat → Nat
  init : Nat → Nat
  view : Nat → Nat
  update : Nat → Label → Option Nat
  choose : Nat → Nat → Nat
  valid : Nat → Prop
  invariant : Nat → Nat → Prop
  contradictionSource : ∀ p, T.contradiction p → T.source p
  sourceTotal : ∀ p, T.source p →
    T.typed p (compile p) ∧ T.enters (compile p) (view (init p)) ∧
    T.belongs (compile p) (view (init p)) ∧ invariant p (init p) ∧ valid (init p)
  actual : ∀ p x, invariant p x → T.belongs (compile p) (view x)
  /-- Every actual selected quiet step, and every legal reply to the actual pending
  port, has a matching update. No completeness for invented/stale replies. -/
  completeStep : ∀ p x l s, invariant p x → T.step (view x) l s →
    ∃ z, update x l = some z ∧ invariant p z ∧ valid z ∧ view z = s
  noInventedStep : ∀ p x l z, invariant p x → update x l = some z →
    T.step (view x) l (view z) ∧ invariant p z ∧ valid z
  noFakeReply : ∀ p x port n s, invariant p x → T.step (view x) (.answer port n) s →
    T.waiting (view x) port ∧ T.owns (compile p) (view x) port ∧
    T.legalReply (view x) port n ∧ ¬ T.consumed (view x) port ∧ T.consumed s port
  keepsConsumed : ∀ p x l s port, invariant p x → T.step (view x) l s →
    T.consumed (view x) port → T.consumed s port
  allReplies : ∀ p x port n, invariant p x → T.waiting (view x) port →
    T.legalReply (view x) port n → ∃ s, T.step (view x) (.answer port n) s
  progress : ∀ p x, invariant p x →
    (∃ i z, T.step (view x) (.quiet i) z) ∨ (∃ port, T.waiting (view x) port) ∨
    (∃ q, T.finished (view x) q)
  terminal : ∀ p x q, invariant p x → T.finished (view x) q →
    T.normal p q ∧ T.infer p = T.infer q
  contradictionTerminal : ∀ p x q, T.contradiction p → invariant p x → ¬ T.finished (view x) q

/-- Lawful actual finite source edit, on an independently specified occurrence.
A trace is checked from its initial state, not validated by its endpoint alone.
Nonempty means a source-visible transition; the physical projection may stutter. -/
structure Gentzen (T : Target) (O : Operational T) where
  selected : Nat → Nat → Nat → Nat → Nat → Prop
  sound : ∀ p x port before after, selected p x port before after →
    O.invariant p x ∧ T.edit before port after ∧
    (∃ q, T.infer before = some q ∧ T.infer after = some q) ∧
    ∃ (ls : List Label) (z : Nat), ls ≠ [] ∧ Trace T (O.view x) ls (O.view z) ∧ O.invariant p z ∧
      T.observeEdit (O.compile p) (O.view x) ls (O.view z) port before after
  covers : ∀ p x port before, O.invariant p x → T.owed (O.view x) port before →
    ∃ after, selected p x port before after

/-- A conventional order need not occur in executable certificates. Even if a
weak-base proof is available, a stronger metatheory proves genuine well-foundedness. -/
structure Quantitative (T : Target) (W : WeakBase T) (O : Operational T) where
  ordCode : Nat → Prop
  code : Nat → Nat
  less : Nat → Nat → Bool
  zero : Nat
  codeOK : ∀ x, O.valid x → ordCode (code x)
  wf : WellFounded (fun a b : {z : Nat // ordCode z} => less a.val b.val = true)
  strict : ∀ p x l z, O.invariant p x → O.update x l = some z →
    less (code z) (code x) = true
  zeroOK : ordCode zero
  zeroLeast : ∀ z, ordCode z → less z zero = false
  /-- These are exportable finite syntax for the exact arithmetized functions. -/
  fn : FunctionCodes
  abi : WeakBasePresentation T W
  exactValid : ∀ c, W.primitive W.symbols.valid [c] = 1 ↔ ordCode c
  arityOne : ∀ i ∈ [fn.run,fn.compile,fn.init,fn.update,fn.decode,fn.select,fn.quote,fn.compare],
    W.prArity i = 1
  compilePR : W.prCheck fn.compile = true ∧ ∀ p, W.prDenote fn.compile p = O.compile p
  initPR : W.prCheck fn.init = true ∧ ∀ p, W.prDenote fn.init p = O.init p
  updatePR : W.prCheck fn.update = true ∧ ∀ x l,
    W.prDenote fn.update (W.abi.updateInput x l) = W.abi.result (O.update x l)
  decodePR : W.prCheck fn.decode = true ∧ ∀ x, W.prDenote fn.decode x = O.view x
  quotePR : W.prCheck fn.quote = true ∧ ∀ x, W.prDenote fn.quote x = code x
  comparePR : W.prCheck fn.compare = true ∧ ∀ a b,
    W.prDenote fn.compare (W.abi.compareInput a b) = (if less a b then 1 else 0)
  /-- Bounded primitive recursion relates the exact coded driver to O. The next
  state selection here denotes the fixed contradiction recipe (including its own
  permitted reply policy), not total normalization by general evaluation. -/
  selectLabel : Nat → Label
  selectPR : W.prCheck fn.select = true ∧ ∀ x,
    W.prDenote fn.select x = W.abi.encodeLabel (selectLabel x)
  runPR : W.prCheck fn.run = true ∧ ∀ p n,
    W.prDenote fn.run (W.abi.chooseInput p n) = O.choose p n
  runZero : ∀ p, O.choose p 0 = O.init p
  runStep : ∀ p n, T.contradiction p →
    O.update (O.choose p n) (selectLabel (O.choose p n)) = some (O.choose p (n+1))
  proofCode : Nat
  proofOK : W.checkProof proofCode
    (W.formulaCode (progressFormula W.symbols fn)) = true

structure OrdinalAnalysisCore (T : Target) (W : WeakBase T) where
  operational : Operational T
  quantitative : Quantitative T W operational

structure OrdinalAnalysisSpec (T : Target) (W : WeakBase T)
    extends OrdinalAnalysisCore T W where
  gentzen : Gentzen T operational

/-- Optional choice of *canonical* zero, possibly after a charged epilogue. -/
def CanonicalTerminalZero {T : Target} {W : WeakBase T} (S : OrdinalAnalysisCore T W) : Prop :=
  ∀ p x q, S.operational.invariant p x → T.finished (S.operational.view x) q →
    S.quantitative.code x = S.quantitative.zero

/-- Optional comparison uses an independently specified conventional ordering.
"Exact" additionally fixes what counts as target-provability lower evidence. -/
structure CalibrationTarget (A : Type) where
  lt : A → A → Prop
  ceiling : A
  /-- Independently pinned: e.g., p proves WF of the PR well-order of value a. -/
  attainedBy : A → Nat → Prop

structure UpperCalibration {T : Target} {W : WeakBase T}
    (S : OrdinalAnalysisCore T W) {A : Type} (K : CalibrationTarget A) where
  denote : Nat → A
  below : ∀ a, S.quantitative.ordCode a → K.lt (denote a) K.ceiling
  preserves : ∀ a b, S.quantitative.ordCode a → S.quantitative.ordCode b →
    S.quantitative.less a b = true → K.lt (denote a) (denote b)

structure ExactCalibration {T : Target} {W : WeakBase T}
    (S : OrdinalAnalysisCore T W) {A : Type} (K : CalibrationTarget A)
    extends UpperCalibration S K where
  excludesLarger : ∀ a p, T.source p → K.attainedBy a p → K.lt a K.ceiling
  cofinal : ∀ a, K.lt a K.ceiling →
    ∃ b p, T.source p ∧ K.attainedBy b p ∧ (a = b ∨ K.lt a b)

/-- Optional genuine-limit statement. The independently declared limit ports
are not all reply sites. The chosen child is the *actual updated state*. -/
structure LimitCalibration {T : Target} {W : WeakBase T}
    (S : OrdinalAnalysisCore T W) {A : Type} (K : CalibrationTarget A)
    (U : UpperCalibration S K) (isLimitPort : Nat → Nat → Prop) where
  child : Nat → Nat → Nat → Nat
  childIndex : Nat
  childPR : W.prCheck childIndex = true ∧ ∀ x port n,
    W.prDenote childIndex (W.abi.chooseInput x (W.abi.chooseInput port n)) = child x port n
  realized : ∀ p x port n, S.operational.invariant p x →
    T.waiting (S.operational.view x) port → isLimitPort (S.operational.view x) port →
    T.legalReply (S.operational.view x) port n ∧
      S.operational.update x (.answer port n) = some (child x port n) ∧
      S.quantitative.less (S.quantitative.code (child x port n)) (S.quantitative.code x) = true
  increasing : ∀ p x port m n, S.operational.invariant p x →
    T.waiting (S.operational.view x) port → isLimitPort (S.operational.view x) port → m < n →
    K.lt (U.denote (S.quantitative.code (child x port m)))
      (U.denote (S.quantitative.code (child x port n)))
  fundamental : ∀ p x port a, S.operational.invariant p x →
    T.waiting (S.operational.view x) port → isLimitPort (S.operational.view x) port →
    K.lt a (U.denote (S.quantitative.code x)) →
    ∃ n, a = U.denote (S.quantitative.code (child x port n)) ∨
      K.lt a (U.denote (S.quantitative.code (child x port n)))

/-- Fixed separate target notation, independently known to be a PR linear
well-order on its legal codes. Linearization is a theorem, not an input alias. -/
structure LinearNotation {T : Target} (W : WeakBase T) where
  domain : Nat → Prop
  before : Nat → Nat → Bool
  domainIndex : Nat
  compareIndex : Nat
  domainPR : W.prCheck domainIndex = true ∧ ∀ a, W.prDenote domainIndex a = 1 ↔ domain a
  comparePR : W.prCheck compareIndex = true ∧ ∀ a b,
    W.prDenote compareIndex (W.abi.compareInput a b) = (if before a b then 1 else 0)
  trans : ∀ a b c, domain a → domain b → domain c →
    before a b = true → before b c = true → before a c = true
  linear : ∀ a b, domain a → domain b → a = b ∨ before a b = true ∨ before b a = true
  wf : WellFounded (fun a b : {z : Nat // domain z} => before a.val b.val = true)

/-- Full order-embedding is stronger than preservation of actual descent.
A partial Bill order need not admit this until it has a chosen linearization. -/
structure ConventionalEmbedding {T : Target} {W : WeakBase T}
    (S : OrdinalAnalysisCore T W) (L : LinearNotation W) where
  code : Nat → Nat
  codeIndex : Nat
  codePR : W.prCheck codeIndex = true ∧ ∀ x, W.prDenote codeIndex x = code x
  legal : ∀ a, S.quantitative.ordCode a → L.domain (code a)
  injective : ∀ a b, S.quantitative.ordCode a → S.quantitative.ordCode b →
    code a = code b → a = b
  comparison : ∀ a b, S.quantitative.ordCode a → S.quantitative.ordCode b →
    (S.quantitative.less a b = true ↔ L.before (code a) (code b) = true)

theorem mainDescent {T : Target} {W : WeakBase T} (S : OrdinalAnalysisCore T W)
    {p : Nat} (bad : T.contradiction p) :
    ∀ n, S.quantitative.ordCode (S.quantitative.code (S.operational.choose p n)) ∧
      S.quantitative.less (S.quantitative.code (S.operational.choose p (n+1)))
        (S.quantitative.code (S.operational.choose p n)) = true := by
  have inv : ∀ n, S.operational.invariant p (S.operational.choose p n) ∧
      S.operational.valid (S.operational.choose p n) := by
    intro n
    induction n with
    | zero =>
      rw [S.quantitative.runZero]
      have h := S.operational.sourceTotal p (S.operational.contradictionSource p bad)
      exact h.2.2.2
    | succ n ih =>
      exact (S.operational.noInventedStep _ _ _ _ ih.1 (S.quantitative.runStep p n bad)).2
  intro n
  exact ⟨S.quantitative.codeOK _ (inv n).2,
    S.quantitative.strict _ _ _ _ (inv n).1 (S.quantitative.runStep p n bad)⟩

theorem noContradiction {T : Target} {W : WeakBase T} (S : OrdinalAnalysisCore T W)
    {p : Nat} : ¬ T.contradiction p := by
  intro bad
  let Q := S.quantitative
  let x (n : Nat) : {z : Nat // Q.ordCode z} :=
    ⟨Q.code (S.operational.choose p n), (mainDescent S bad n).1⟩
  have down (n : Nat) : Q.less (x (n+1)).val (x n).val = true :=
    (mainDescent S bad n).2
  have none {z : {a : Nat // Q.ordCode a}}
      (acc : Acc (fun a b : {a : Nat // Q.ordCode a} => Q.less a.val b.val = true) z) :
      ∀ n, x n = z → False := by
    induction acc with
    | intro z _ ih =>
      intro n e
      exact ih (x (n+1)) (e ▸ down n) (n+1) rfl
  exact none (Q.wf.apply (x 0)) 0 rfl

#print axioms progressIsNotPlaceholder
#print axioms mainDescent
#print axioms noContradiction

end Gentzen.AnalysisSpec
