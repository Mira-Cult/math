import GentzenOrdinalAnalysisSpec

set_option autoImplicit false
set_option warningAsError true

namespace Gentzen.AnalysisSpec.Capability

/-- Unproved common ABI. Capability records can be inhabited independently,
but can only be combined for exactly the same machine and target. -/
structure Machine where
  compile : Nat → Nat
  init : Nat → Nat
  view : Nat → Nat
  update : Nat → Label → Option Nat
  invariant : Nat → Nat → Prop
  valid : Nat → Prop

def Machine.ofOperational {T : Target} (O : Operational T) : Machine :=
  ⟨O.compile,O.init,O.view,O.update,O.invariant,O.valid⟩

structure SourceSpec (T : Target) where
  check : Nat → Bool
  exactCheck : ∀ p, check p = true ↔ T.source p
  admitted : ∃ p q, T.source p ∧ T.infer p = some q

structure CompilationSpec (T : Target) (M : Machine) : Prop where
  total : ∀ p, T.source p → T.typed p (M.compile p) ∧ T.enters (M.compile p) (M.view (M.init p))

/-- Exact role/occurrence effects and valid query traces are provided
by the fixed Target, not inferred from a standalone output. -/
structure CorrespondenceSpec (T : Target) (M : Machine) : Prop where
  actual : ∀ p x, M.invariant p x → T.belongs (M.compile p) (M.view x)
  forward : ∀ p x l y, M.invariant p x → M.update x l = some y → T.step (M.view x) l (M.view y)
  complete : ∀ p x l y, M.invariant p x → T.step (M.view x) l y →
    ∃ z, M.update x l = some z ∧ M.view z = y
  noFakeReply : ∀ p x port n y, M.invariant p x → T.step (M.view x) (.answer port n) y →
    T.waiting (M.view x) port ∧ T.owns (M.compile p) (M.view x) port ∧
    T.legalReply (M.view x) port n ∧ ¬ T.consumed (M.view x) port ∧ T.consumed y port
  keepsConsumed : ∀ p x l y port, M.invariant p x → T.step (M.view x) l y →
    T.consumed (M.view x) port → T.consumed y port
  allReplies : ∀ p x port n, M.invariant p x → T.waiting (M.view x) port →
    T.legalReply (M.view x) port n → ∃ y, T.step (M.view x) (.answer port n) y

structure ProgressSpec (T : Target) (M : Machine) : Prop where
  progress : ∀ p x, M.invariant p x →
    (∃ i y, T.step (M.view x) (.quiet i) y) ∨
    (∃ port, T.waiting (M.view x) port) ∨ (∃ q, T.finished (M.view x) q)
  terminal : ∀ p x q, M.invariant p x → T.finished (M.view x) q →
    T.normal p q ∧ T.infer p = T.infer q
  badTerminal : ∀ p x q, T.contradiction p → M.invariant p x → ¬ T.finished (M.view x) q

structure CertificateSpec (T : Target) (M : Machine) : Prop where
  initial : ∀ p, T.source p → M.invariant p (M.init p) ∧ M.valid (M.init p)
  preserved : ∀ p x l z, M.invariant p x → M.update x l = some z → M.invariant p z ∧ M.valid z

structure RankABI where
  domain : Nat → Prop
  quote : Nat → Nat
  less : Nat → Nat → Bool

structure DescentSpec (M : Machine) (Q : RankABI) : Prop where
  legal : ∀ x, M.valid x → Q.domain (Q.quote x)
  strict : ∀ p x l y, M.invariant p x → M.update x l = some y → Q.less (Q.quote y) (Q.quote x) = true
  wf : WellFounded (fun a b : {z : Nat // Q.domain z} => Q.less a.val b.val = true)

/-- The numerical layer needs a checked PR syntax interpretation, not any
object theory or proof checker. The latter can be attached later. -/
structure NumericABI where
  abi : ABI
  prCheck : Nat → Bool
  prDenote : Nat → Nat → Nat

def NumericABI.ofWeakBase {T : Target} (W : WeakBase T) : NumericABI :=
  ⟨W.abi,W.prCheck,W.prDenote⟩

/-- Numerical next-step qualification can be proven even without a complete
object weak-base theorem or exact ordinal calibration. -/
structure NumericalSpec (W : NumericABI) (M : Machine) (Q : RankABI) where
  number : FunctionCodes
  exactCompile : W.prCheck number.compile = true ∧ ∀ x, W.prDenote number.compile x = M.compile x
  exactInit : W.prCheck number.init = true ∧ ∀ x, W.prDenote number.init x = M.init x
  exactView : W.prCheck number.decode = true ∧ ∀ x, W.prDenote number.decode x = M.view x
  exactUpdate : W.prCheck number.update = true ∧ ∀ x l,
    W.prDenote number.update (W.abi.updateInput x l) = W.abi.result (M.update x l)
  exactQuote : W.prCheck number.quote = true ∧ ∀ x, W.prDenote number.quote x = Q.quote x
  exactCompare : W.prCheck number.compare = true ∧ ∀ a b,
    W.prDenote number.compare (W.abi.compareInput a b) = (if Q.less a b then 1 else 0)

/-- This claims an actual object derivation at the independently fixed
PRA presentation, not just a hosted proof of the corresponding Lean theorem. -/
structure WeakBaseSpec {T : Target} (W : WeakBase T) (f : FunctionCodes) where
  presentation : WeakBasePresentation T W
  proofCode : Nat
  archivedProof : W.checkProof proofCode (W.formulaCode (progressFormula W.symbols f)) = true

structure GentzenSpec (T : Target) (M : Machine) where
  selected : Nat → Nat → Nat → Nat → Nat → Prop
  sound : ∀ p x port before after, selected p x port before after →
    M.invariant p x ∧ T.edit before port after ∧
    (∃ q, T.infer before = some q ∧ T.infer after = some q) ∧
    ∃ (ls : List Label) (z : Nat), ls ≠ [] ∧ Trace T (M.view x) ls (M.view z) ∧ M.invariant p z ∧
      T.observeEdit (M.compile p) (M.view x) ls (M.view z) port before after
  covers : ∀ p x port before, M.invariant p x → T.owed (M.view x) port before →
    ∃ after, selected p x port before after

/-- A true wait family as independent capability. No global compile proof,
PRA proof or exact lower-bound theorem is a prerequisite of this record. -/
structure LimitSpec (T : Target) (M : Machine) (Q : RankABI) (W : NumericABI)
    {A : Type} (lt : A → A → Prop) (denote : Nat → A) (isLimitPort : Nat → Nat → Prop) where
  child : Nat → Nat → Nat → Nat
  childIndex : Nat
  childPR : W.prCheck childIndex = true ∧ ∀ x port n,
    W.prDenote childIndex (W.abi.chooseInput x (W.abi.chooseInput port n)) = child x port n
  realized : ∀ p x port n, M.invariant p x → T.waiting (M.view x) port →
    isLimitPort (M.view x) port → T.legalReply (M.view x) port n ∧
    M.update x (.answer port n) = some (child x port n) ∧
    Q.less (Q.quote (child x port n)) (Q.quote x) = true
  increasing : ∀ p x port m n, M.invariant p x → T.waiting (M.view x) port →
    isLimitPort (M.view x) port → m < n →
    lt (denote (Q.quote (child x port m))) (denote (Q.quote (child x port n)))
  cofinal : ∀ p x port a, M.invariant p x → T.waiting (M.view x) port →
    isLimitPort (M.view x) port → lt a (denote (Q.quote x)) →
    ∃ n, a = denote (Q.quote (child x port n)) ∨ lt a (denote (Q.quote (child x port n)))

theorem compileOf {T : Target} (O : Operational T) : CompilationSpec T (.ofOperational O) :=
  ⟨fun p h => ⟨(O.sourceTotal p h).1,(O.sourceTotal p h).2.1⟩⟩

theorem correspondenceOf {T : Target} (O : Operational T) : CorrespondenceSpec T (.ofOperational O) :=
  ⟨O.actual,fun p x l y inv upd => (O.noInventedStep p x l y inv upd).1,
    fun p x l y inv edge => by
      obtain ⟨z,step,_,_,view⟩ := O.completeStep p x l y inv edge
      exact ⟨z,step,view⟩,
    O.noFakeReply,O.keepsConsumed,O.allReplies⟩

theorem progressOf {T : Target} (O : Operational T) : ProgressSpec T (.ofOperational O) :=
  ⟨O.progress,O.terminal,O.contradictionTerminal⟩

theorem certificateOf {T : Target} (O : Operational T) : CertificateSpec T (.ofOperational O) :=
  ⟨fun p h => (O.sourceTotal p h).2.2.2,
    fun p x l z h e => (O.noInventedStep p x l z h e).2⟩

def rankOf {T : Target} {W : WeakBase T} (S : OrdinalAnalysisCore T W) : RankABI :=
  ⟨S.quantitative.ordCode,S.quantitative.code,S.quantitative.less⟩

theorem descentOf {T : Target} {W : WeakBase T} (S : OrdinalAnalysisCore T W) :
    DescentSpec (.ofOperational S.operational) (rankOf S) :=
  ⟨S.quantitative.codeOK,S.quantitative.strict,S.quantitative.wf⟩

def sourceOf {T : Target} {W : WeakBase T} (S : OrdinalAnalysisCore T W) : SourceSpec T :=
  ⟨fun p => W.primitive W.symbols.source [p] == 1,
    fun p => beq_iff_eq.trans (S.quantitative.abi.source p),T.ordinaryWitness⟩

def numericalOf {T : Target} {W : WeakBase T} (S : OrdinalAnalysisCore T W) :
    NumericalSpec (.ofWeakBase W) (.ofOperational S.operational) (rankOf S) :=
  ⟨S.quantitative.fn,S.quantitative.compilePR,S.quantitative.initPR,S.quantitative.decodePR,
    S.quantitative.updatePR,S.quantitative.quotePR,S.quantitative.comparePR⟩

def weakBaseOf {T : Target} {W : WeakBase T} (S : OrdinalAnalysisCore T W) :
    WeakBaseSpec W S.quantitative.fn :=
  ⟨S.quantitative.abi,S.quantitative.proofCode,S.quantitative.proofOK⟩

def limitOf {T : Target} {W : WeakBase T} {A : Type} {K : CalibrationTarget A}
    {S : OrdinalAnalysisCore T W} {U : UpperCalibration S K} {isLimitPort : Nat → Nat → Prop}
    (L : LimitCalibration S K U isLimitPort) :
    LimitSpec T (.ofOperational S.operational) (rankOf S) (.ofWeakBase W) K.lt U.denote isLimitPort :=
  ⟨L.child,L.childIndex,L.childPR,L.realized,L.increasing,L.fundamental⟩

def gentzenOf {T : Target} {W : WeakBase T} (S : OrdinalAnalysisSpec T W) :
    GentzenSpec T (.ofOperational S.operational) :=
  ⟨S.gentzen.selected,S.gentzen.sound,S.gentzen.covers⟩

/-- Statements about named fixed theories and fragment/coding, not
automatically inherited from an analysis through axiomatic similarity. -/
structure Theory where
  proves : Nat → Nat → Prop

structure ConservationSpec (strong weak : Theory) (fragment : Nat → Prop) : Prop where
  keeps : ∀ d φ, fragment φ → strong.proves d φ → ∃ e, weak.proves e φ

structure ReflectionSpec (theory : Theory) (fragment trueInFixedModel : Nat → Prop) : Prop where
  reflects : ∀ d φ, fragment φ → theory.proves d φ → trueInFixedModel φ

/-- A machine-indexed honest matrix row, with absent capabilities left empty.
Larger conventional/WeakBase/Limit/Conservation claims keep their additional
independent target parameters, rather than becoming Boolean checkboxes here. -/
structure Row (T : Target) (M : Machine) (Q : RankABI) where
  source : Option (SourceSpec T) := none
  compile : Option (PLift (CompilationSpec T M)) := none
  correspondence : Option (PLift (CorrespondenceSpec T M)) := none
  progress : Option (PLift (ProgressSpec T M)) := none
  certificate : Option (PLift (CertificateSpec T M)) := none
  descent : Option (PLift (DescentSpec M Q)) := none
  gentzen : Option (GentzenSpec T M) := none

#print axioms correspondenceOf
#print axioms limitOf
#print axioms descentOf
#print axioms weakBaseOf
#print axioms gentzenOf
end Gentzen.AnalysisSpec.Capability
