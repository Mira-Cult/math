import ParameterFreeReaders.NamedCompilation
import ParameterFreeReadersCoding.SupportedNamedBank

set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.ND (compressedBank compressedBankScoped accessibilityOperatorAt)

/-- Actual source derivation data for the named compilation. Each
field is part of a concrete finite source bank or literal alias proof;
no semantic termination or ordinal bound is a field. The first three
rows are precisely the uncompressed history, numerical and config rows.
The pure syntactic NamedCompilation itself does not require this data. -/
structure CompiledReaderBank {t : ParameterFreeReaders.Term} {a : Ty}
    (c : NamedCompilation t a) (p : PR 3) (s : Nat) where
  source : Bank
  scopeOK : source.scoped
  rows : source.operators.length=s+3
  history : source.operator 0=accessibilityOperatorAt 0 0
  numerical : source.operator 1=accessibilityOperatorAt 1 ltSymbol
  config : source.operator 2=configOperator 2 stepSymbol
  names : Nat→Formula
  closed : ClosedNames names
  aliases : ∀ i C,c.bank[i]?=some C →
    AliasWitnessProof source (runtimeTruth (augmentedHistoryPR p t) p) (codedRuntimeSymbols 2) names i C
  supports : ∀ i C h,(aliases i C h).allowed (fun j=>j != 2)

namespace CompiledReaderBank

variable {t : ParameterFreeReaders.Term} {a : Ty} {c : NamedCompilation t a} {p : PR 3} {s : Nat}

theorem enoughRows (B : CompiledReaderBank c p s) : 3≤B.source.operators.length := by rw [B.rows]; omega

/-- Produce the actual literal ID history-top proof of the *original*
erased term. Its source result type expands back to the original Ty.
No bridge is needed on semantics: the source term is literally t. -/
noncomputable def historyProof (B : CompiledReaderBank c p s) :
    StandardProof (compressedBank B.source p t eqSymbol) (runtimeTruth (augmentedHistoryPR p t) p) [.row 0 (.num 0) true] :=
  supportedNamedHistory p B.source B.enoughRows B.history B.numerical B.config
    c.acyclic B.names B.closed B.aliases B.supports c.positive

noncomputable def label (B : CompiledReaderBank c p s) (xs : List Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) : Buchholz.Term :=
  readerConventionalLabel p t (compressedBank B.source p t eqSymbol) (compressedBankScoped _ _ _ _ B.scopeOK) _ 0
    (truthHistory _ _) rfl B.historyProof xs hx

theorem strict (B : CompiledReaderBank c p s) (xs : List Nat) (n : Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs)
    (hy : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    Buchholz.LT (B.label (xs++[n]) hy) (B.label xs hx) :=
  readerConventionalLabelStrict p t (compressedBank B.source p t eqSymbol)
    (compressedBankScoped _ _ _ _ B.scopeOK) _ 0 (truthHistory _ _) rfl B.historyProof xs n hx hy

theorem legal (B : CompiledReaderBank c p s) (xs : List Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) :
    let v:=B.label xs hx
    Buchholz.Legal v ∧ Buchholz.LT v (Buchholz.D 1 .zero) ∧
      Buchholz.LT v (Buchholz.D 0 (Buchholz.B (s+1) (3+B.historyProof.compileClosed.degree))) :=
  supportedNamedLabelLegal p B.source B.scopeOK B.enoughRows B.history B.numerical B.config s B.rows
    c.acyclic B.names B.closed B.aliases B.supports c.positive xs hx

end CompiledReaderBank

/-- Actual proof-output compiler from every closed original typed
reader, once its named bank is supplied with genuine source proof
certificates. The roster is obtained by the already verified source
typing theorem, not chosen using the later ordinal labels. -/
noncomputable def typedNamed {t : ParameterFreeReaders.Term} {a : Ty}
    (h : Typed [] t a) : NamedCompilation t a := Classical.choice h.namedCompilation

/-- The uniform finite-level version retains the precise declaration
dependency grade needed for grouping rows by depth. -/
noncomputable def typedNamedLevel {m : Nat} {t : ParameterFreeReaders.Term} {a : Ty}
    (h : LevelTyped m [] t a) : {c : NamedCompilation t a // ∀ u∈c.roster,u.level≤m} :=
  Classical.choice h.namedCompilation

theorem typedNamedLevelDependencies {m : Nat} {t : ParameterFreeReaders.Term} {a : Ty}
    (h : LevelTyped m [] t a) :
    ∀ i U,(typedNamedLevel h).val.bank[i]?=some U →
      0<aliasLevel (typedNamedLevel h).val.aliases i ∧ aliasLevel (typedNamedLevel h).val.aliases i≤m ∧
      ∀ j∈U.references,aliasLevel (typedNamedLevel h).val.aliases j<aliasLevel (typedNamedLevel h).val.aliases i :=
  (typedNamedLevel h).val.dependencyLevel m (typedNamedLevel h).property

#print axioms CompiledReaderBank.historyProof
#print axioms CompiledReaderBank.strict
#print axioms CompiledReaderBank.legal
#print axioms typedNamedLevelDependencies
end ParameterFreeReaders.Buchholz.ID.Candidates
