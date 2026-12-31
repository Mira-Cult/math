import ParameterFreeReaders.ProofLinking
import ParameterFreeReadersCoding.LiteralRowAxioms

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Code RowRealizability

/-- Ordinary numerical relation vocabulary. The original legal-term
symbol at arity one is unchanged; at arity two it expresses the
successor graph. The remaining original arithmetical predicates use
the actual literal PR algorithms, not arbitrary host truth tests. -/
def arithmeticTruth (s : Nat) (xs : List Nat) : Prop :=
  match s,xs with
  | 0,[x,y] => y=x+1
  | _,_ => arithmeticModel (fun _ _ => False) s xs

def arithmeticBase : AtomReal := fun s xs v =>
  v=.num 0 ∧ arithmeticTruth s xs

def arithmeticBaseTy : Nat → Ty := fun _ => .nat

theorem arithmeticBaseTyProperties (s : Nat) :
    (arithmeticBaseTy s).closedAt 0 ∧ (arithmeticBaseTy s).parameterFree ∧
      (arithmeticBaseTy s).level=0 :=
  ⟨True.intro,True.intro,rfl⟩

theorem succGraphReal (op : Op) (R : Candidate) (n i : Nat) (E : List Value) :
    RealComp op (rowInterpretation op R arithmeticBase n 0 [i,i+1]) trueAtomTerm E := by
  rw [rowInterpretationStable op R arithmeticBase (i:=0) (Nat.zero_le _) (by decide)]
  exact trueAtomReal op R _ ⟨rfl,rfl⟩ E

/-- Actual finite-ID rule roster. Its row rules are restricted by the
finite row count, while arithmetic induction and classical logical
rules use arbitrary formulas in that finite language. This roster
does not yet include the PA function/equality defining axioms. -/
inductive IDAxiom where
  | closure : Nat → IDAxiom
  | leastness : Nat → Formula → IDAxiom
  | induction : Formula → IDAxiom
  | dne : Formula → IDAxiom
  | exfalso : Formula → IDAxiom

def IDAxiom.formula : IDAxiom → Formula
  | .closure i => progress (guard i) orderTemplate (rowAtom i (.var 0))
  | .leastness i Q => ObjectID.leastness (guard i) orderTemplate (rowAtom i (.var 0)) Q
  | .induction Q => inductionStatement 0 Q
  | .dne Q => dneStatement Q
  | .exfalso Q => .imp .bot Q

def IDAxiom.admitted (n : Nat) : IDAxiom → Prop
  | .closure i => i<n
  | .leastness i Q => i<n ∧ AvoidFrom n Q
  | .induction Q | .dne Q | .exfalso Q => AvoidFrom n Q

def IDAxiom.program (succCode : Nat) : IDAxiom → Term
  | .closure _ => rowClosureTerm
  | .leastness _ Q => rowLeastnessTerm Q.stabilityTerm
  | .induction _ => inductionTerm succCode trueAtomTerm
  | .dne Q => Q.stabilityTerm
  | .exfalso Q => exFalsoTerm Q

theorem IDAxiom.programLevelTyped {n : Nat} {ax : IDAxiom} (ha : ax.admitted n)
    (succCode : Nat) :
    LevelTyped n [] (ax.program succCode) (ax.formula.readerType (rowAtomType arithmeticBaseTy n)) := by
  let A := rowAtomType arithmeticBaseTy n
  let h := rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties n
  have base (s : Nat) : AtLevel n (rowBaseType arithmeticBaseTy n s) :=
    ⟨(rowBaseTypeProperties arithmeticBaseTy (fun s => ⟨True.intro,True.intro⟩) n s).2,
      rowBaseTypeLevel arithmeticBaseTy (fun _ => rfl) n s⟩
  cases ax with
  | closure i => exact literalClosureLevelTyped arithmeticBaseTy arithmeticBaseTyProperties ha
  | leastness i Q => exact literalLeastnessLevelTyped arithmeticBaseTy arithmeticBaseTyProperties ha.1 Q
  | induction Q =>
    apply inductionStatementLevelTyped A h 0 Q
    have eq := rowAtomTypeStable arithmeticBaseTy (i:=0) (n:=n) (s:=0) (Nat.zero_le _) (by decide)
    change LevelTyped n [] trueAtomTerm (rowAtomType arithmeticBaseTy n 0)
    rw [eq]
    exact trueAtomLevelTyped n
  | dne Q => exact dneLevelTyped (rowBaseType arithmeticBaseTy n) base Q
  | exfalso Q => exact exFalsoLevelTyped (rowBaseType arithmeticBaseTy n) base Q

theorem IDAxiom.programReal (op : Op) (R : Candidate) {n : Nat} {ax : IDAxiom}
    (ha : ax.admitted n) (succCode : Nat) (hcode : ∀ i, op succCode i 0=i+1)
    (ν : Nat → Nat) :
    RealComp op (ax.formula.real op R (rowInterpretation op R arithmeticBase n) ν)
      (ax.program succCode) [] := by
  cases ax with
  | closure i => exact literalClosureReal op R arithmeticBase ha ν []
  | leastness i Q => exact literalLeastnessReal op R arithmeticBase ha.1 Q ν []
  | induction Q =>
    exact inductionStatementReal op R _ 0 Q ν succCode trueAtomTerm hcode
      (fun i E => succGraphReal op R n i E) []
  | dne Q => exact dneReal op R (rowBase op R arithmeticBase n) ν Q []
  | exfalso Q => exact exFalsoReal op R (rowBase op R arithmeticBase n) ν Q []

theorem IDAxiom.checkedRoster {n : Nat} (axs : List IDAxiom)
    (h : ∀ ax∈axs, ax.admitted n) (succCode : Nat) :
    CheckedRoster n (rowAtomType arithmeticBaseTy n) (axs.map IDAxiom.formula)
      (axs.map (IDAxiom.program succCode)) := by
  induction axs with
  | nil => trivial
  | cons ax axs ih => exact ⟨IDAxiom.programLevelTyped (h ax (by simp)) succCode,
      ih (fun a ha => h a (by simp [ha]))⟩

theorem IDAxiom.realizingRoster (op : Op) (R : Candidate) {n : Nat} (axs : List IDAxiom)
    (h : ∀ ax∈axs, ax.admitted n) (succCode : Nat) (hcode : ∀ i, op succCode i 0=i+1)
    (ν : Nat → Nat) :
    RealizingRoster op R (rowInterpretation op R arithmeticBase n) ν (axs.map IDAxiom.formula)
      (axs.map (IDAxiom.program succCode)) := by
  induction axs with
  | nil => trivial
  | cons ax axs ih => exact ⟨IDAxiom.programReal op R (h ax (by simp)) succCode hcode ν,
      ih (fun a ha => h a (by simp [ha]))⟩

/-- All formulas actually used by the finite derivation, including
intermediate weakening and instantiated conclusions. -/
def Proof.formulas {Γ p} (d : Proof Γ p) : List Formula :=
  Γ ++ [p] ++ (match d with
    | .hyp _ _ => []
    | .impI h => h.formulas
    | .impE f a => f.formulas ++ a.formulas
    | .allI h => h.formulas
    | .allE _ h => h.formulas
    | .allENum _ h => h.formulas
    | .shiftVars h => h.formulas
    | .weaken _ h => h.formulas)

/-- Finite actual source proof data with the installed ID rules.
Ordinary arithmetic function/equality axioms remain to be supplied
by a later arithmetic-rule extension. -/
structure RowIDProof (n : Nat) (Q : Formula) where
  axioms : List IDAxiom
  admitted : ∀ ax∈axioms, ax.admitted n
  proof : Proof (axioms.map IDAxiom.formula) Q
  finiteVocabulary : ∀ f∈proof.formulas, AvoidFrom n f
  closedRuntime : proof.need=0

def RowIDProof.compile {n Q} (d : RowIDProof n Q) (succCode : Nat) : Term :=
  d.proof.linked (d.axioms.map (IDAxiom.program succCode))

theorem RowIDProof.compileLevelTyped {n Q} (d : RowIDProof n Q) (succCode : Nat) :
    LevelTyped n [] (d.compile succCode) (Q.readerType (rowAtomType arithmeticBaseTy n)) :=
  d.proof.linkedLevelTyped d.closedRuntime (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties n)
    (IDAxiom.checkedRoster d.axioms d.admitted succCode)

theorem RowIDProof.compileReal {n Q} (d : RowIDProof n Q) (succCode : Nat)
    (op : Op) (R : Candidate) (ν : Nat → Nat) (hcode : ∀ i, op succCode i 0=i+1) :
    RealComp op (Q.real op R (rowInterpretation op R arithmeticBase n) ν) (d.compile succCode) [] :=
  d.proof.linkedReal d.closedRuntime (IDAxiom.realizingRoster op R d.axioms d.admitted succCode hcode ν)

#print axioms IDAxiom.programLevelTyped
#print axioms IDAxiom.programReal
#print axioms RowIDProof.compileLevelTyped
#print axioms RowIDProof.compileReal

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID

instance avoidDecidable (n : Nat) : (p : Formula) → Decidable (AvoidFrom n p)
  | .atom s _ => inferInstanceAs (Decidable (s<rowSymbol n))
  | .bot => isTrue trivial
  | .imp p q =>
    let _ := avoidDecidable n p
    let _ := avoidDecidable n q
    inferInstanceAs (Decidable (AvoidFrom n p ∧ AvoidFrom n q))
  | .all p => avoidDecidable n p

set_option maxRecDepth 20000 in
/-- A concrete admitted one-row proof: literal transfinite induction
on that row, including its two actual leastness rules. The finite
vocabulary and runtime closure are checked from the proof data. -/
def rowExample : RowIDProof 1 (literalTIStatement 0 (.atom 0 [.var 0])) where
  axioms := [.leastness 0 (guard 0),.leastness 0 (.imp (rowAtom 0 (.var 0)) (.atom 0 [.var 0]))]
  admitted := by
    intro ax ha
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl <;> simp only [IDAxiom.admitted] <;> decide
  proof := ProofData.rowTI (guard 0) orderTemplate (rowAtom 0 (.var 0)) (.atom 0 [.var 0])
  finiteVocabulary := by decide
  closedRuntime := rowTINeed _ _ _ _

theorem rowExampleLevelTyped (succCode : Nat) :
    LevelTyped 1 [] (rowExample.compile succCode)
      ((literalTIStatement 0 (.atom 0 [.var 0])).readerType (rowAtomType arithmeticBaseTy 1)) :=
  rowExample.compileLevelTyped succCode

#print axioms rowExampleLevelTyped

end ParameterFreeReaders.ObjectID
