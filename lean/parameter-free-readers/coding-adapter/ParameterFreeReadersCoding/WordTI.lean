import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.BoundRepetitionProof
import ParameterFreeReadersCoding.WordElimination

namespace ParameterFreeReaders.ObjectID
open RowRealizability

def principalBoundProgress (S M P : Formula) : Formula :=
  .all (.imp S (.imp (principalPredBound S M P) (boundInvariant M P)))

def boundDNEGlobal (P : Formula) : Formula := .all (boundDNEPrepared P)

def principalBoundRoster (S P : Formula) : List Formula :=
  let M := wordDomain S
  [boundGlobalStatement M P,boundDNEGlobal P,boundLegalGlobal S,boundSmallGlobal S P,
    boundEqGlobal M P,boundRepeatGlobal S P,boundPrefixGlobal S]

namespace ScopedProof

/-- The single principal induction predicate is progressive. Every
local case has been derived from the native arithmetic operations,
actual ordinary induction, and the explicit predecessor hypothesis. -/
def principalBoundClosure (S P : Formula) :
    ScopedProof (principalBoundRoster S P) (principalBoundProgress S (wordDomain S) P) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := principalBoundRoster S P
  let M := wordDomain S
  let H := principalPredBound S M P
  let Γa := H::S::Γ.map Formula.shift
  change ScopedProof Γa (boundInvariant M P) 1
  let lift1 {q} (h : ScopedProof Γ (.all q) 0) : ScopedProof Γa q 1 :=
    weakenLeft (weakenLeft (openShifted h))
  have h := lift1 (show ScopedProof Γ (boundGlobalStatement M P) 0 from .hyp 0 rfl)
  have hd := lift1 (show ScopedProof Γ (boundDNEGlobal P) 0 from .hyp 1 rfl)
  have hl := lift1 (show ScopedProof Γ (boundLegalGlobal S) 0 from .hyp 2 rfl)
  have hs := ScopedProof.impE (lift1 (show ScopedProof Γ (boundSmallGlobal S P) 0 from .hyp 3 rfl))
    (show ScopedProof Γa H 1 from .hyp 0 rfl)
  have he := lift1 (show ScopedProof Γ (boundEqGlobal M P) 0 from .hyp 4 rfl)
  have hr := ScopedProof.impE (lift1 (show ScopedProof Γ (boundRepeatGlobal S P) 0 from .hyp 5 rfl))
    (show ScopedProof Γa H 1 from .hyp 0 rfl)
  have hp := lift1 (show ScopedProof Γ (boundPrefixGlobal S) 0 from .hyp 6 rfl)
  exact .impE (.impE (.impE (.impE (.impE (.impE h hd) hl) hs) he) hr) hp

end ScopedProof

def principalBoundAxioms (S P : Formula) : List Formula :=
  let M := wordDomain S
  [boundGlobalStatement M P,boundDNEGlobal P,boundLegalGlobal S,boundSmallGlobal S P,
    .imp (wordProgress M P) (boundEqGlobal M P),
    .imp (wordProgress M P) (boundRepeatGlobal S P),boundPrefixGlobal S]

def principalBoundScoped (S P : Formula) :
    ScopedProof (principalBoundAxioms S P)
      (.imp (wordProgress (wordDomain S) P) (principalBoundProgress S (wordDomain S) P)) 0 := by
  apply ScopedProof.impI
  let M := wordDomain S
  let Γ := wordProgress M P::principalBoundAxioms S P
  change ScopedProof Γ (principalBoundProgress S M P) 0
  have h : ScopedProof Γ (dischargeFormula (principalBoundRoster S P) (principalBoundProgress S M P)) 0 :=
    .weaken (by simp) (ScopedProof.principalBoundClosure S P).discharge
  have h1 := ScopedProof.impE h (show ScopedProof Γ (boundPrefixGlobal S) 0 from .hyp 7 rfl)
  have hr : ScopedProof Γ (boundRepeatGlobal S P) 0 := .impE (.hyp 6 rfl) (.hyp 0 rfl)
  have h2 := ScopedProof.impE h1 hr
  have he : ScopedProof Γ (boundEqGlobal M P) 0 := .impE (.hyp 5 rfl) (.hyp 0 rfl)
  have h3 := ScopedProof.impE h2 he
  have h4 := ScopedProof.impE h3 (show ScopedProof Γ (boundSmallGlobal S P) 0 from .hyp 4 rfl)
  have h5 := ScopedProof.impE h4 (show ScopedProof Γ (boundLegalGlobal S) 0 from .hyp 3 rfl)
  have h6 := ScopedProof.impE h5 (show ScopedProof Γ (boundDNEGlobal P) 0 from .hyp 2 rfl)
  exact .impE h6 (.hyp 1 rfl)

def principalBoundProgram (m : Nat) (S P : Formula) : Term :=
  let M := wordDomain S
  (principalBoundScoped S P).proof.linked [boundGlobalProgram m M P,
    closedDNEProgram 3 (unaryAt P 3 0),boundLegalProgram m S,boundSmallProgram m S P,
    boundEqProgram M P,boundRepeatProgram m S P,boundPrefixProgram m S]

theorem principalBoundProgramLevel (m : Nat) (S P : Formula) :
    LevelTyped m [] (principalBoundProgram m S P)
      ((Formula.imp (wordProgress (wordDomain S) P) (principalBoundProgress S (wordDomain S) P)).readerType
        (rowAtomType arithmeticBaseTy m)) := by
  apply (principalBoundScoped S P).proof.linkedLevelTyped
    (Nat.eq_zero_of_le_zero (principalBoundScoped S P).need)
    (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
  refine ⟨boundGlobalProgramLevel m _ _,?_,boundLegalProgramLevel m S,boundSmallProgramLevel m S P,
    boundEqProgramLevel m _ _,boundRepeatProgramLevel m S P,boundPrefixProgramLevel m S,True.intro⟩
  apply closedDNELevel
  intro s; exact ⟨(rowBaseTypeProperties arithmeticBaseTy (fun s =>
    ⟨(arithmeticBaseTyProperties s).1,(arithmeticBaseTyProperties s).2.1⟩) m s).2,
    rowBaseTypeLevel arithmeticBaseTy (fun s => (arithmeticBaseTyProperties s).2.2) m s⟩

theorem principalBoundProgramReal (m : Nat) (S P : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((Formula.imp (wordProgress (wordDomain S) P)
      (principalBoundProgress S (wordDomain S) P)).real Mdl.op R
        (rowInterpretation Mdl.op R Mdl.base m) ν) (principalBoundProgram m S P) [] := by
  apply (principalBoundScoped S P).proof.linkedReal (Nat.eq_zero_of_le_zero (principalBoundScoped S P).need)
  exact ⟨boundGlobalProgramReal m _ _ Mdl R ν,closedDNEReal Mdl.op R _ 3 _ ν,
    boundLegalProgramReal m S Mdl R ν,boundSmallProgramReal m S P Mdl R ν,boundEqProgramReal m _ _ Mdl R ν,
    boundRepeatProgramReal m S P Mdl R ν,boundPrefixProgramReal m S Mdl R ν,True.intro⟩

def wordTIStatement (S P : Formula) : Formula :=
  let M := wordDomain S
  .imp (.imp (principalBoundProgress S M P) (allPrincipalBounds S M P))
    (.imp (wordProgress M P) (subset M P))

def wordTIRoster (S P : Formula) : List Formula :=
  let M := wordDomain S
  [.imp (wordProgress M P) (principalBoundProgress S M P),wordEliminationStatement S P]

/-- Uniform literal schema: one alphabet induction instance suffices
for word induction over the actual legal native words. -/
def wordTIScoped (S P : Formula) :
    ScopedProof (wordTIRoster S P) (wordTIStatement S P) 0 := by
  apply ScopedProof.impI
  apply ScopedProof.impI
  let M := wordDomain S
  let A := Formula.imp (principalBoundProgress S M P) (allPrincipalBounds S M P)
  let Γ := wordProgress M P::A::wordTIRoster S P
  change ScopedProof Γ (subset M P) 0
  have hpr : ScopedProof Γ (wordProgress M P) 0 := .hyp 0 rfl
  have hb : ScopedProof Γ (principalBoundProgress S M P) 0 := .impE (.hyp 2 rfl) hpr
  have hall : ScopedProof Γ (allPrincipalBounds S M P) 0 := .impE (.hyp 1 rfl) hb
  exact .impE (.impE (.hyp 3 rfl) hpr) hall

def wordTIProgram (m : Nat) (S P : Formula) : Term :=
  (wordTIScoped S P).proof.linked [principalBoundProgram m S P,wordEliminationProgram m S P]

theorem wordTIProgramLevel (m : Nat) (S P : Formula) :
    LevelTyped m [] (wordTIProgram m S P) ((wordTIStatement S P).readerType
      (rowAtomType arithmeticBaseTy m)) := by
  apply (wordTIScoped S P).proof.linkedLevelTyped (Nat.eq_zero_of_le_zero (wordTIScoped S P).need)
    (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
  exact ⟨principalBoundProgramLevel m S P,wordEliminationProgramLevel m S P,True.intro⟩

theorem wordTIProgramReal (m : Nat) (S P : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((wordTIStatement S P).real Mdl.op R
      (rowInterpretation Mdl.op R Mdl.base m) ν) (wordTIProgram m S P) [] := by
  apply (wordTIScoped S P).proof.linkedReal (Nat.eq_zero_of_le_zero (wordTIScoped S P).need)
  exact ⟨principalBoundProgramReal m S P Mdl R ν,wordEliminationProgramReal m S P Mdl R ν,True.intro⟩

def principalLtAtom : Formula := .atom 0 [.lit 2,.var 0,.var 1]
def wordLtAtom : Formula := ltAtom (.var 0) (.var 1)

theorem underYUnaryAt (P : Formula) : underY P=unaryAt P 2 0 := by
  unfold underY unaryAt
  congr 1

theorem principalProgressExact (S M P : Formula) :
    principalBoundProgress S M P=progress S principalLtAtom (boundInvariant M P) := by
  unfold principalBoundProgress progress predecessors principalPredBound principalLtAtom
  rw [underYUnaryAt,underYUnaryAt]

theorem wordProgressExact (M P : Formula) : wordProgress M P=progress M wordLtAtom P := by
  unfold wordProgress progress predecessors goodAt wordLtAtom
  rw [underYUnaryAt,underYUnaryAt]

/-- The actual object-level schema, stated in the existing common
transfinite-induction vocabulary. Only the single Bound instance
on the principal alphabet is required. -/
theorem wordTIStatementExact (S P : Formula) :
    wordTIStatement S P =
      .imp (transfinite S principalLtAtom (boundInvariant (wordDomain S) P))
        (transfinite (wordDomain S) wordLtAtom P) := by
  unfold wordTIStatement transfinite allPrincipalBounds subset
  dsimp only
  rw [principalProgressExact,wordProgressExact]

theorem wordTISchemaLevel (m : Nat) (S P : Formula) :
    LevelTyped m [] (wordTIProgram m S P)
      ((Formula.imp (transfinite S principalLtAtom (boundInvariant (wordDomain S) P))
        (transfinite (wordDomain S) wordLtAtom P)).readerType (rowAtomType arithmeticBaseTy m)) := by
  rw [← wordTIStatementExact]
  exact wordTIProgramLevel m S P

theorem wordTISchemaReal (m : Nat) (S P : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((Formula.imp
      (transfinite S principalLtAtom (boundInvariant (wordDomain S) P))
      (transfinite (wordDomain S) wordLtAtom P)).real Mdl.op R
        (rowInterpretation Mdl.op R Mdl.base m) ν) (wordTIProgram m S P) [] := by
  rw [← wordTIStatementExact]
  exact wordTIProgramReal m S P Mdl R ν

#print axioms wordTISchemaLevel
#print axioms wordTISchemaReal
#print axioms principalBoundProgramLevel
#print axioms principalBoundProgramReal
#print axioms wordTIProgramLevel
#print axioms wordTIProgramReal

end ParameterFreeReaders.ObjectID
