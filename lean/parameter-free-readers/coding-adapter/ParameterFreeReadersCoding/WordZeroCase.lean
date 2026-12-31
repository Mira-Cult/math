import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.WordZeroProof

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Code Buchholz RowRealizability

def wordProgress (M P : Formula) : Formula :=
  .all (.imp M (.imp (goodAt M P 1 0) P))

def zeroEq (z : Argument) : Formula := eqGraph 0 0 z (.lit 0)
def zeroEqualityNoPredMatrix : Formula :=
  .imp (zeroEq (.var 1)) (.imp (ltAtom (.var 0) (.var 1)) .bot)
def zeroEqualityNoPredStatement : Formula := .all (.all zeroEqualityNoPredMatrix)

theorem zeroEqualityNoPredTruth (ν : Nat → Nat) :
    formulaTruth prefixTruth ν zeroEqualityNoPredStatement := by
  intro z y hz hy
  change prefixTruth 0 [0,z,0] at hz
  have he := (extTruthEq prefixOtherPR _ _).mp hz
  subst z
  exact noPredecessorTruth ν y hy

def zeroEqualityNoPredAxiom (m : Nat) : ExtendedIDAxiom prefixSignature m :=
  .universal zeroEqualityNoPredStatement
    (by simp [zeroEqualityNoPredStatement,zeroEqualityNoPredMatrix,zeroEq,eqGraph,
      Formula.universalQF,Formula.qf,ltAtom]) (by decide) (by decide) zeroEqualityNoPredTruth

def zeroCaseStatement (M P : Formula) : Formula :=
  .all (.imp (zeroEq (.var 0)) (.imp M P))
def zeroCaseContext (M P : Formula) : List Formula :=
  [zeroEqualityNoPredStatement, .all (.all (dneStatement (unaryAt P 2 0))),wordProgress M P]

namespace ScopedProof

/-- The zero target is covered by progressivity, since the actual
arithmetic comparator admits no predecessor of a code equal to zero. -/
def zeroCaseProof (M P : Formula) :
    ScopedProof (zeroCaseContext M P) (zeroCaseStatement M P) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := zeroCaseContext M P
  let E := zeroEq (.var 0)
  let Γz := M::E::Γ.map Formula.shift
  change ScopedProof Γz P 1
  let hprog := weakenLeft (q:=M) (weakenLeft (q:=E) (openShifted
    (show ScopedProof Γ (wordProgress M P) 0 from .hyp 2 rfl)))
  apply ScopedProof.impE (.impE hprog (.hyp 0 rfl))
  change ScopedProof Γz (goodAt M P 1 0) 1
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let L := ltAtom (.var 0) (.var 1)
  let M' := unaryAt M 2 0
  let Γy := M'::L::Γz.map Formula.shift
  change ScopedProof Γy (unaryAt P 2 0) 2
  let lift2 {q} (h : ScopedProof Γ (.all (.all q)) 0) : ScopedProof Γy q 2 :=
    weakenLeft (weakenLeft (openShifted (weakenLeft (weakenLeft (openShifted h)))))
  have hd : ScopedProof Γy (dneStatement (unaryAt P 2 0)) 2 :=
    lift2 (show ScopedProof Γ (.all (.all (dneStatement (unaryAt P 2 0)))) 0 from .hyp 1 rfl)
  have hp : ScopedProof Γy (.imp (zeroEq (.var 1)) (.imp L .bot)) 2 :=
    lift2 (show ScopedProof Γ zeroEqualityNoPredStatement 0 from .hyp 0 rfl)
  exact exfalso hd (.impE (.impE hp (.hyp 3 rfl)) (.hyp 1 rfl))

end ScopedProof

def zeroCaseScoped (M P : Formula) :
    ScopedProof [zeroEqualityNoPredStatement,.all (.all (dneStatement (unaryAt P 2 0)))]
      (.imp (wordProgress M P) (zeroCaseStatement M P)) 0 := by
  apply ScopedProof.impI
  apply ScopedProof.weaken _ (ScopedProof.zeroCaseProof M P)
  intro a ha
  simp [zeroCaseContext] at ha ⊢
  rcases ha with h|h|h <;> simp [h]

def zeroCaseSource (M P : Formula) :
    Proof [zeroEqualityNoPredStatement,.all (.all (dneStatement (unaryAt P 2 0)))]
      (.imp (wordProgress M P) (zeroCaseStatement M P)) :=
  (zeroCaseScoped M P).proof

theorem zeroCaseSourceNeed (M P : Formula) :
    (zeroCaseSource M P).need=0 :=
  Nat.eq_zero_of_le_zero (zeroCaseScoped M P).need

def zeroCaseProgram (m : Nat) (M P : Formula) : ParameterFreeReaders.Term :=
  (zeroCaseSource M P).linked [(zeroEqualityNoPredAxiom m).program,
    closedDNEProgram 2 (unaryAt P 2 0)]

theorem zeroCaseProgramLevel (m : Nat) (M P : Formula) :
    LevelTyped m [] (zeroCaseProgram m M P)
      ((Formula.imp (wordProgress M P) (zeroCaseStatement M P)).readerType
        (rowAtomType arithmeticBaseTy m)) := by
  apply (zeroCaseSource M P).linkedLevelTyped (zeroCaseSourceNeed M P)
    (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
  refine ⟨(zeroEqualityNoPredAxiom m).programLevelTyped, ?_, True.intro⟩
  apply closedDNELevel
  intro s; exact ⟨(rowBaseTypeProperties arithmeticBaseTy (fun s =>
    ⟨(arithmeticBaseTyProperties s).1,(arithmeticBaseTyProperties s).2.1⟩) m s).2,
    rowBaseTypeLevel arithmeticBaseTy (fun s => (arithmeticBaseTyProperties s).2.2) m s⟩

theorem zeroCaseProgramReal (m : Nat) (M P : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((Formula.imp (wordProgress M P) (zeroCaseStatement M P)).real
      Mdl.op R (rowInterpretation Mdl.op R Mdl.base m) ν)
        (zeroCaseProgram m M P) [] := by
  apply (zeroCaseSource M P).linkedReal (zeroCaseSourceNeed M P)
  exact ⟨Mdl.axiomReal (zeroEqualityNoPredAxiom m) (by prefix_bounded) R ν,
    closedDNEReal Mdl.op R _ 2 _ ν,True.intro⟩

#print axioms zeroCaseProgramLevel
#print axioms zeroCaseProgramReal
#print axioms zeroEqualityNoPredTruth
#print axioms ScopedProof.zeroCaseProof

end ParameterFreeReaders.ObjectID
