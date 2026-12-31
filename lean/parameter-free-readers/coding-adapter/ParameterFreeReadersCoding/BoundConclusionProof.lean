import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.SplitArithmetic
import ParameterFreeReadersCoding.RepeatProof

namespace ParameterFreeReaders.ObjectID

def goodAt (M P : Formula) (k v : Nat) : Formula :=
  .all (.imp (ltAtom (.var 0) (.var (v+1)))
    (.imp (unaryAt M (k+1) 0) (unaryAt P (k+1) 0)))

def boundInvariant (M P : Formula) : Formula :=
  .all (.all (.imp (goodAt M P 3 1)
    (.imp (unaryAt M 3 0) (.imp (.atom 0 [.lit 8,.var 2,.var 1,.var 0]) (unaryAt P 3 0)))))

def allSix (p : Formula) : Formula := .all (.all (allFour p))

def splitLocalRep : Formula := repeatGraph (.var 5) (.var 6) (.var 3) (.var 2)
def splitLocalPrefix : Formula := .atom 0 [.lit 10,.var 2,.var 4]
def splitLocalEq : Formula := eqGraph 0 0 (.var 4) (.var 2)
def splitLocalSmall : Formula := .atom 0 [.lit 2,.var 1,.var 6]
def splitLocalGraph : Formula := .atom 0 [.lit 7,.var 2,.var 1,.var 0,.var 4]
def splitLocalDisj : Formula :=
  .imp (.imp splitLocalEq .bot) (splitLocalSmall.conj splitLocalGraph)
def splitLocalConj : Formula :=
  splitLocalRep.conj (splitLocalPrefix.conj splitLocalDisj)

def splitLocalMatrix : Formula :=
  .imp (.atom 0 [.lit 8,.var 6,.var 5,.var 4])
    (.imp (legalAtom (.var 4)) splitLocalConj)

def splitLocal : Formula :=
  .all (.all (existsF (existsF (existsF (existsF splitLocalMatrix)))))

def shifted4 (p : Formula) : Formula := p.shift.shift.shift.shift

def boundDomainPrepared (M : Formula) : Formula :=
  allSix (.imp splitLocalPrefix (.imp (shifted4 (unaryAt M 3 0)) (unaryAt M 7 2)))
def boundRepeatPrepared (M P : Formula) : Formula :=
  allSix (.imp (shifted4 (goodAt M P 3 1))
    (.imp splitLocalRep (.imp (unaryAt M 7 2) (goodAt M P 7 2))))
def boundEqPrepared (M P : Formula) : Formula :=
  allSix (.imp splitLocalEq (.imp (goodAt M P 7 2)
    (.imp (shifted4 (unaryAt M 3 0)) (shifted4 (unaryAt P 3 0)))))
def boundSmallPrepared (M P : Formula) : Formula :=
  allSix (.imp splitLocalSmall (.imp splitLocalGraph (.imp (goodAt M P 7 2)
    (.imp (shifted4 (unaryAt M 3 0)) (shifted4 (unaryAt P 3 0))))))
def boundLegalPrepared (M : Formula) : Formula :=
  .all (.all (.imp (unaryAt M 3 0) (legalAtom (.var 0))))
def boundDNEPrepared (P : Formula) : Formula :=
  .all (.all (dneStatement (unaryAt P 3 0)))

def boundContext (M P : Formula) : List Formula :=
  [splitLocal,boundDomainPrepared M,boundRepeatPrepared M P,boundEqPrepared M P,
    boundSmallPrepared M P,boundLegalPrepared M,boundDNEPrepared P]

namespace ScopedProof

/-- Actual specialization/permutation of the complete four-witness
arithmetic split theorem at the free bound a. -/
def splitLocalProof {Γ n} (h : ScopedProof Γ splitStatement n) (hn : 1≤n) :
    ScopedProof Γ splitLocal n := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  have h' := shift (shift h)
  exact .allE 0 (by omega) (.allE 2 (by omega) (.allE 1 (by omega) h'))

/-- Literal first-order final bounded-closure conclusion. The four
actual arithmetic witnesses are unpacked with explicit DNE and fresh
numerical scopes. The prepared repeat theorem and lower-principal
call are source formulas, with no order-rank premise. -/
def boundConclusion (M P : Formula) :
    ScopedProof (boundContext M P) (boundInvariant M P) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := boundContext M P
  let G := goodAt M P 3 1
  let Mz := unaryAt M 3 0
  let Pz := unaryAt P 3 0
  let B := Formula.atom 0 [.lit 8,.var 2,.var 1,.var 0]
  let Γz := B::Mz::G::(Γ.map Formula.shift).map Formula.shift
  change ScopedProof Γz Pz 2
  let lift2 {q} (h : ScopedProof Γ (.all (.all q)) 0) : ScopedProof Γz q 2 :=
    weakenLeft (weakenLeft (weakenLeft (openShifted (openShifted h))))
  have hsplit : ScopedProof Γz (existsF (existsF (existsF (existsF splitLocalMatrix)))) 2 :=
    lift2 (show ScopedProof Γ splitLocal 0 from .hypMem (by simp [Γ,boundContext]))
  have hdne : ScopedProof Γz (dneStatement Pz) 2 :=
    lift2 (show ScopedProof Γ (boundDNEPrepared P) 0 from .hypMem (by simp [Γ,boundContext]))
  have hdomain : ScopedProof Γz (allFour
      (.imp splitLocalPrefix (.imp (shifted4 Mz) (unaryAt M 7 2)))) 2 :=
    lift2 (show ScopedProof Γ (boundDomainPrepared M) 0 from .hypMem (by simp [Γ,boundContext]))
  have hrepeat : ScopedProof Γz (allFour (.imp (shifted4 G)
      (.imp splitLocalRep (.imp (unaryAt M 7 2) (goodAt M P 7 2))))) 2 :=
    lift2 (show ScopedProof Γ (boundRepeatPrepared M P) 0 from .hypMem (by simp [Γ,boundContext]))
  have heq : ScopedProof Γz (allFour (.imp splitLocalEq
      (.imp (goodAt M P 7 2) (.imp (shifted4 Mz) (shifted4 Pz))))) 2 :=
    lift2 (show ScopedProof Γ (boundEqPrepared M P) 0 from .hypMem (by simp [Γ,boundContext]))
  have hsmall : ScopedProof Γz (allFour (.imp splitLocalSmall (.imp splitLocalGraph
      (.imp (goodAt M P 7 2) (.imp (shifted4 Mz) (shifted4 Pz)))))) 2 :=
    lift2 (show ScopedProof Γ (boundSmallPrepared M P) 0 from .hypMem (by simp [Γ,boundContext]))
  have hMz : ScopedProof Γz Mz 2 := .hyp 1 rfl
  have hB : ScopedProof Γz B 2 := .hyp 0 rfl
  have hG : ScopedProof Γz G 2 := .hyp 2 rfl
  have hleg : ScopedProof Γz (legalAtom (.var 0)) 2 :=
    .impE (lift2 (show ScopedProof Γ (boundLegalPrepared M) 0 from .hypMem (by simp [Γ,boundContext]))) hMz
  apply existsElim hdne hsplit
  let Γn := (existsF (existsF (existsF splitLocalMatrix)))::Γz.map Formula.shift
  change ScopedProof Γn Pz.shift 3
  have hdN : ScopedProof Γn (dneStatement Pz.shift) 3 := weakenLeft (shift hdne)
  apply existsElim hdN (show ScopedProof Γn (existsF (existsF (existsF splitLocalMatrix))) 3 from .hyp 0 rfl)
  let Γv := (existsF (existsF splitLocalMatrix))::Γn.map Formula.shift
  change ScopedProof Γv Pz.shift.shift 4
  have hdV : ScopedProof Γv (dneStatement Pz.shift.shift) 4 := weakenLeft (shift hdN)
  apply existsElim hdV (show ScopedProof Γv (existsF (existsF splitLocalMatrix)) 4 from .hyp 0 rfl)
  let Γb := (existsF splitLocalMatrix)::Γv.map Formula.shift
  change ScopedProof Γb Pz.shift.shift.shift 5
  have hdB : ScopedProof Γb (dneStatement Pz.shift.shift.shift) 5 := weakenLeft (shift hdV)
  apply existsElim hdB (show ScopedProof Γb (existsF splitLocalMatrix) 5 from .hyp 0 rfl)
  let Γt := splitLocalMatrix::Γb.map Formula.shift
  change ScopedProof Γt (shifted4 Pz) 6
  let lift4 {q} (h : ScopedProof Γz (allFour q) 2) : ScopedProof Γt q 6 :=
    weakenLeft (openShifted (weakenLeft (openShifted (weakenLeft (openShifted (weakenLeft (openShifted h)))))))
  let sh4 {q} (h : ScopedProof Γz q 2) : ScopedProof Γt (shifted4 q) 6 :=
    weakenLeft (shift (weakenLeft (shift (weakenLeft (shift (weakenLeft (shift h)))))))
  have hdT : ScopedProof Γt (dneStatement (shifted4 Pz)) 6 := weakenLeft (shift hdB)
  have hcomp : ScopedProof Γt splitLocalConj 6 :=
    .impE (.impE (show ScopedProof Γt splitLocalMatrix 6 from .hyp 0 rfl) (sh4 hB)) (sh4 hleg)
  apply ScopedProof.impE hdT
  apply ScopedProof.impI
  apply ScopedProof.impE (weakenLeft hcomp)
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ1 := (splitLocalPrefix.conj splitLocalDisj)::splitLocalRep::
    (.imp (shifted4 Pz) .bot)::Γt
  change ScopedProof Γ1 .bot 6
  apply ScopedProof.impE (show ScopedProof Γ1 (splitLocalPrefix.conj splitLocalDisj) 6 from .hyp 0 rfl)
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γc := splitLocalDisj::splitLocalPrefix::Γ1
  change ScopedProof Γc .bot 6
  let liftC {q} (h : ScopedProof Γt q 6) : ScopedProof Γc q 6 :=
    weakenLeft (weakenLeft (weakenLeft (weakenLeft (weakenLeft h))))
  have hRep : ScopedProof Γc splitLocalRep 6 := .hyp 3 rfl
  have hPrefix : ScopedProof Γc splitLocalPrefix 6 := .hyp 1 rfl
  have hNot : ScopedProof Γc (.imp (shifted4 Pz) .bot) 6 := .hyp 4 rfl
  have hDisj : ScopedProof Γc splitLocalDisj 6 := .hyp 0 rfl
  have hMv := ScopedProof.impE (ScopedProof.impE (liftC (lift4 hdomain)) hPrefix) (liftC (sh4 hMz))
  have hGv := ScopedProof.impE (ScopedProof.impE (ScopedProof.impE
    (liftC (lift4 hrepeat)) (liftC (sh4 hG))) hRep) hMv
  have hnEq : ScopedProof Γc (.imp splitLocalEq .bot) 6 := by
    apply ScopedProof.impI
    exact .impE (weakenLeft hNot) (.impE (.impE (.impE
      (weakenLeft (liftC (lift4 heq))) (.hyp 0 rfl)) (weakenLeft hGv)) (weakenLeft (liftC (sh4 hMz))))
  have hLower := ScopedProof.impE hDisj hnEq
  apply ScopedProof.impE hLower
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γs := splitLocalGraph::splitLocalSmall::Γc
  change ScopedProof Γs .bot 6
  let liftS {q} (h : ScopedProof Γc q 6) : ScopedProof Γs q 6 := weakenLeft (weakenLeft h)
  exact .impE (liftS hNot) (.impE (.impE (.impE (.impE
    (liftS (liftC (lift4 hsmall))) (.hyp 1 rfl)) (.hyp 0 rfl)) (liftS hGv)) (liftS (liftC (sh4 hMz))))

end ScopedProof

def boundConclusionSource (M P : Formula) :
    Proof (boundContext M P) (boundInvariant M P) :=
  (ScopedProof.boundConclusion M P).proof

theorem boundConclusionNeed (M P : Formula) : (boundConclusionSource M P).need=0 :=
  Nat.eq_zero_of_le_zero (ScopedProof.boundConclusion M P).need

#print axioms ScopedProof.splitLocalProof
#print axioms boundConclusionSource
#print axioms boundConclusionNeed

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID
open RowRealizability

def boundGlobalBody (M P : Formula) : Formula :=
  .imp (boundDNEPrepared P) (.imp (boundLegalPrepared M)
    (.imp (boundSmallPrepared M P) (.imp (boundEqPrepared M P)
      (.imp (boundRepeatPrepared M P) (.imp (boundDomainPrepared M) (boundInvariant M P))))))

def boundGlobalStatement (M P : Formula) : Formula := .all (boundGlobalBody M P)

namespace ScopedProof

/-- Discharge the final bounded-closure case's local arithmetic split
by specialization of the actual global four-witness theorem. The
remaining hypotheses are precisely the prepared domain, repetition,
equality and smaller-principal implications. -/
def boundGlobalProof (M P : Formula) :
    ScopedProof [splitStatement] (boundGlobalStatement M P) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := [boundDomainPrepared M,boundRepeatPrepared M P,boundEqPrepared M P,
    boundSmallPrepared M P,boundLegalPrepared M,boundDNEPrepared P,splitStatement]
  change ScopedProof Γ (boundInvariant M P) 1
  have hsplit := splitLocalProof (show ScopedProof Γ splitStatement 1 from .hyp 6 rfl) (by decide)
  have h : ScopedProof Γ (dischargeFormula (boundContext M P) (boundInvariant M P)) 1 :=
    .weaken (by simp) (((boundConclusion M P).discharge).mono (by decide))
  have h1 := ScopedProof.impE h (show ScopedProof Γ (boundDNEPrepared P) 1 from .hyp 5 rfl)
  have h2 := ScopedProof.impE h1 (show ScopedProof Γ (boundLegalPrepared M) 1 from .hyp 4 rfl)
  have h3 := ScopedProof.impE h2 (show ScopedProof Γ (boundSmallPrepared M P) 1 from .hyp 3 rfl)
  have h4 := ScopedProof.impE h3 (show ScopedProof Γ (boundEqPrepared M P) 1 from .hyp 2 rfl)
  have h5 := ScopedProof.impE h4 (show ScopedProof Γ (boundRepeatPrepared M P) 1 from .hyp 1 rfl)
  have h6 := ScopedProof.impE h5 (show ScopedProof Γ (boundDomainPrepared M) 1 from .hyp 0 rfl)
  exact .impE h6 hsplit

end ScopedProof

def boundGlobalSource (M P : Formula) :
    Proof [splitStatement] (boundGlobalStatement M P) :=
  (ScopedProof.boundGlobalProof M P).proof

theorem boundGlobalSourceNeed (M P : Formula) : (boundGlobalSource M P).need=0 :=
  Nat.eq_zero_of_le_zero (ScopedProof.boundGlobalProof M P).need

def boundGlobalProgram (m : Nat) (M P : Formula) : ParameterFreeReaders.Term :=
  (boundGlobalSource M P).linked [(splitAxiom m).program]

theorem boundGlobalProgramLevel (m : Nat) (M P : Formula) :
    LevelTyped m [] (boundGlobalProgram m M P)
      ((boundGlobalStatement M P).readerType (rowAtomType arithmeticBaseTy m)) := by
  apply (boundGlobalSource M P).linkedLevelTyped (boundGlobalSourceNeed M P)
    (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
  exact ⟨(splitAxiom m).programLevelTyped,True.intro⟩

theorem boundGlobalProgramReal (m : Nat) (M P : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((boundGlobalStatement M P).real Mdl.op R
      (rowInterpretation Mdl.op R Mdl.base m) ν) (boundGlobalProgram m M P) [] := by
  apply (boundGlobalSource M P).linkedReal (boundGlobalSourceNeed M P)
  exact ⟨Mdl.axiomReal (splitAxiom m) (by prefix_bounded) R ν,True.intro⟩

#print axioms boundGlobalSource
#print axioms boundGlobalProgramLevel
#print axioms boundGlobalProgramReal

end ParameterFreeReaders.ObjectID
