import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.PrefixArithmetic
import ParameterFreeReadersCoding.ScopedProofs

namespace ParameterFreeReaders.ObjectID

/-- Fixed free register order w,a,u,followed by arbitrary parameters.
The supplied unary templates M and P are in the inner z,w,a,u
context. Further binders in M/P are preserved by ordinary shifting. -/
def goodU (M P : Formula) : Formula :=
  .all (.imp (ltAtom (.var 0) (.var 3)) (.imp M P))
def goodW (M P : Formula) : Formula :=
  .all (.imp (ltAtom (.var 0) (.var 1)) (.imp M P))

def atPrefix (u a w : Argument) : Formula := .atom 0 [.lit 6,u,a,w]
def prefixLocal : Formula := .all (existsF (existsF prefixMatrix))
def appendOneLocal : Formula := atPrefix (.var 2) (.var 1) (.var 0)

def eqCase (M P : Formula) : Formula :=
  .all (.imp (eqGraph 0 0 (.var 0) (.var 3)) (.imp M P))

def prefixConclusion : Formula :=
  (Formula.atom 0 [.lit 2,.var 1,.var 4]).conj
    (.atom 0 [.lit 7,.var 5,.var 1,.var 0,.var 2])

def smallCase (M P : Formula) : Formula :=
  .all (.all (.all (.imp M.shift.shift (.imp prefixConclusion P.shift.shift))))

def goodDNE (P : Formula) : Formula := .all (dneStatement P)

def goodExtensionContext (M P : Formula) : List Formula :=
  [goodU M P,eqCase M P,goodDNE P,smallCase M P,prefixLocal,appendOneLocal]

namespace ScopedProof

/-- Materialized first-order good-prefix extension. The quantified
premise is the actual arithmetic prefix decomposition matrix.
The nontrivial smaller-principal branch is explicit, as are equality
and DNE. This lemma does not assume any transfinite-induction axiom. -/
def goodExtension (M P : Formula) : ScopedProof (goodExtensionContext M P) (goodW M P) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Lw := ltAtom (.var 0) (.var 1)
  let Lu := ltAtom (.var 0) (.var 3)
  let Eu := eqGraph 0 0 (.var 0) (.var 3)
  let Γz := M::Lw::(goodExtensionContext M P).map Formula.shift
  change ScopedProof Γz P 1
  have hgood : ScopedProof Γz (.imp Lu (.imp M P)) 1 :=
    openedIn (show ScopedProof Γz (Formula.all (.imp Lu (.imp M P))).shift 1 from .hypMem (by simp [Γz,goodExtensionContext,goodU,Lu]))
  have heq : ScopedProof Γz (.imp Eu (.imp M P)) 1 :=
    openedIn (show ScopedProof Γz (Formula.all (.imp Eu (.imp M P))).shift 1 from .hypMem (by simp [Γz,goodExtensionContext,eqCase,Eu]))
  have hdne : ScopedProof Γz (dneStatement P) 1 :=
    openedIn (show ScopedProof Γz (Formula.all (dneStatement P)).shift 1 from .hypMem (by simp [Γz,goodExtensionContext,goodDNE]))
  have hsmall : ScopedProof Γz (.all (.all (.imp M.shift.shift (.imp prefixConclusion P.shift.shift)))) 1 :=
    openedIn (show ScopedProof Γz (Formula.all (.all (.all (.imp M.shift.shift (.imp prefixConclusion P.shift.shift))))).shift 1 from .hypMem (by simp [Γz,goodExtensionContext,smallCase]))
  have hex : ScopedProof Γz (existsF (existsF prefixMatrix)) 1 :=
    openedIn (show ScopedProof Γz (Formula.all (existsF (existsF prefixMatrix))).shift 1 from .hypMem (by simp [Γz,goodExtensionContext,prefixLocal]))
  have hA : ScopedProof Γz appendOneLocal.shift 1 := .hypMem (by simp [Γz,goodExtensionContext])
  have hL : ScopedProof Γz Lw 1 := .hyp 1 rfl
  have hM : ScopedProof Γz M 1 := .hyp 0 rfl
  apply ScopedProof.impE hdne
  apply ScopedProof.impI
  let ΓN := (.imp P .bot)::Γz
  change ScopedProof ΓN .bot 1
  have hn : ScopedProof ΓN (.imp P .bot) 1 := .hyp 0 rfl
  have hnL : ScopedProof ΓN (.imp Lu .bot) 1 := by
    apply ScopedProof.impI
    exact .impE (weakenLeft hn)
      (.impE (.impE (weakenLeft (weakenLeft hgood)) (.hyp 0 rfl)) (weakenLeft (weakenLeft hM)))
  have hnE : ScopedProof ΓN (.imp Eu .bot) 1 := by
    apply ScopedProof.impI
    exact .impE (weakenLeft hn)
      (.impE (.impE (weakenLeft (weakenLeft heq)) (.hyp 0 rfl)) (weakenLeft (weakenLeft hM)))
  apply existsElim (botDNE ΓN 1) (weakenLeft hex)
  let Γb := (existsF prefixMatrix)::ΓN.map Formula.shift
  change ScopedProof Γb .bot 2
  apply existsElim (botDNE Γb 2) (show ScopedProof Γb (existsF prefixMatrix) 2 from .hyp 0 rfl)
  let Γv := prefixMatrix::Γb.map Formula.shift
  change ScopedProof Γv .bot 3
  have hmatrix : ScopedProof Γv prefixMatrix 3 := .hyp 0 rfl
  have hcompound : ScopedProof Γv prefixConclusion 3 := by
    exact .impE (.impE (.impE (.impE hmatrix
      (shiftTwoHyp (b:=existsF prefixMatrix) (c:=prefixMatrix) (weakenLeft hA)))
      (shiftTwoHyp (b:=existsF prefixMatrix) (c:=prefixMatrix) (weakenLeft hL)))
      (shiftTwoHyp (b:=existsF prefixMatrix) (c:=prefixMatrix) hnL))
      (shiftTwoHyp (b:=existsF prefixMatrix) (c:=prefixMatrix) hnE)
  have hsb : ScopedProof Γb (.all (.imp M.shift.shift (.imp prefixConclusion P.shift.shift))) 2 :=
    weakenLeft (openShifted (weakenLeft hsmall))
  have hsv : ScopedProof Γv (.imp M.shift.shift (.imp prefixConclusion P.shift.shift)) 3 :=
    weakenLeft (openShifted hsb)
  have hp : ScopedProof Γv P.shift.shift 3 :=
    .impE (.impE hsv (shiftTwoHyp (b:=existsF prefixMatrix) (c:=prefixMatrix) (weakenLeft hM))) hcompound
  exact .impE (shiftTwoHyp (b:=existsF prefixMatrix) (c:=prefixMatrix) hn) hp
end ScopedProof

namespace ProofData

def goodExtension (M P : Formula) : Proof (goodExtensionContext M P) (goodW M P) :=
  (ScopedProof.goodExtension M P).proof

end ProofData

theorem goodExtensionNeed (M P : Formula) : (ProofData.goodExtension M P).need=0 :=
  Nat.eq_zero_of_le_zero (ScopedProof.goodExtension M P).need

#print axioms ProofData.goodExtension
#print axioms goodExtensionNeed

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID
namespace ScopedProof

/-- Specialize the actual proved closed arithmetic prefix formula at
the three free parameters of the good-prefix lemma. -/
def prefixLocalProof {Γ n} (h : ScopedProof Γ prefixExistence n) (hn : 3≤n) :
    ScopedProof Γ prefixLocal n :=
  .allE 0 (by omega) (.allE 1 (by omega) (.allE 2 (by omega) h))

end ScopedProof

#print axioms ScopedProof.prefixLocalProof

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID

def goodExtensionBody (M P : Formula) : Formula :=
  .imp appendOneLocal (.imp (smallCase M P) (.imp (goodDNE P)
    (.imp (eqCase M P) (.imp (goodU M P) (goodW M P)))))

def goodExtensionStatement (M P : Formula) : Formula :=
  .all (.all (.all (goodExtensionBody M P)))

namespace ScopedProof

/-- The closed PR witness theorem is installed, not assumed as a
new local rule. The remaining row/domain/induction hypotheses are
visible implications in the actual finite object-level conclusion. -/
def goodExtensionGlobal (M P : Formula) :
    ScopedProof [prefixExistence] (goodExtensionStatement M P) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := [goodU M P,eqCase M P,goodDNE P,smallCase M P,appendOneLocal,prefixExistence]
  change ScopedProof Γ (goodW M P) 3
  have hx : ScopedProof Γ prefixExistence 3 := .hypMem (by simp [Γ])
  have hloc := prefixLocalProof hx (by decide)
  have h : ScopedProof Γ (dischargeFormula (goodExtensionContext M P) (goodW M P)) 3 :=
    .weaken (by simp) (((goodExtension M P).discharge).mono (by decide))
  exact .impE (.impE (.impE (.impE (.impE (.impE h
    (.hypMem (by simp [Γ]))) hloc) (.hypMem (by simp [Γ])))
      (.hypMem (by simp [Γ]))) (.hypMem (by simp [Γ]))) (.hypMem (by simp [Γ]))

end ScopedProof

def goodExtensionSource (M P : Formula) :
    Proof [prefixExistence] (goodExtensionStatement M P) :=
  (ScopedProof.goodExtensionGlobal M P).proof

theorem goodExtensionSourceNeed (M P : Formula) : (goodExtensionSource M P).need=0 :=
  Nat.eq_zero_of_le_zero (ScopedProof.goodExtensionGlobal M P).need

#print axioms goodExtensionSource
#print axioms goodExtensionSourceNeed

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID
open RowRealizability

/-- The actual arithmetic witness theorem is admitted by its finite
Skolem plan, not by an unspecified arithmetic oracle. -/
def prefixExistenceAxiom (n : Nat) : ExtendedIDAxiom prefixSignature n :=
  .skolem prefixExistence (by decide) (by decide) prefixExistencePlan

def goodExtensionProgram (n : Nat) (M P : Formula) : ParameterFreeReaders.Term :=
  (goodExtensionSource M P).linked [(prefixExistenceAxiom n).program]

theorem goodExtensionProgramLevel (n : Nat) (M P : Formula) :
    LevelTyped n [] (goodExtensionProgram n M P)
      ((goodExtensionStatement M P).readerType (rowAtomType arithmeticBaseTy n)) := by
  apply (goodExtensionSource M P).linkedLevelTyped (goodExtensionSourceNeed M P)
    (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties n)
  exact ⟨(prefixExistenceAxiom n).programLevelTyped,True.intro⟩

theorem goodExtensionProgramReal (n : Nat) (M P : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((goodExtensionStatement M P).real Mdl.op R
      (rowInterpretation Mdl.op R Mdl.base n) ν)
      (goodExtensionProgram n M P) [] := by
  apply (goodExtensionSource M P).linkedReal (goodExtensionSourceNeed M P)
  exact ⟨Mdl.axiomReal (prefixExistenceAxiom n) (by prefix_bounded) R ν,True.intro⟩

#print axioms goodExtensionProgramLevel
#print axioms goodExtensionProgramReal

end ParameterFreeReaders.ObjectID
