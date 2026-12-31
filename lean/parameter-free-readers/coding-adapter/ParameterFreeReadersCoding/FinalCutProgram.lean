import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.FinalCutArithmetic

namespace ParameterFreeReaders.ObjectID
open Buchholz RowRealizability

def gBelowBoundBody (m k : Nat) : Formula :=
  .imp (OAtom 0 (.var 1)) (.imp (ltAtom (.var 1) (.lit (code (B m k))))
    (.imp (fullGeneratorAtom 0 (.var 1) (.var 0)) (ltAtom (.var 0) (.lit (code (B m k))))))
def gBelowBoundStatement (m k : Nat) : Formula := allClose 2 (gBelowBoundBody m k)

theorem gBelowBoundTruth (m k : Nat) (ν : Nat → Nat) :
    formulaTruth rowPrefixTruth ν (gBelowBoundStatement m k) := by
  intro a u ha hb hu
  exact (rowLTTruth _ _).mpr (Buchholz.trans
    (((rowOTruth _ _).mp ha) (uncode u) ((rowGTruth _ _ _).mp hu)) ((rowLTTruth _ _).mp hb))

def gBelowBoundAxiom (grade m k : Nat) : ExtendedIDAxiom rowPrefixSignature grade :=
  .universal (gBelowBoundStatement m k)
    (by simp [gBelowBoundStatement,allClose,gBelowBoundBody,Formula.universalQF,Formula.qf,OAtom,ltAtom,fullGeneratorAtom])
    (by simp [gBelowBoundStatement,allClose,gBelowBoundBody,Formula.vars,Argument.vars,OAtom,ltAtom,fullGeneratorAtom])
    (by simp [gBelowBoundStatement,allClose,gBelowBoundBody,AvoidFrom,rowSymbol,OAtom,ltAtom,fullGeneratorAtom])
    (gBelowBoundTruth m k)

def cutAlphabet : Formula := sliceFormula 0 (rowAtom 0 (.var 0))

def cutMemberStatement (m k : Nat) : Formula := allClose 3
  (.imp (unaryAt (finiteCutFormula m k) 3 2)
    (.imp (memberAtom (.var 1) (.var 2))
      (.imp (principalPairAtom 0 (.var 0) (.var 1)) (sliceAt 0 (rowAtom 0 (.var 0)) 3 1))))

def cutMemberDNE1 : Formula := allClose 3 (dneStatement (legalAtom (.var 2)))
def cutMemberDNE2 (m k : Nat) : Formula :=
  allClose 3 (dneStatement (ltAtom (.var 2) (.lit (code (D 0 (B m k))))))
def cutMemberDNE3 : Formula := allClose 3 (dneStatement (legalAtom (.var 0)))
def cutMemberDNE4 (m k : Nat) : Formula :=
  allClose 3 (dneStatement ((OAtom 0 (.var 0)).conj (ltAtom (.var 0) (.lit (code (B m k))))))
def cutMemberDNE5 : Formula := allClose 3 (dneStatement (OAtom 0 (.var 0)))
def cutMemberDNE6 (m k : Nat) : Formula :=
  allClose 3 (dneStatement (ltAtom (.var 0) (.lit (code (B m k)))))

def cutMemberRoster (m k : Nat) : List Formula :=
  [cutLegalStatement m k,gBelowBoundStatement m k,.all (internalRNFormula m k),
    subset (RNFormula m k) (allRowsConclusion m),subset (allRowsConclusion m) (allRowsClause 0),
    cutMemberDNE1,cutMemberDNE2 m k,cutMemberDNE3,cutMemberDNE4 m k,cutMemberDNE5,cutMemberDNE6 m k]

namespace ScopedProof

/-- Literal low-sector inclusion. A legal bounded principal argument
enters RN by the internal ordinary-induction proof and then row 0
by the all-rows theorem. -/
def cutMember (m k : Nat) :
    ScopedProof (cutMemberRoster m k) (cutMemberStatement m k) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := cutMemberRoster m k
  let C := unaryAt (finiteCutFormula m k) 3 2
  let M := memberAtom (.var 1) (.var 2)
  let E := principalPairAtom 0 (.var 0) (.var 1)
  let Γa := E::M::C::shiftContext 3 Γ
  change ScopedProof Γa (sliceAt 0 (rowAtom 0 (.var 0)) 3 1) 3
  let open3 {q} (h : ScopedProof Γ (allClose 3 q) 0) : ScopedProof Γa q 3 :=
    weakenLeft (weakenLeft (weakenLeft (openThree h)))
  let shift3' {q} (h : ScopedProof Γ q 0) : ScopedProof Γa (shiftedFormula 3 q) 3 :=
    weakenLeft (weakenLeft (weakenLeft (shiftTimes h 3)))
  have hC : ScopedProof Γa ((legalAtom (.var 2)).conj (ltAtom (.var 2) (.lit (code (D 0 (B m k)))))) 3 :=
    .hyp 2 rfl
  have hL := conjLeft (open3 (show ScopedProof Γ cutMemberDNE1 0 from .hyp 5 rfl)) hC
  have hB := conjRight (open3 (show ScopedProof Γ (cutMemberDNE2 m k) 0 from .hyp 6 rfl)) hC
  have hE : ScopedProof Γa E 3 := .hyp 0 rfl
  have hM : ScopedProof Γa M 3 := .hyp 1 rfl
  have hFacts := ScopedProof.impE (ScopedProof.impE (ScopedProof.impE (ScopedProof.impE
    (open3 (show ScopedProof Γ (cutLegalStatement m k) 0 from .hyp 0 rfl)) hL) hB) hM) hE
  have hLa := conjLeft (open3 (show ScopedProof Γ cutMemberDNE3 0 from .hyp 7 rfl)) hFacts
  have hOb := conjRight (open3 (show ScopedProof Γ (cutMemberDNE4 m k) 0 from .hyp 8 rfl)) hFacts
  have hO := conjLeft (open3 (show ScopedProof Γ cutMemberDNE5 0 from .hyp 9 rfl)) hOb
  have hBa := conjRight (open3 (show ScopedProof Γ (cutMemberDNE6 m k) 0 from .hyp 10 rfl)) hOb
  have hG : ScopedProof Γa (unaryAt (belowG m k) 3 0) 3 := by
    rw [belowGAtExact]
    apply ScopedProof.allI
    apply ScopedProof.impI
    let Γu := fullGeneratorAtom 0 (.var 1) (.var 0)::Γa.map Formula.shift
    change ScopedProof Γu (ltAtom (.var 0) (.lit (code (B m k)))) 4
    have hgb : ScopedProof Γu (shiftedFormula 4 (gBelowBoundStatement m k)) 4 := by
      rw [← shiftedFormulaSucc]
      exact weakenLeft (shift (shift3' (show ScopedProof Γ (gBelowBoundStatement m k) 0 from .hyp 1 rfl)))
    have hgb' : ScopedProof Γu (.imp (OAtom 0 (.var 1))
      (.imp (ltAtom (.var 1) (.lit (code (B m k))))
        (.imp (fullGeneratorAtom 0 (.var 1) (.var 0)) (ltAtom (.var 0) (.lit (code (B m k))))))) 4 :=
      specializeShifted [1,0] (by decide) hgb
    exact .impE (.impE (.impE hgb' (weakenLeft (shift hO))) (weakenLeft (shift hBa))) (.hyp 0 rfl)
  have hInt := specializeShifted [0] (by decide)
    (shift3' (show ScopedProof Γ (.all (internalRNFormula m k)) 0 from .hyp 2 rfl))
  rw [shiftedSpecializeOne] at hInt
  have hr : ScopedProof Γa (.imp (legalAtom (.var 0))
      (.imp (ltAtom (.var 0) (.lit (code (B m k))))
        (.imp (unaryAt (belowG m k) 3 0) (unaryAt (RNFormula m k) 3 0)))) 3 := hInt
  have hRN := ScopedProof.impE (ScopedProof.impE (ScopedProof.impE hr hLa) hBa) hG
  have hAll := ScopedProof.impE (subsetAt 0 (by decide) (shift3'
    (show ScopedProof Γ (subset (RNFormula m k) (allRowsConclusion m)) 0 from .hyp 3 rfl))) hRN
  have hRow := ScopedProof.impE (subsetAt 0 (by decide) (shift3'
    (show ScopedProof Γ (subset (allRowsConclusion m) (allRowsClause 0)) 0 from .hyp 4 rfl))) hAll
  have hV : ScopedProof Γa (rowAtom 0 (.var 0)) 3 := .impE hRow hO
  exact sliceIntro 0 (by decide) hE hV

end ScopedProof

def cutMemberProgram (m k : Nat) (hm : 0<m)
    (hAll : RowProgram m (subset (RNFormula m k) (allRowsConclusion m))) :
    RowProgram m (cutMemberStatement m k) :=
  RowRoster.compile (ScopedProof.cutMember m k)
    (RowRoster.cons (RowProgram.arithmetic m (cutLegalAxiom m m k) (by prefix_bounded))
      (RowRoster.cons (RowProgram.arithmetic m (gBelowBoundAxiom m m k) (by prefix_bounded))
        (RowRoster.cons (internalRNProgram m k hAll) (RowRoster.cons hAll
          (RowRoster.cons (allRowsProjection m 0 m hm)
            (RowRoster.cons (RowProgram.dne m 3 (legalAtom (.var 2)))
              (RowRoster.cons (RowProgram.dne m 3 (ltAtom (.var 2) (.lit (code (D 0 (B m k))))))
                (RowRoster.cons (RowProgram.dne m 3 (legalAtom (.var 0)))
                  (RowRoster.cons (RowProgram.dne m 3 ((OAtom 0 (.var 0)).conj
                    (ltAtom (.var 0) (.lit (code (B m k)))))) (RowRoster.cons
                      (RowProgram.dne m 3 (OAtom 0 (.var 0)))
                      (RowRoster.cons (RowProgram.dne m 3 (ltAtom (.var 0) (.lit (code (B m k)))))
                        (RowRoster.nil m))))))))))))

def cutCoverDNE1 : Formula := allClose 1 (dneStatement (legalAtom (.var 0)))
def cutCoverDNE2 (m k : Nat) : Formula :=
  allClose 2 (dneStatement (ltAtom (.var 1) (.lit (code (D 0 (B m k))))))
def cutCoverDNE3 : Formula := allClose 2 (dneStatement (unaryAt cutAlphabet 2 0))

def cutCoverageRoster (m k : Nat) : List Formula :=
  [cutTagStatement m k,cutMemberStatement m k,cutCoverDNE1,cutCoverDNE2 m k,cutCoverDNE3]

namespace ScopedProof

def cutCoverage (m k : Nat) :
    ScopedProof (cutCoverageRoster m k) (subset (finiteCutFormula m k) (wordDomain cutAlphabet)) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.impI
  let Γ := cutCoverageRoster m k
  let C := finiteCutFormula m k
  let Γt := C::Γ.map Formula.shift
  change ScopedProof Γt (wordDomain cutAlphabet) 1
  have hC : ScopedProof Γt ((legalAtom (.var 0)).conj (ltAtom (.var 0) (.lit (code (D 0 (B m k)))))) 1 :=
    .hyp 0 rfl
  have hL := conjLeft (weakenLeft (openShifted (show ScopedProof Γ cutCoverDNE1 0 from .hyp 2 rfl))) hC
  apply conjI hL
  apply ScopedProof.allI
  apply ScopedProof.impI
  let M := memberAtom (.var 0) (.var 1)
  let Γp := M::Γt.map Formula.shift
  change ScopedProof Γp (unaryAt cutAlphabet 2 0) 2
  let open2 {q} (h : ScopedProof Γ (allClose 2 q) 0) : ScopedProof Γp q 2 :=
    weakenLeft (openShifted (weakenLeft (openShifted h)))
  have hRt : ScopedProof Γp ((legalAtom (.var 1)).conj (ltAtom (.var 1) (.lit (code (D 0 (B m k)))))) 2 :=
    weakenLeft (shift hC)
  have hB := conjRight (open2 (show ScopedProof Γ (cutCoverDNE2 m k) 0 from .hyp 3 rfl)) hRt
  have hd := open2 (show ScopedProof Γ cutCoverDNE3 0 from .hyp 4 rfl)
  have htag : ScopedProof Γp (existsF (cutTagMatrix m k)) 2 :=
    open2 (show ScopedProof Γ (cutTagStatement m k) 0 from .hyp 0 rfl)
  have hLeg : ScopedProof Γp (legalAtom (.var 1)) 2 := weakenLeft (shift hL)
  have hM : ScopedProof Γp M 2 := .hyp 0 rfl
  apply existsElim hd htag
  let Γa := cutTagMatrix m k::Γp.map Formula.shift
  change ScopedProof Γa (unaryAt cutAlphabet 2 0).shift 3
  rw [unaryAtShift]; unfold cutAlphabet; rw [sliceFormulaAt]
  let lift1 {q} (h : ScopedProof Γp q 2) : ScopedProof Γa q.shift 3 := weakenLeft (shift h)
  have hc := ScopedProof.impE (ScopedProof.impE (ScopedProof.impE
    (show ScopedProof Γa (cutTagMatrix m k) 3 from .hyp 0 rfl) (lift1 hLeg))
    (lift1 hB)) (lift1 hM)
  have hC' : ScopedProof Γa (unaryAt C 3 2) 3 := by
    rw [← unaryAtShift,← unaryAtShiftSelf]
    exact lift1 (weakenLeft (shift (show ScopedProof Γt C 1 from .hyp 0 rfl)))
  have h := weakenLeft (q:=cutTagMatrix m k) (openShifted (open2
    (show ScopedProof Γ (cutMemberStatement m k) 0 from .hyp 1 rfl)))
  exact .impE (.impE (.impE h hC') (lift1 hM)) hc

end ScopedProof

def cutCoverageProgram (m k : Nat) (hm : 0<m)
    (hAll : RowProgram m (subset (RNFormula m k) (allRowsConclusion m))) :
    RowProgram m (subset (finiteCutFormula m k) (wordDomain cutAlphabet)) :=
  RowRoster.compile (ScopedProof.cutCoverage m k)
    (RowRoster.cons (RowProgram.arithmetic m (cutTagAxiom m m k) (by prefix_bounded))
      (RowRoster.cons (cutMemberProgram m k hm hAll)
        (RowRoster.cons (RowProgram.dne m 1 (legalAtom (.var 0)))
          (RowRoster.cons (RowProgram.dne m 2 (ltAtom (.var 1) (.lit (code (D 0 (B m k))))))
            (RowRoster.cons (RowProgram.dne m 2 (unaryAt cutAlphabet 2 0)) (RowRoster.nil m))))))

/-- The final genuine finite Buchholz cut induction reader, once the
single explicit RN all-rows theorem is supplied as an actual program. -/
def finiteCutProgramFromAllRows (m k : Nat) (hm : 0<m) (P : Formula)
    (hAll : RowProgram m (subset (RNFormula m k) (allRowsConclusion m))) :
    RowProgram m (transfinite (finiteCutFormula m k) orderTemplate P) :=
  let C := finiteCutFormula m k
  let Q := Formula.imp C P
  let Bnd := boundInvariant (wordDomain cutAlphabet) Q
  let hSlice := (RowProgram.sliceLift m 0 (rowAtom 0 (.var 0)) Bnd).impE
    (RowProgram.rowTI m 0 hm (pullbackFormula 0 Bnd))
  RowProgram.restrict m C (wordDomain cutAlphabet) wordLtAtom P
    (cutCoverageProgram m k hm hAll) (RowProgram.wordLift m cutAlphabet Q hSlice)

#print axioms cutMemberProgram
#print axioms cutCoverageProgram
#print axioms finiteCutProgramFromAllRows

end ParameterFreeReaders.ObjectID
