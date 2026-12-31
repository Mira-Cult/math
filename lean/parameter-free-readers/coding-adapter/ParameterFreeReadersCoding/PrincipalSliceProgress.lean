import ParameterFreeReadersCoding.PrincipalSliceSyntax

namespace ParameterFreeReaders.ObjectID

def pairOrderBody (i : Nat) : Formula :=
  .imp (principalPairAtom i (.var 3) (.var 1))
    (.imp (principalPairAtom i (.var 2) (.var 0))
      (.imp (.atom 0 [.lit 2,.var 0,.var 1]) (ltAtom (.var 2) (.var 3))))
def pairOrderStatement (i : Nat) : Formula := allClose 4 (pairOrderBody i)

def sliceProgressPairDNE (i : Nat) : Formula :=
  allClose 4 (dneStatement (principalPairAtom i (.var 0) (.var 1)))
def sliceProgressDomainDNE (D : Formula) : Formula :=
  allClose 4 (dneStatement (unaryAt D 4 0))
def sliceProgressGoalDNE (Q : Formula) : Formula :=
  allClose 3 (dneStatement (unaryAt Q 3 0))

def sliceProgressRoster (i : Nat) (D Q : Formula) : List Formula :=
  [pairOrderStatement i,sliceProgressPairDNE i,sliceProgressDomainDNE D,sliceProgressGoalDNE Q,
    principalProgress (sliceFormula i D) Q]

theorem shiftedFormulaZero (p : Formula) : shiftedFormula 0 p=p := p.rename_id

theorem shiftTwiceFormula (p : Formula) : p.shift.shift=shiftedFormula 2 p := by
  rw [← shiftedFormulaSucc,← shiftedFormulaSucc,shiftedFormulaZero]

theorem shiftFourFormula (p : Formula) : p.shift.shift.shift.shift=shiftedFormula 4 p := by
  calc
    p.shift.shift.shift.shift = (shiftedFormula 2 p).shift.shift := congrArg (fun q => q.shift.shift) (shiftTwiceFormula p)
    _ = (shiftedFormula 3 p).shift := congrArg Formula.shift (shiftedFormulaSucc 2 p)
    _ = shiftedFormula 4 p := shiftedFormulaSucc 3 p

namespace ScopedProof

/-- Transfer progressivity on a principal sector to progressivity on
its actual term arguments. Only the graph's pair-order implication
and explicit logical DNE instances occur in the finite source roster. -/
def sliceProgress (i : Nat) (D Q : Formula) :
    ScopedProof (sliceProgressRoster i D Q)
      (wordProgress D (pullbackFormula i Q)) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := sliceProgressRoster i D Q
  let S := sliceFormula i D
  let P := pullbackFormula i Q
  let H := goodAt D P 1 0
  let Γt := H::D::Γ.map Formula.shift
  change ScopedProof Γt P 1
  show ScopedProof Γt (pullbackFormula i Q) 1
  apply ScopedProof.allI
  apply ScopedProof.impI
  let E := principalPairAtom i (.var 1) (.var 0)
  let Γp := E::Γt.map Formula.shift
  change ScopedProof Γp (unaryAt Q 2 0) 2
  let liftP {q} (h : ScopedProof Γ q 0) : ScopedProof Γp q.shift.shift 2 :=
    weakenLeft (shift (weakenLeft (weakenLeft (shift h))))
  have hD : ScopedProof Γp (unaryAt D 2 1) 2 := by
    rw [← unaryAtShiftSelf]
    exact weakenLeft (shift (show ScopedProof Γt D 1 from .hyp 1 rfl))
  have hE : ScopedProof Γp E 2 := .hyp 0 rfl
  have hS : ScopedProof Γp (unaryAt S 2 0) 2 := by
    rw [sliceFormulaAt]
    exact sliceIntro 1 (by decide) hE hD
  have hpr : ScopedProof Γp (shiftedFormula 2 (principalProgress S Q)) 2 := by
    rw [← shiftTwiceFormula]
    exact liftP (show ScopedProof Γ (principalProgress S Q) 0 from .hyp 4 rfl)
  apply ScopedProof.impE (.impE (principalProgressAt 0 (by decide) hpr) hS)
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let L := Formula.atom 0 [.lit 2,.var 0,.var 1]
  let Γq := unaryAt S 3 0::L::Γp.map Formula.shift
  change ScopedProof Γq (unaryAt Q 3 0) 3
  have hd : ScopedProof Γq (dneStatement (unaryAt Q 3 0)) 3 :=
    weakenLeft (weakenLeft (openShifted (weakenLeft (openShifted
      (weakenLeft (weakenLeft (openShifted (show ScopedProof Γ (sliceProgressGoalDNE Q) 0 from .hyp 3 rfl))))))))
  have hs : ScopedProof Γq (sliceAt i D 3 0) 3 := by
    rw [← sliceFormulaAt]
    exact .hyp 0 rfl
  apply existsElim hd hs
  let Γa := sliceBody i D 3 0::Γq.map Formula.shift
  change ScopedProof Γa (unaryAt Q 3 0).shift 4
  rw [unaryAtShift]
  let open4 {q} (h : ScopedProof Γ (allClose 4 q) 0) : ScopedProof Γa q 4 :=
    weakenLeft (openShifted (weakenLeft (weakenLeft (openShifted (weakenLeft
      (openShifted (weakenLeft (weakenLeft (openShifted h)))))))))
  have hc : ScopedProof Γa ((principalPairAtom i (.var 0) (.var 1)).conj (unaryAt D 4 0)) 4 :=
    .hyp 0 rfl
  have hQa := conjLeft (open4 (show ScopedProof Γ (sliceProgressPairDNE i) 0 from .hyp 1 rfl)) hc
  have hDa := conjRight (open4 (show ScopedProof Γ (sliceProgressDomainDNE D) 0 from .hyp 2 rfl)) hc
  let liftA {q} (h : ScopedProof Γp q 2) : ScopedProof Γa q.shift.shift 4 :=
    weakenLeft (shift (weakenLeft (weakenLeft (shift h))))
  have hPt : ScopedProof Γa (principalPairAtom i (.var 3) (.var 2)) 4 := liftA hE
  have hLt : ScopedProof Γa (.atom 0 [.lit 2,.var 1,.var 2]) 4 :=
    weakenLeft (shift (show ScopedProof Γq L 3 from .hyp 1 rfl))
  have hOrd : ScopedProof Γa (shiftedFormula 4 (pairOrderStatement i)) 4 := by
    rw [← shiftFourFormula]
    exact liftA (liftP (show ScopedProof Γ (pairOrderStatement i) 0 from .hyp 0 rfl))
  have hOrd' : ScopedProof Γa (.imp (principalPairAtom i (.var 3) (.var 2))
    (.imp (principalPairAtom i (.var 0) (.var 1))
      (.imp (.atom 0 [.lit 2,.var 1,.var 2]) (ltAtom (.var 0) (.var 3))))) 4 :=
    specializeShifted [3,0,2,1] (by decide) hOrd
  have hLT := ScopedProof.impE (ScopedProof.impE (ScopedProof.impE hOrd' hPt) hQa) hLt
  have hIH : ScopedProof Γa (goodAt D P 4 3) 4 := by
    have h0 : ScopedProof Γt H 1 := .hyp 0 rfl
    have h1 : ScopedProof Γp H.shift 2 := weakenLeft (shift h0)
    have h := liftA h1
    change ScopedProof Γa (goodAt D P 1 0).shift.shift.shift 4 at h
    rw [goodAtShift,goodAtShift,goodAtShift] at h
    exact h
  have hp := ScopedProof.impE (ScopedProof.impE (wordGoodUse 0 (by decide) hIH) hLT) hDa
  change ScopedProof Γa (unaryAt (pullbackFormula i Q) 4 0) 4 at hp
  rw [pullbackFormulaAt] at hp
  exact .impE (pullbackUse 1 (by decide) hp) hQa

end ScopedProof

#print axioms ScopedProof.sliceProgress

end ParameterFreeReaders.ObjectID
