import ParameterFreeReadersCoding.PrincipalSliceProgress

namespace ParameterFreeReaders.ObjectID

def sliceResultPairDNE (i : Nat) : Formula :=
  allClose 2 (dneStatement (principalPairAtom i (.var 0) (.var 1)))
def sliceResultDomainDNE (D : Formula) : Formula :=
  allClose 2 (dneStatement (unaryAt D 2 0))
def sliceResultGoalDNE (Q : Formula) : Formula := allClose 1 (dneStatement Q)

def sliceResultRoster (i : Nat) (D Q : Formula) : List Formula :=
  [subset D (pullbackFormula i Q),sliceResultPairDNE i,sliceResultDomainDNE D,sliceResultGoalDNE Q]

namespace ScopedProof

/-- A universal conclusion on the actual argument domain transfers
to the existentially coded principal sector. -/
def sliceResult (i : Nat) (D Q : Formula) :
    ScopedProof (sliceResultRoster i D Q) (subset (sliceFormula i D) Q) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.impI
  let Γ := sliceResultRoster i D Q
  let S := sliceFormula i D
  let P := pullbackFormula i Q
  let Γp := S::Γ.map Formula.shift
  change ScopedProof Γp Q 1
  have hd : ScopedProof Γp (dneStatement Q) 1 :=
    weakenLeft (openShifted (show ScopedProof Γ (sliceResultGoalDNE Q) 0 from .hyp 3 rfl))
  apply existsElim hd (show ScopedProof Γp (sliceAt i D 1 0) 1 from .hyp 0 rfl)
  let Γa := sliceBody i D 1 0::Γp.map Formula.shift
  change ScopedProof Γa Q.shift 2
  rw [unaryAtShiftSelf]
  let lift2 {q} (h : ScopedProof Γ (allClose 2 q) 0) : ScopedProof Γa q 2 :=
    weakenLeft (openShifted (weakenLeft (openShifted h)))
  have hc : ScopedProof Γa ((principalPairAtom i (.var 0) (.var 1)).conj (unaryAt D 2 0)) 2 :=
    .hyp 0 rfl
  have hPair := conjLeft (lift2 (show ScopedProof Γ (sliceResultPairDNE i) 0 from .hyp 1 rfl)) hc
  have hD := conjRight (lift2 (show ScopedProof Γ (sliceResultDomainDNE D) 0 from .hyp 2 rfl)) hc
  have hSub : ScopedProof Γa (shiftedFormula 2 (subset D P)) 2 := by
    rw [← shiftTwiceFormula]
    exact weakenLeft (shift (weakenLeft (shift (show ScopedProof Γ (subset D P) 0 from .hyp 0 rfl))))
  have hPr : ScopedProof Γa (.imp (unaryAt D 2 0) (unaryAt P 2 0)) 2 :=
    by
      have h := specializeShifted [0] (by decide) hSub
      have he : shiftedSpecializeMap 2 [0]=unaryMap 2 0 := by
        funext j; cases j with
        | zero => rfl
        | succ j => exact shiftedSpecializeAbove 2 [0] j
      rw [he] at h
      exact h
  have hP := ScopedProof.impE hPr hD
  change ScopedProof Γa (unaryAt (pullbackFormula i Q) 2 0) 2 at hP
  rw [pullbackFormulaAt] at hP
  exact .impE (pullbackUse 1 (by decide) hP) hPair

end ScopedProof

def sliceTIStatement (i : Nat) (D Q : Formula) : Formula :=
  .imp (transfinite D wordLtAtom (pullbackFormula i Q))
    (transfinite (sliceFormula i D) principalLtAtom Q)

def sliceTIRoster (i : Nat) (D Q : Formula) : List Formula :=
  [pairOrderStatement i,sliceProgressPairDNE i,sliceProgressDomainDNE D,sliceProgressGoalDNE Q,
    sliceResultPairDNE i,sliceResultDomainDNE D,sliceResultGoalDNE Q]

/-- Actual finite source transfer of TI to a fixed principal sector.
The only arithmetic input is the exact pair-order implication. -/
def sliceTIScoped (i : Nat) (D Q : Formula) :
    ScopedProof (sliceTIRoster i D Q) (sliceTIStatement i D Q) 0 := by
  apply ScopedProof.impI
  apply ScopedProof.impI
  let S := sliceFormula i D
  let P := pullbackFormula i Q
  let A := transfinite D wordLtAtom P
  let Γ := progress S principalLtAtom Q::A::sliceTIRoster i D Q
  change ScopedProof Γ (subset S Q) 0
  have hp : ScopedProof Γ (principalProgress S Q) 0 := by
    rw [principalProgressExact']
    exact .hyp 0 rfl
  have hpr : ScopedProof Γ (dischargeFormula (sliceProgressRoster i D Q) (wordProgress D P)) 0 :=
    .weaken (by simp) (ScopedProof.sliceProgress i D Q).discharge
  have h1 := ScopedProof.impE hpr hp
  have h2 := ScopedProof.impE h1 (show ScopedProof Γ (sliceProgressGoalDNE Q) 0 from .hyp 5 rfl)
  have h3 := ScopedProof.impE h2 (show ScopedProof Γ (sliceProgressDomainDNE D) 0 from .hyp 4 rfl)
  have h4 := ScopedProof.impE h3 (show ScopedProof Γ (sliceProgressPairDNE i) 0 from .hyp 3 rfl)
  have h5 := ScopedProof.impE h4 (show ScopedProof Γ (pairOrderStatement i) 0 from .hyp 2 rfl)
  change ScopedProof Γ (wordProgress D P) 0 at h5
  rw [wordProgressExact] at h5
  have hAll : ScopedProof Γ (subset D P) 0 := .impE (.hyp 1 rfl) h5
  have hr : ScopedProof Γ (dischargeFormula (sliceResultRoster i D Q) (subset S Q)) 0 :=
    .weaken (by simp) (ScopedProof.sliceResult i D Q).discharge
  have hr1 := ScopedProof.impE hr (show ScopedProof Γ (sliceResultGoalDNE Q) 0 from .hyp 8 rfl)
  have hr2 := ScopedProof.impE hr1 (show ScopedProof Γ (sliceResultDomainDNE D) 0 from .hyp 7 rfl)
  have hr3 := ScopedProof.impE hr2 (show ScopedProof Γ (sliceResultPairDNE i) 0 from .hyp 6 rfl)
  exact .impE hr3 hAll

#print axioms ScopedProof.sliceResult
#print axioms sliceTIScoped

end ParameterFreeReaders.ObjectID
