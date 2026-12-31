import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.SmallPriorStep

namespace ParameterFreeReaders.ObjectID
open Buchholz RowRealizability

def ltBoundTransStatement (b : Nat) : Formula := allClose 2
  (.imp (ltAtom (.var 0) (.var 1)) (.imp (ltAtom (.var 1) (.lit b)) (ltAtom (.var 0) (.lit b))))

theorem ltBoundTransTruth (b : Nat) (ν : Nat → Nat) :
    formulaTruth rowPrefixTruth ν (ltBoundTransStatement b) := by
  intro t s hs ht
  exact (rowLTTruth _ _).mpr (Buchholz.trans ((rowLTTruth _ _).mp hs) ((rowLTTruth _ _).mp ht))

def ltBoundTransAxiom (grade b : Nat) : ExtendedIDAxiom rowPrefixSignature grade :=
  .universal (ltBoundTransStatement b)
    (by simp [ltBoundTransStatement,allClose,Formula.universalQF,Formula.qf,ltAtom])
    (by simp [ltBoundTransStatement,allClose,Formula.vars,Argument.vars,ltAtom])
    (by simp [ltBoundTransStatement,allClose,AvoidFrom,rowSymbol,ltAtom]) (ltBoundTransTruth b)

def rnGood (m k : Nat) : Formula := goodTemplate (RNFormula m k) (allRowsConclusion m)

def smallClosureStatement (m k i : Nat) : Formula := allClose 2
  (.imp (unaryAt (RNFormula m k) 2 1) (.imp (unaryAt (rnGood m k) 2 1)
    (.imp (belowNat (smallAll m)) (smallClause i))))

def smallCloseDNE1 : Formula := allClose 2 (dneStatement (legalAtom (.var 0)))
def smallCloseDNE2 (i : Nat) : Formula :=
  allClose 2 (dneStatement ((OAtom i (.var 0)).conj (priorRows i)))
def smallCloseDNE3 (i : Nat) : Formula := allClose 2 (dneStatement (OAtom i (.var 0)))
def smallCloseDNE4 (m k : Nat) : Formula :=
  allClose 2 (dneStatement ((rnAtPrior m 2 1).conj (rnAtBound m k 2 1)))
def smallCloseDNE5 (m k : Nat) : Formula := allClose 2 (dneStatement (rnAtBound m k 2 1))

def smallClosureRoster (m k i : Nat) : List Formula :=
  [smallPriorStatement m i m,ltBoundTransStatement (code (B m k)),
    subset (allRowsConclusion m) (allRowsClause i),smallCloseDNE1,smallCloseDNE2 i,smallCloseDNE3 i,
    smallCloseDNE4 m k,smallCloseDNE5 m k]

theorem priorRowsAtZero (m k : Nat) : unaryAt (priorRows m) k 0=priorRows m := by
  calc
    unaryAt (priorRows m) k 0=(priorRows m).rename id :=
      Formula.renameOnVars _ _ _ (fun v hv => by rw [priorRowsVars m v hv]; rfl)
    _ = priorRows m := (priorRows m).rename_id

namespace ScopedProof

/-- One component of the actual code-induction closure. The prior
rows are obtained by the strictly smaller-code proof, yielding RN(s);
then the stated RN predecessor hypothesis at t gives V_i(s). -/
def smallClosure (m k i : Nat) :
    ScopedProof (smallClosureRoster m k i) (smallClosureStatement m k i) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := smallClosureRoster m k i
  let R := RNFormula m k
  let Q := allRowsConclusion m
  let H := belowNat (smallAll m)
  let G := unaryAt (rnGood m k) 2 1
  let O := OAtom i (.var 1)
  let L := ltAtom (.var 0) (.var 1)
  let Γs := guard i::L::O::H::G::unaryAt R 2 1::shiftContext 2 Γ
  change ScopedProof Γs (rowAtom i (.var 0)) 2
  let lift6 {q} (h : ScopedProof (shiftContext 2 Γ) q 2) : ScopedProof Γs q 2 :=
    weakenLeft (weakenLeft (weakenLeft (weakenLeft (weakenLeft (weakenLeft h)))))
  let open2 {q} (h : ScopedProof Γ (allClose 2 q) 0) : ScopedProof Γs q 2 :=
    lift6 (openShifted (openShifted h))
  have hR : ScopedProof Γs (unaryAt R 2 1) 2 := .hyp 5 rfl
  have hH : ScopedProof Γs H 2 := .hyp 3 rfl
  have hO : ScopedProof Γs O 2 := .hyp 2 rfl
  have hL : ScopedProof Γs L 2 := .hyp 1 rfl
  have hG : ScopedProof Γs (guard i) 2 := .hyp 0 rfl
  have hP := ScopedProof.impE (ScopedProof.impE (ScopedProof.impE (ScopedProof.impE
    (open2 (show ScopedProof Γ (smallPriorStatement m i m) 0 from .hyp 0 rfl)) hH) hO) hL) hG
  have hGuard : ScopedProof Γs ((legalAtom (.var 0)).conj ((OAtom i (.var 0)).conj (priorRows i))) 2 := hG
  have hLeg := conjLeft (open2 (show ScopedProof Γ smallCloseDNE1 0 from .hyp 3 rfl)) hGuard
  have hOi := conjLeft (open2 (show ScopedProof Γ (smallCloseDNE3 i) 0 from .hyp 5 rfl))
    (conjRight (open2 (show ScopedProof Γ (smallCloseDNE2 i) 0 from .hyp 4 rfl)) hGuard)
  have hRt : ScopedProof Γs ((rnAtLegal 2 1).conj ((rnAtPrior m 2 1).conj (rnAtBound m k 2 1))) 2 := by
    rwa [rnAtExact] at hR
  have hBound := conjRight (open2 (show ScopedProof Γ (smallCloseDNE5 m k) 0 from .hyp 7 rfl))
    (conjRight (open2 (show ScopedProof Γ (smallCloseDNE4 m k) 0 from .hyp 6 rfl)) hRt)
  have hB := ScopedProof.impE (ScopedProof.impE
    (open2 (show ScopedProof Γ (ltBoundTransStatement (code (B m k))) 0 from .hyp 1 rfl)) hL) hBound
  have hRN : ScopedProof Γs (unaryAt R 2 0) 2 := by
    unfold R
    rw [rnAtExact]
    unfold rnAtPrior
    rw [priorRowsAtZero]
    exact conjI hLeg (conjI hP hB)
  have hGood : ScopedProof Γs (goodAt R Q 2 1) 2 := by
    have h : ScopedProof Γs G 2 := .hyp 4 rfl
    change ScopedProof Γs (unaryAt (goodTemplate R Q) 2 1) 2 at h
    rwa [goodTemplateAt] at h
  have hAll := ScopedProof.impE (ScopedProof.impE (wordGoodUse 0 (by decide) hGood) hL) hRN
  have hProj : ScopedProof Γs (shiftedFormula 2 (subset Q (allRowsClause i))) 2 :=
    lift6 (shiftTimes (show ScopedProof Γ (subset Q (allRowsClause i)) 0 from .hyp 2 rfl) 2)
  have hRow := ScopedProof.impE (subsetAt 0 (by decide) hProj) hAll
  exact .impE hRow hOi

end ScopedProof

def smallClosureProgram (m k i : Nat) (hi : i<m) :
    RowProgram m (smallClosureStatement m k i) :=
  RowRoster.compile (ScopedProof.smallClosure m k i)
    (RowRoster.cons (smallPriorProgram m i m (Nat.le_refl _))
      (RowRoster.cons (RowProgram.arithmetic m (ltBoundTransAxiom m (code (B m k))) (by prefix_bounded))
        (RowRoster.cons (allRowsProjection m i m hi)
          (RowRoster.cons (RowProgram.dne m 2 (legalAtom (.var 0)))
            (RowRoster.cons (RowProgram.dne m 2 ((OAtom i (.var 0)).conj (priorRows i)))
              (RowRoster.cons (RowProgram.dne m 2 (OAtom i (.var 0)))
                (RowRoster.cons (RowProgram.dne m 2 ((rnAtPrior m 2 1).conj (rnAtBound m k 2 1)))
                  (RowRoster.cons (RowProgram.dne m 2 (rnAtBound m k 2 1)) (RowRoster.nil m)))))))))

def smallProgressStatement (m k : Nat) : Formula := .all
  (.imp (RNFormula m k) (.imp (rnGood m k) (strongNatProgress (smallAll m))))
def smallProgressRoster (m k : Nat) : List Formula := (List.range m).map (smallClosureStatement m k)

namespace ScopedProof

def smallAllBuild {Γ n} : (m : Nat) → (∀ i, i<m → ScopedProof Γ (smallClause i) n) →
    ScopedProof Γ (smallAll m) n
  | 0,_ => .impI (.hyp 0 rfl)
  | m+1,h => conjI (smallAllBuild m (fun i hi => h i (by omega))) (h m (Nat.lt_succ_self _))

/-- The all-smaller-rows predicate is progressive for actual numeric
code order under the two explicit RN predecessor assumptions. -/
def smallProgress (m k : Nat) :
    ScopedProof (smallProgressRoster m k) (smallProgressStatement m k) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.allI
  apply ScopedProof.impI
  let Γ := smallProgressRoster m k
  let R := RNFormula m k
  let G := rnGood m k
  let H := belowNat (smallAll m)
  let Γt := G::R::Γ.map Formula.shift
  let Γs := H::Γt.map Formula.shift
  change ScopedProof Γs (smallAll m) 2
  have hR : ScopedProof Γs (unaryAt R 2 1) 2 := by
    rw [← unaryAtShiftSelf]
    exact weakenLeft (shift (show ScopedProof Γt R 1 from .hyp 1 rfl))
  have hG : ScopedProof Γs (unaryAt G 2 1) 2 := by
    rw [← unaryAtShiftSelf]
    exact weakenLeft (shift (show ScopedProof Γt G 1 from .hyp 0 rfl))
  have hH : ScopedProof Γs H 2 := .hyp 0 rfl
  apply smallAllBuild m
  intro i hi
  have hmem : smallClosureStatement m k i ∈ Γ := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  have h := weakenLeft (q:=H) (openShifted (weakenLeft (q:=G) (weakenLeft (q:=R) (openShifted
    (show ScopedProof Γ (smallClosureStatement m k i) 0 from .hypMem hmem)))))
  exact .impE (.impE (.impE h hR) hG) hH

end ScopedProof

def smallProgressProgram (m k : Nat) : RowProgram m (smallProgressStatement m k) :=
  RowRoster.compile (ScopedProof.smallProgress m k)
    (RowRoster.mapNat m (smallClosureStatement m k) (fun i => i<m) (smallClosureProgram m k)
      (List.range m) (fun _ hi => List.mem_range.mp hi))

#print axioms smallClosureProgram
#print axioms smallProgressProgram

end ParameterFreeReaders.ObjectID
