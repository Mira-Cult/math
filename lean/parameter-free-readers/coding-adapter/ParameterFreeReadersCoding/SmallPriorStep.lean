import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.SmallRowFormulas

namespace ParameterFreeReaders.ObjectID
open RowRealizability

def smallPriorStepStatement (m i j : Nat) : Formula :=
  allClose 2 (.imp (belowNat (smallAll m)) (.imp (OAtom i (.var 1))
    (.imp (ltAtom (.var 0) (.var 1)) (.imp (guard i) (.imp (priorRows j) (priorClause j))))))

def smallPriorStatement (m i n : Nat) : Formula :=
  allClose 2 (.imp (belowNat (smallAll m)) (.imp (OAtom i (.var 1))
    (.imp (ltAtom (.var 0) (.var 1)) (.imp (guard i) (priorRows n)))))

def smallLowDNE1 (i : Nat) : Formula :=
  allClose 2 (dneStatement ((OAtom i (.var 0)).conj (priorRows i)))
def smallLowDNE2 (i : Nat) : Formula := allClose 2 (dneStatement (priorRows i))

namespace ScopedProof

/-- For j<i the needed row clause is literally present in guard_i. -/
def smallPriorLow (m i j : Nat) :
    ScopedProof [subset (priorRows i) (priorClause j),smallLowDNE1 i,smallLowDNE2 i]
      (smallPriorStepStatement m i j) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := [subset (priorRows i) (priorClause j),smallLowDNE1 i,smallLowDNE2 i]
  let Γs := priorRows j::guard i::ltAtom (.var 0) (.var 1)::OAtom i (.var 1)::
    belowNat (smallAll m)::shiftContext 2 Γ
  change ScopedProof Γs (priorClause j) 2
  let lift5 {q} (h : ScopedProof (shiftContext 2 Γ) q 2) : ScopedProof Γs q 2 :=
    weakenLeft (weakenLeft (weakenLeft (weakenLeft (weakenLeft h))))
  have hG : ScopedProof Γs ((legalAtom (.var 0)).conj ((OAtom i (.var 0)).conj (priorRows i))) 2 :=
    .hyp 1 rfl
  have hp := conjRight (lift5 (openShifted (openShifted (show ScopedProof Γ (smallLowDNE2 i) 0 from .hyp 2 rfl))))
    (conjRight (lift5 (openShifted (openShifted (show ScopedProof Γ (smallLowDNE1 i) 0 from .hyp 1 rfl)))) hG)
  have hProj : ScopedProof Γs (shiftedFormula 2 (subset (priorRows i) (priorClause j))) 2 :=
    lift5 (shiftTimes (show ScopedProof Γ (subset (priorRows i) (priorClause j)) 0 from .hyp 0 rfl) 2)
  have hP : ScopedProof Γs (unaryAt (priorRows i) 2 0) 2 := by
    -- The closed unary guard has no additional numeric parameters.
    unfold unaryAt
    have he : (priorRows i).rename (unaryMap 2 0)=priorRows i := by
      calc
        (priorRows i).rename (unaryMap 2 0)=(priorRows i).rename id :=
          Formula.renameOnVars _ _ _ (fun v hv => by rw [priorRowsVars i v hv]; rfl)
        _ = priorRows i := (priorRows i).rename_id
    rw [he]
    exact hp
  have hC := ScopedProof.impE (priorProjectionAt 0 (by decide) hProj) hP
  exact hC

end ScopedProof

def smallPriorLowProgram (m i j : Nat) (hj : j<i) : RowProgram m (smallPriorStepStatement m i j) :=
  RowRoster.compile (ScopedProof.smallPriorLow m i j)
    (RowRoster.cons (priorProjection m j i hj)
      (RowRoster.cons (RowProgram.dne m 2 ((OAtom i (.var 0)).conj (priorRows i)))
        (RowRoster.cons (RowProgram.dne m 2 (priorRows i)) (RowRoster.nil m))))

def smallHighDNE1 (i : Nat) : Formula :=
  allClose 3 (dneStatement ((OAtom i (.var 1)).conj (unaryAt (priorRows i) 3 1)))
def smallHighDNE2 (i : Nat) : Formula := allClose 3 (dneStatement (OAtom i (.var 1)))
def smallHighDNE3 : Formula := allClose 3 (dneStatement (legalAtom (.var 0)))
def smallHighDNE4 (j : Nat) : Formula := allClose 3 (dneStatement (OAtom j (.var 0)))

def smallHighRoster (m i j : Nat) : List Formula :=
  [fLegalStatement j,fCodeStatement j,fBelowStatement i j,oMonoStatement i j,
    nestedPriorStatement j (priorRows j),smallProjectionStatement m j,
    smallHighDNE1 i,smallHighDNE2 i,smallHighDNE3,smallHighDNE4 j,ltTransStatement,allClose 3 (dneStatement (legalAtom (.var 1)))]

namespace ScopedProof

/-- For j≥i the actual smaller numerical code u supplies Small(u,t)
after inheriting guard_j from the earlier-row clauses already
constructed on s. Every order comparison is the native PR one. -/
def smallPriorHigh (m i j : Nat) :
    ScopedProof (smallHighRoster m i j) (smallPriorStepStatement m i j) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.allI
  apply ScopedProof.impI
  let Γ := smallHighRoster m i j
  let H := belowNat (smallAll m)
  let O := OAtom i (.var 1)
  let L := ltAtom (.var 0) (.var 1)
  let Γs := priorRows j::guard i::L::O::H::shiftContext 2 Γ
  let J := FAtom j (.var 1) (.var 0)
  let Γu := J::Γs.map Formula.shift
  change ScopedProof Γu (rowAtom j (.var 0)) 3
  let lift5 {q} (h : ScopedProof (shiftContext 2 Γ) q 2) : ScopedProof Γs q 2 :=
    weakenLeft (weakenLeft (weakenLeft (weakenLeft (weakenLeft h))))
  let open3 {q} (h : ScopedProof Γ (allClose 3 q) 0) : ScopedProof Γu q 3 :=
    weakenLeft (openShifted (lift5 (openShifted (openShifted h))))
  let shift3' {q} (h : ScopedProof Γ q 0) : ScopedProof Γu (shiftedFormula 3 q) 3 := by
    rw [← shiftedFormulaSucc]
    exact weakenLeft (shift (lift5 (shiftTimes h 2)))
  have hJ : ScopedProof Γu J 3 := .hyp 0 rfl
  have hG : ScopedProof Γu ((legalAtom (.var 1)).conj
      ((OAtom i (.var 1)).conj (unaryAt (priorRows i) 3 1))) 3 := by
    have hh : ScopedProof Γu (guard i).shift 3 :=
      weakenLeft (shift (show ScopedProof Γs (guard i) 2 from .hyp 1 rfl))
    have he : (guard i).shift = (legalAtom (.var 1)).conj ((OAtom i (.var 1)).conj (unaryAt (priorRows i) 3 1)) := by
      unfold guard Formula.shift Formula.conj Formula.neg
      simp only [Formula.rename]
      have hp : (priorRows i).rename Nat.succ = unaryAt (priorRows i) 3 1 :=
        Formula.renameOnVars _ _ _ (fun v hv => by rw [priorRowsVars i v hv]; rfl)
      rw [hp]
      rfl
    rwa [he] at hh
  have hInner := conjRight (open3 (show ScopedProof Γ (smallHighDNE1 i) 0 from .hyp 6 rfl)) hG
  have hOi := conjLeft (open3 (show ScopedProof Γ (smallHighDNE2 i) 0 from .hyp 7 rfl)) hInner
  have hLegDNE : ScopedProof Γu (dneStatement (legalAtom (.var 1))) 3 := by
    exact open3 (show ScopedProof Γ (allClose 3 (dneStatement (legalAtom (.var 1)))) 0 from .hyp 11 rfl)
  have hLegal := conjLeft hLegDNE hG
  have hFacts : ScopedProof Γu ((legalAtom (.var 0)).conj (OAtom j (.var 0))) 3 := by
    have h : ScopedProof Γu (.imp (legalAtom (.var 1)) (.imp J
      ((legalAtom (.var 0)).conj (OAtom j (.var 0))))) 3 :=
      specializeShifted [1,0] (by decide) (shift3' (show ScopedProof Γ (fLegalStatement j) 0 from .hyp 0 rfl))
    exact .impE (.impE h hLegal) hJ
  have hLu := conjLeft (open3 (show ScopedProof Γ smallHighDNE3 0 from .hyp 8 rfl)) hFacts
  have hOu := conjRight (open3 (show ScopedProof Γ (smallHighDNE4 j) 0 from .hyp 9 rfl)) hFacts
  have hPriorS : ScopedProof Γu (unaryAt (priorRows j) 3 1) 3 := by
    have hh : ScopedProof Γu (priorRows j).shift 3 := weakenLeft
      (shift (show ScopedProof Γs (priorRows j) 2 from .hyp 0 rfl))
    have he : (priorRows j).shift=unaryAt (priorRows j) 3 1 :=
      Formula.renameOnVars _ _ _ (fun v hv => by rw [priorRowsVars j v hv]; rfl)
    rwa [he] at hh
  have hNested := specializeShifted [1,0] (by decide)
    (shift3' (show ScopedProof Γ (nestedPriorStatement j (priorRows j)) 0 from .hyp 4 rfl))
  have hNested' : ScopedProof Γu (.imp J (.imp (unaryAt (priorRows j) 3 1) (unaryAt (priorRows j) 3 0))) 3 := by
    let R := shiftedSpecializeMap 3 [1,0]
    have h0 : R 0=0 := rfl
    have h1 : R 1=1 := rfl
    have hp : ∀ v,R (v+2)=v+3 := shiftedSpecializeAbove 3 [1,0]
    unfold nestedPriorBody at hNested
    change ScopedProof Γu ((Formula.imp (FAtom j (.var 1) (.var 0))
      (.imp (unaryAt (priorRows j) 2 1) (unaryAt (priorRows j) 2 0))).rename R) 3 at hNested
    simp only [Formula.rename] at hNested
    rw [unaryAtRename _ R h1 hp,unaryAtRename _ R h0 hp] at hNested
    exact hNested
  have hPu := ScopedProof.impE (ScopedProof.impE hNested' hJ) hPriorS
  have hGuard : ScopedProof Γu (unaryAt (guard j) 3 0) 3 :=
    conjI hLu (conjI hOu hPu)
  have hCode := ScopedProof.impE (show ScopedProof Γu (.imp J (natLTAtom (.var 0) (.var 1))) 3 from
    specializeShifted [1,0] (by decide) (shift3' (show ScopedProof Γ (fCodeStatement j) 0 from .hyp 1 rfl))) hJ
  have hH : ScopedProof Γu (unaryAt H 2 1) 3 := by
    rw [← unaryAtShiftSelf]
    exact weakenLeft (shift (show ScopedProof Γs H 2 from .hyp 4 rfl))
  have hSmall := ScopedProof.impE (belowNatUseMore 0 (by decide) hH) hCode
  change ScopedProof Γu (unaryAt (smallAll m) 2 0) 3 at hSmall
  rw [← binaryAtNatural] at hSmall
  have hClause := ScopedProof.impE (smallProjectionAt 0 2 (by decide) (by decide)
    (shift3' (show ScopedProof Γ (smallProjectionStatement m j) 0 from .hyp 5 rfl))) hSmall
  have hOt : ScopedProof Γu (OAtom i (.var 2)) 3 :=
    weakenLeft (shift (show ScopedProof Γs O 2 from .hyp 3 rfl))
  have hMono : ScopedProof Γu (.imp (OAtom i (.var 2)) (OAtom j (.var 2))) 3 :=
    specializeShifted [2] (by decide) (shift3' (show ScopedProof Γ (oMonoStatement i j) 0 from .hyp 3 rfl))
  have hOj := ScopedProof.impE hMono hOt
  have hBelow : ScopedProof Γu (.imp (OAtom i (.var 1)) (.imp J (ltAtom (.var 0) (.var 1)))) 3 :=
    specializeShifted [1,0] (by decide) (shift3' (show ScopedProof Γ (fBelowStatement i j) 0 from .hyp 2 rfl))
  have hlt := ScopedProof.impE (ScopedProof.impE hBelow hOi) hJ
  have hTrans := open3 (show ScopedProof Γ ltTransStatement 0 from .hyp 10 rfl)
  have hst : ScopedProof Γu (ltAtom (.var 1) (.var 2)) 3 :=
    weakenLeft (shift (show ScopedProof Γs L 2 from .hyp 2 rfl))
  exact .impE (.impE (.impE hClause hOj) (.impE (.impE hTrans hlt) hst)) hGuard

end ScopedProof

def smallPriorHighProgram (m i j : Nat) (hij : i≤j) (hj : j<m) :
    RowProgram m (smallPriorStepStatement m i j) :=
  RowRoster.compile (ScopedProof.smallPriorHigh m i j)
    (RowRoster.cons (RowProgram.arithmetic m (fLegalAxiom m j) (by prefix_bounded))
      (RowRoster.cons (RowProgram.arithmetic m (fCodeAxiom m j) (by prefix_bounded))
        (RowRoster.cons (RowProgram.arithmetic m (fBelowAxiom m i j hij) (by prefix_bounded))
          (RowRoster.cons (RowProgram.arithmetic m (oMonoAxiom m i j hij) (by prefix_bounded))
            (RowRoster.cons (nestedPriorProgram m j j (Nat.le_refl _))
              (RowRoster.cons (smallProjectionProgram m m j hj)
                (RowRoster.cons (RowProgram.dne m 3 ((OAtom i (.var 1)).conj (unaryAt (priorRows i) 3 1)))
                  (RowRoster.cons (RowProgram.dne m 3 (OAtom i (.var 1)))
                    (RowRoster.cons (RowProgram.dne m 3 (legalAtom (.var 0)))
                      (RowRoster.cons (RowProgram.dne m 3 (OAtom j (.var 0)))
                        (RowRoster.cons (RowProgram.arithmetic m (ltTransAxiom m) (by prefix_bounded))
                          (RowRoster.cons (RowProgram.dne m 3 (legalAtom (.var 1))) (RowRoster.nil m)))))))))))))

def smallPriorStepProgram (m i j : Nat) (hj : j<m) :
    RowProgram m (smallPriorStepStatement m i j) :=
  if h : j<i then smallPriorLowProgram m i j h else smallPriorHighProgram m i j (by omega) hj

namespace ScopedProof

def smallPriorEmpty (m i : Nat) : ScopedProof [] (smallPriorStatement m i 0) 0 :=
  .allI (.allI (.impI (.impI (.impI (.impI (.impI (.hyp 0 rfl)))))))

def smallPriorJoin (m i j : Nat) :
    ScopedProof [] (.imp (smallPriorStatement m i j)
      (.imp (smallPriorStepStatement m i j) (smallPriorStatement m i (j+1)))) 0 := by
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := [smallPriorStepStatement m i j,smallPriorStatement m i j]
  let Γs := guard i::ltAtom (.var 0) (.var 1)::OAtom i (.var 1)::belowNat (smallAll m)::shiftContext 2 Γ
  change ScopedProof Γs ((priorRows j).conj (priorClause j)) 2
  let lift4 {q} (h : ScopedProof Γ (allClose 2 q) 0) : ScopedProof Γs q 2 :=
    weakenLeft (weakenLeft (weakenLeft (weakenLeft (openShifted (openShifted h)))))
  have hH : ScopedProof Γs (belowNat (smallAll m)) 2 := .hyp 3 rfl
  have hO : ScopedProof Γs (OAtom i (.var 1)) 2 := .hyp 2 rfl
  have hL : ScopedProof Γs (ltAtom (.var 0) (.var 1)) 2 := .hyp 1 rfl
  have hG : ScopedProof Γs (guard i) 2 := .hyp 0 rfl
  have hp := ScopedProof.impE (ScopedProof.impE (ScopedProof.impE (ScopedProof.impE
    (lift4 (show ScopedProof Γ (smallPriorStatement m i j) 0 from .hyp 1 rfl)) hH) hO) hL) hG
  have hc := ScopedProof.impE (ScopedProof.impE (ScopedProof.impE (ScopedProof.impE
    (lift4 (show ScopedProof Γ (smallPriorStepStatement m i j) 0 from .hyp 0 rfl)) hH) hO) hL) hG
  exact conjI hp (.impE hc hp)

end ScopedProof

/-- Finite primitive recursion on the row index. The strict smaller
code induction hypothesis is visible and consumed in the high case. -/
def smallPriorProgram (m i : Nat) : (n : Nat) → n≤m →
    RowProgram m (smallPriorStatement m i n)
  | 0,_ => RowProgram.logic (ScopedProof.smallPriorEmpty m i)
  | n+1,h =>
    (RowProgram.logic (ScopedProof.smallPriorJoin m i n)).impE
      (smallPriorProgram m i n (by omega)) |>.impE (smallPriorStepProgram m i n (by omega))

#print axioms smallPriorProgram
#print axioms ScopedProof.smallPriorLow
#print axioms ScopedProof.smallPriorHigh

end ParameterFreeReaders.ObjectID
