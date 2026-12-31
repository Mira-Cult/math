import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.RowFormulaHelpers

namespace ParameterFreeReaders.ObjectID
open Buchholz RowRealizability

def belowG (m k : Nat) : Formula :=
  .all (.imp (fullGeneratorAtom 0 (.var 1) (.var 0))
    (ltAtom (.var 0) (.lit (code (B m k)))))

def internalRNFormula (m k : Nat) : Formula :=
  .imp (legalAtom (.var 0)) (.imp (ltAtom (.var 0) (.lit (code (B m k))))
    (.imp (belowG m k) (RNFormula m k)))

def belowGAt (m k t : Nat) : Formula :=
  .all (.imp (fullGeneratorAtom 0 (.var (t+1)) (.var 0))
    (ltAtom (.var 0) (.lit (code (B m k)))))

theorem belowGAtExact (m k n t : Nat) :
    unaryAt (belowG m k) n t=belowGAt m k t := rfl

namespace ScopedProof

def belowGUse {Γ m j k t : _} (u : Nat) (hu : u<k)
    (h : ScopedProof Γ (unaryAt (belowG m j) k t) k) :
    ScopedProof Γ (.imp (fullGeneratorAtom 0 (.var t) (.var u))
      (ltAtom (.var u) (.lit (code (B m j))))) k := by
  rw [belowGAtExact] at h
  exact allE u hu (show ScopedProof Γ (.all (.imp (fullGeneratorAtom 0 (.var (t+1)) (.var 0))
    (ltAtom (.var 0) (.lit (code (B m j)))))) k from h)

end ScopedProof

def internalClauseStatement (m k i : Nat) : Formula :=
  .all (.imp (belowNat (internalRNFormula m k))
    (.imp (legalAtom (.var 0)) (.imp (belowG m k) (priorClause i))))

def internalLegalDNE : Formula := allClose 2 (dneStatement (legalAtom (.var 0)))
def internalODNE (i : Nat) : Formula := allClose 2 (dneStatement (OAtom i (.var 0)))

def internalClauseRoster (m k i : Nat) : List Formula :=
  [fLegalStatement i,fCodeStatement i,fGZeroStatement i,gZeroNestedStatement,
    subset (RNFormula m k) (allRowsConclusion m),subset (allRowsConclusion m) (allRowsClause i),
    internalLegalDNE,internalODNE i]

namespace ScopedProof

/-- A first generator of a legal bounded term satisfies its row.
The only non-arithmetic premise is the actual RN all-rows theorem.
The recursive call is through the explicit strong numerical induction
hypothesis on its strictly smaller native code. -/
def internalClause (m k i : Nat) :
    ScopedProof (internalClauseRoster m k i) (internalClauseStatement m k i) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.allI
  apply ScopedProof.impI
  let Γ := internalClauseRoster m k i
  let X := internalRNFormula m k
  let H := belowNat X
  let L := legalAtom (.var 0)
  let G := belowG m k
  let Γt := G::L::H::Γ.map Formula.shift
  let J := FAtom i (.var 1) (.var 0)
  let Γu := J::Γt.map Formula.shift
  change ScopedProof Γu (rowAtom i (.var 0)) 2
  let open2 {q} (h : ScopedProof Γ (allClose 2 q) 0) : ScopedProof Γu q 2 :=
    weakenLeft (openShifted (weakenLeft (weakenLeft (weakenLeft (openShifted h)))))
  let lift2 {q} (h : ScopedProof Γ q 0) : ScopedProof Γu (shiftedFormula 2 q) 2 := by
    rw [← shiftTwiceFormula]
    exact weakenLeft (shift (weakenLeft (weakenLeft (weakenLeft (shift h)))))
  have hH : ScopedProof Γu (unaryAt H 2 1) 2 := by
    rw [← unaryAtShiftSelf]
    exact weakenLeft (shift (show ScopedProof Γt H 1 from .hyp 2 rfl))
  have hG : ScopedProof Γu (unaryAt G 2 1) 2 := by
    rw [← unaryAtShiftSelf]
    exact weakenLeft (shift (show ScopedProof Γt G 1 from .hyp 0 rfl))
  have hL : ScopedProof Γu (legalAtom (.var 1)) 2 :=
    weakenLeft (shift (show ScopedProof Γt L 1 from .hyp 1 rfl))
  have hJ : ScopedProof Γu J 2 := .hyp 0 rfl
  have hFacts := ScopedProof.impE (ScopedProof.impE
    (open2 (show ScopedProof Γ (fLegalStatement i) 0 from .hyp 0 rfl)) hL) hJ
  have hLegal := conjLeft (open2 (show ScopedProof Γ internalLegalDNE 0 from .hyp 6 rfl)) hFacts
  have hOi := conjRight (open2 (show ScopedProof Γ (internalODNE i) 0 from .hyp 7 rfl)) hFacts
  have hCode := ScopedProof.impE (open2 (show ScopedProof Γ (fCodeStatement i) 0 from .hyp 1 rfl)) hJ
  have hG0 := ScopedProof.impE (open2 (show ScopedProof Γ (fGZeroStatement i) 0 from .hyp 2 rfl)) hJ
  have hB := ScopedProof.impE (belowGUse 0 (by decide) hG) hG0
  have hGu : ScopedProof Γu (unaryAt G 2 0) 2 := by
    change ScopedProof Γu (unaryAt (belowG m k) 2 0) 2
    rw [belowGAtExact]
    apply ScopedProof.allI
    apply ScopedProof.impI
    let Γv := fullGeneratorAtom 0 (.var 1) (.var 0)::Γu.map Formula.shift
    change ScopedProof Γv (ltAtom (.var 0) (.lit (code (B m k)))) 3
    have hNested : ScopedProof Γv
        (.imp (fullGeneratorAtom 0 (.var 2) (.var 1))
          (.imp (fullGeneratorAtom 0 (.var 1) (.var 0)) (fullGeneratorAtom 0 (.var 2) (.var 0)))) 3 :=
      weakenLeft (openShifted (open2 (show ScopedProof Γ gZeroNestedStatement 0 from .hyp 3 rfl)))
    have hGu' := ScopedProof.impE (ScopedProof.impE hNested (weakenLeft (shift hG0))) (.hyp 0 rfl)
    have hGt : ScopedProof Γv (unaryAt G 3 2) 3 := by
      rw [← unaryAtShift]
      exact weakenLeft (shift hG)
    exact .impE (belowGUse 0 (by decide) hGt) hGu'
  have hX := ScopedProof.impE (belowNatUse 0 (by decide) hH) hCode
  have hX' : ScopedProof Γu (.imp (legalAtom (.var 0)) (.imp (ltAtom (.var 0) (.lit (code (B m k))))
    (.imp (unaryAt G 2 0) (unaryAt (RNFormula m k) 2 0)))) 2 := by
    exact hX
  have hRN := ScopedProof.impE (ScopedProof.impE (ScopedProof.impE hX' hLegal) hB) hGu
  have hAll := ScopedProof.impE (subsetAt 0 (by decide) (lift2
    (show ScopedProof Γ (subset (RNFormula m k) (allRowsConclusion m)) 0 from .hyp 4 rfl))) hRN
  have hRow := ScopedProof.impE (subsetAt 0 (by decide) (lift2
    (show ScopedProof Γ (subset (allRowsConclusion m) (allRowsClause i)) 0 from .hyp 5 rfl))) hAll
  exact .impE hRow hOi

end ScopedProof

def internalClauseProgram (m k i : Nat) (hi : i<m)
    (hAll : RowProgram m (subset (RNFormula m k) (allRowsConclusion m))) :
    RowProgram m (internalClauseStatement m k i) :=
  RowRoster.compile (ScopedProof.internalClause m k i)
    (RowRoster.cons (RowProgram.arithmetic m (fLegalAxiom m i) (by prefix_bounded))
      (RowRoster.cons (RowProgram.arithmetic m (fCodeAxiom m i) (by prefix_bounded))
        (RowRoster.cons (RowProgram.arithmetic m (fGZeroAxiom m i) (by prefix_bounded))
          (RowRoster.cons (RowProgram.arithmetic m (gZeroNestedAxiom m) (by prefix_bounded))
            (RowRoster.cons hAll (RowRoster.cons (allRowsProjection m i m hi)
              (RowRoster.cons (RowProgram.dne m 2 (legalAtom (.var 0)))
                (RowRoster.cons (RowProgram.dne m 2 (OAtom i (.var 0))) (RowRoster.nil m)))))))))

namespace ScopedProof

/-- The actual finite conjunction of prior clauses, recursively
assembled from their independent literal proofs. -/
def priorRowsBuild {Γ n} : (m : Nat) → (∀ i, i<m → ScopedProof Γ (priorClause i) n) →
    ScopedProof Γ (priorRows m) n
  | 0,_ => .impI (.hyp 0 rfl)
  | m+1,h => conjI (priorRowsBuild m (fun i hi => h i (by omega))) (h m (Nat.lt_succ_self _))

end ScopedProof

def internalProgressRoster (m k : Nat) : List Formula :=
  (List.range m).map (internalClauseStatement m k)

def internalProgressScoped (m k : Nat) :
    ScopedProof (internalProgressRoster m k) (strongNatProgress (internalRNFormula m k)) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := internalProgressRoster m k
  let X := internalRNFormula m k
  let H := belowNat X
  let L := legalAtom (.var 0)
  let Bnd := ltAtom (.var 0) (.lit (code (B m k)))
  let G := belowG m k
  let Γt := G::Bnd::L::H::Γ.map Formula.shift
  change ScopedProof Γt (RNFormula m k) 1
  have hH : ScopedProof Γt H 1 := .hyp 3 rfl
  have hL : ScopedProof Γt L 1 := .hyp 2 rfl
  have hB : ScopedProof Γt Bnd 1 := .hyp 1 rfl
  have hG : ScopedProof Γt G 1 := .hyp 0 rfl
  have hPrior : ScopedProof Γt (priorRows m) 1 := ScopedProof.priorRowsBuild m (fun i hi => by
    have hmem : internalClauseStatement m k i∈Γ := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    have h := ScopedProof.weakenLeft (q:=G) (ScopedProof.weakenLeft (q:=Bnd)
      (ScopedProof.weakenLeft (q:=L) (ScopedProof.weakenLeft (q:=H)
        (ScopedProof.openShifted (show ScopedProof Γ (internalClauseStatement m k i) 0 from .hypMem hmem)))))
    exact .impE (.impE (.impE h hH) hL) hG)
  exact .conjI hL (.conjI hPrior hB)

/-- Actual internal RN theorem, assembled by ordinary code induction
from the single remaining RN all-rows proof program. -/
def internalRNProgram (m k : Nat) (hAll : RowProgram m (subset (RNFormula m k) (allRowsConclusion m))) :
    RowProgram m (.all (internalRNFormula m k)) :=
  (strongNatProgram m (internalRNFormula m k)).impE
    (RowRoster.compile (internalProgressScoped m k)
      (RowRoster.mapNat m (internalClauseStatement m k) (fun i => i<m)
        (fun i hi => internalClauseProgram m k i hi hAll) (List.range m) (fun _ hi => List.mem_range.mp hi)))

#print axioms internalRNProgram
#print axioms internalClauseProgram

end ParameterFreeReaders.ObjectID
