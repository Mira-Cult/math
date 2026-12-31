import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.SmallRowClosure

namespace ParameterFreeReaders.ObjectID
open RowRealizability RowReaders

namespace RowProgram

def rowClosure (m i : Nat) (hi : i<m) :
    RowProgram m (progress (guard i) orderTemplate (rowAtom i (.var 0))) :=
  ⟨ProofTrace.rowClosure m i hi,literalClosureLevelTyped arithmeticBaseTy arithmeticBaseTyProperties hi,
    fun Mdl R ν => literalClosureReal Mdl.op R Mdl.base hi ν []⟩

end RowProgram

def allSmall (m : Nat) : Formula := .all (smallAll m)

def allRowsMemberStatement (m k i : Nat) : Formula :=
  .all (.imp (RNFormula m k) (.imp (allSmall m) (allRowsClause i)))

def allRowsMemberDNE1 : Formula := allClose 1 (dneStatement (legalAtom (.var 0)))
def allRowsMemberDNE2 (m k : Nat) : Formula :=
  allClose 1 (dneStatement ((priorRows m).conj (ltAtom (.var 0) (.lit (Buchholz.code (Buchholz.B m k))))))
def allRowsMemberDNE3 (m : Nat) : Formula := allClose 1 (dneStatement (priorRows m))

def allRowsMemberRoster (m k i : Nat) : List Formula :=
  [progress (guard i) orderTemplate (rowAtom i (.var 0)),subset (priorRows m) (priorRows i),
    smallProjectionStatement m i,allRowsMemberDNE1,allRowsMemberDNE2 m k,allRowsMemberDNE3 m]

namespace ScopedProof

/-- With the actual small-code theorem available, the literal row
closure axiom supplies row i at the target t. -/
def allRowsMember (m k i : Nat) :
    ScopedProof (allRowsMemberRoster m k i) (allRowsMemberStatement m k i) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := allRowsMemberRoster m k i
  let R := RNFormula m k
  let S := allSmall m
  let O := OAtom i (.var 0)
  let Γt := O::S::R::Γ.map Formula.shift
  change ScopedProof Γt (rowAtom i (.var 0)) 1
  let open1 {q} (h : ScopedProof Γ (.all q) 0) : ScopedProof Γt q 1 :=
    weakenLeft (weakenLeft (weakenLeft (openShifted h)))
  have hO : ScopedProof Γt O 1 := .hyp 0 rfl
  have hR : ScopedProof Γt ((legalAtom (.var 0)).conj
      ((priorRows m).conj (ltAtom (.var 0) (.lit (Buchholz.code (Buchholz.B m k)))))) 1 := .hyp 2 rfl
  have hL := conjLeft (open1 (show ScopedProof Γ allRowsMemberDNE1 0 from .hyp 3 rfl)) hR
  have hPm := conjLeft (open1 (show ScopedProof Γ (allRowsMemberDNE3 m) 0 from .hyp 5 rfl))
    (conjRight (open1 (show ScopedProof Γ (allRowsMemberDNE2 m k) 0 from .hyp 4 rfl)) hR)
  have hPi := ScopedProof.impE (open1 (show ScopedProof Γ (subset (priorRows m) (priorRows i)) 0 from .hyp 1 rfl)) hPm
  have hGuard : ScopedProof Γt (guard i) 1 := conjI hL (conjI hO hPi)
  have hClosure : ScopedProof Γt (.imp (guard i) (.imp (goodAt (guard i) (rowAtom i (.var 0)) 1 0)
    (rowAtom i (.var 0)))) 1 := by
    have hc : ScopedProof Γ (progress (guard i) orderTemplate (rowAtom i (.var 0))) 0 := .hyp 0 rfl
    change ScopedProof Γ (progress (guard i) wordLtAtom (rowAtom i (.var 0))) 0 at hc
    rw [← wordProgressExact] at hc
    exact open1 hc
  apply ScopedProof.impE (.impE hClosure hGuard)
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let L := ltAtom (.var 0) (.var 1)
  let G := unaryAt (guard i) 2 0
  let Γs := G::L::Γt.map Formula.shift
  change ScopedProof Γs (rowAtom i (.var 0)) 2
  have hSmall : ScopedProof Γs (binaryAt (smallAll m) 2 0 1) 2 := by
    have he : binaryAt (smallAll m) 2 0 1=smallAll m := by
      unfold binaryAt
      have h' : binaryMap 2 0 1=id := by
        funext v; cases v with
        | zero => rfl
        | succ v => cases v <;> rfl
      rw [h',Formula.rename_id]
    rw [he]
    exact weakenLeft (weakenLeft (openShifted (show ScopedProof Γt S 1 from .hyp 1 rfl)))
  have hProj : ScopedProof Γs (shiftedFormula 2 (smallProjectionStatement m i)) 2 := by
    rw [← shiftTwiceFormula]
    exact weakenLeft (weakenLeft (shift (weakenLeft (weakenLeft (weakenLeft
      (shift (show ScopedProof Γ (smallProjectionStatement m i) 0 from .hyp 2 rfl)))))))
  have hClause := ScopedProof.impE (smallProjectionAt 0 1 (by decide) (by decide) hProj) hSmall
  exact .impE (.impE (.impE hClause (weakenLeft (weakenLeft (shift hO)))) (.hyp 1 rfl)) (.hyp 0 rfl)

end ScopedProof

def allRowsMemberProgram (m k i : Nat) (hi : i<m) : RowProgram m (allRowsMemberStatement m k i) :=
  RowRoster.compile (ScopedProof.allRowsMember m k i)
    (RowRoster.cons (RowProgram.rowClosure m i hi)
      (RowRoster.cons (priorPrefix m i m (by omega))
        (RowRoster.cons (smallProjectionProgram m m i hi)
          (RowRoster.cons (RowProgram.dne m 1 (legalAtom (.var 0)))
            (RowRoster.cons (RowProgram.dne m 1 ((priorRows m).conj
              (ltAtom (.var 0) (.lit (Buchholz.code (Buchholz.B m k))))))
              (RowRoster.cons (RowProgram.dne m 1 (priorRows m)) (RowRoster.nil m)))))))

def allRowsFromSmallStatement (m k : Nat) : Formula := .all
  (.imp (RNFormula m k) (.imp (allSmall m) (allRowsConclusion m)))
def allRowsFromSmallRoster (m k : Nat) : List Formula := (List.range m).map (allRowsMemberStatement m k)

namespace ScopedProof

def allRowsBuild {Γ n} : (m : Nat) → (∀ i, i<m → ScopedProof Γ (allRowsClause i) n) →
    ScopedProof Γ (allRowsConclusion m) n
  | 0,_ => .impI (.hyp 0 rfl)
  | m+1,h => conjI (allRowsBuild m (fun i hi => h i (by omega))) (h m (Nat.lt_succ_self _))

def allRowsFromSmall (m k : Nat) :
    ScopedProof (allRowsFromSmallRoster m k) (allRowsFromSmallStatement m k) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := allRowsFromSmallRoster m k
  let R := RNFormula m k
  let S := allSmall m
  let Γt := S::R::Γ.map Formula.shift
  change ScopedProof Γt (allRowsConclusion m) 1
  apply allRowsBuild m
  intro i hi
  have hmem : allRowsMemberStatement m k i ∈ Γ := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  have h := weakenLeft (q:=S) (weakenLeft (q:=R) (openShifted
    (show ScopedProof Γ (allRowsMemberStatement m k i) 0 from .hypMem hmem)))
  exact .impE (.impE h (.hyp 1 rfl)) (.hyp 0 rfl)

end ScopedProof

def allRowsFromSmallProgram (m k : Nat) : RowProgram m (allRowsFromSmallStatement m k) :=
  RowRoster.compile (ScopedProof.allRowsFromSmall m k)
    (RowRoster.mapNat m (allRowsMemberStatement m k) (fun i => i<m) (allRowsMemberProgram m k)
      (List.range m) (fun _ hi => List.mem_range.mp hi))

def rnAllRowsProgressRoster (m k : Nat) : List Formula :=
  [smallProgressStatement m k,.all (strongNatStatement (smallAll m)),allRowsFromSmallStatement m k]

namespace ScopedProof

/-- The actual RN progressivity argument. Strong numerical induction
is materialized on the explicit finite smaller-rows predicate;
the all-rows conclusion then uses literal row closure. -/
def rnAllRowsProgress (m k : Nat) :
    ScopedProof (rnAllRowsProgressRoster m k) (progress (RNFormula m k) orderTemplate (allRowsConclusion m)) 0 := by
  change ScopedProof (rnAllRowsProgressRoster m k) (progress (RNFormula m k) wordLtAtom (allRowsConclusion m)) 0
  rw [← wordProgressExact]
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := rnAllRowsProgressRoster m k
  let R := RNFormula m k
  let G := rnGood m k
  let Γt := G::R::Γ.map Formula.shift
  change ScopedProof Γt (allRowsConclusion m) 1
  let open1 {q} (h : ScopedProof Γ (.all q) 0) : ScopedProof Γt q 1 :=
    weakenLeft (weakenLeft (openShifted h))
  have hProg := ScopedProof.impE (ScopedProof.impE
    (open1 (show ScopedProof Γ (smallProgressStatement m k) 0 from .hyp 0 rfl))
    (show ScopedProof Γt R 1 from .hyp 1 rfl)) (show ScopedProof Γt G 1 from .hyp 0 rfl)
  have hSmall := ScopedProof.impE (open1 (show ScopedProof Γ (.all (strongNatStatement (smallAll m))) 0 from .hyp 1 rfl)) hProg
  exact .impE (.impE (open1 (show ScopedProof Γ (allRowsFromSmallStatement m k) 0 from .hyp 2 rfl))
    (.hyp 1 rfl)) hSmall

end ScopedProof

def rnAllRowsProgressProgram (m k : Nat) :
    RowProgram m (progress (RNFormula m k) orderTemplate (allRowsConclusion m)) :=
  RowRoster.compile (ScopedProof.rnAllRowsProgress m k)
    (RowRoster.cons (smallProgressProgram m k)
      (RowRoster.cons (strongNatUniversalProgram m (smallAll m))
        (RowRoster.cons (allRowsFromSmallProgram m k) (RowRoster.nil m))))

/-- The full materialized RN all-rows theorem. It invokes the
previously checked numerical-cut recursion for the single displayed
induction predicate and the actual literal progressivity proof. -/
def rnAllRowsProgram (m k : Nat) : RowProgram m (subset (RNFormula m k) (allRowsConclusion m)) :=
  (rnTI m k (allRowsConclusion m)).impE (rnAllRowsProgressProgram m k)

/-- Complete literal finite Buchholz cut induction reader. No
external ordinal comparison, accessibility proof, or presumed
induction theorem is an argument to this constructor. -/
def finiteCutTIProgram (m k : Nat) (hm : 0<m) (P : Formula) :
    RowProgram m (transfinite (finiteCutFormula m k) orderTemplate P) :=
  finiteCutProgramFromAllRows m k hm P (rnAllRowsProgram m k)

theorem finiteCutTIProgramLevel (m k : Nat) (hm : 0<m) (P : Formula) :
    LevelTyped m [] (finiteCutTIProgram m k hm P).term
      ((transfinite (finiteCutFormula m k) orderTemplate P).readerType (rowAtomType arithmeticBaseTy m)) :=
  (finiteCutTIProgram m k hm P).level

theorem finiteCutTIProgramReal (m k : Nat) (hm : 0<m) (P : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((transfinite (finiteCutFormula m k) orderTemplate P).real Mdl.op R
      (rowInterpretation Mdl.op R Mdl.base m) ν) (finiteCutTIProgram m k hm P).term [] :=
  (finiteCutTIProgram m k hm P).real Mdl R ν

/-- The literal finite source proof trace of the actual executable reader. -/
def finiteCutProofTrace (m k : Nat) (hm : 0<m) (P : Formula) :
    ProofTrace m (transfinite (finiteCutFormula m k) orderTemplate P) :=
  (finiteCutTIProgram m k hm P).trace

theorem finiteCutProofTraceTerm (m k : Nat) (hm : 0<m) (P : Formula) :
    (finiteCutProofTrace m k hm P).term=(finiteCutTIProgram m k hm P).term := rfl

#print axioms finiteCutProofTraceTerm
#print axioms allRowsMemberProgram
#print axioms rnAllRowsProgressProgram
#print axioms rnAllRowsProgram
#print axioms finiteCutTIProgramLevel
#print axioms finiteCutTIProgramReal

end ParameterFreeReaders.ObjectID
