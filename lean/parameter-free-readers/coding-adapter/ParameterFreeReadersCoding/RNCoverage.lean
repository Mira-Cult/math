import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.RNMemberSum

namespace ParameterFreeReaders.ObjectID
open Buchholz RowRealizability

namespace ScopedProof

def coverUse {Γ A B P n} (hd : ScopedProof Γ (dneStatement P) n)
    (ha : ScopedProof Γ (.imp A P) n) (hb : ScopedProof Γ (.imp B P) n)
    (hc : ScopedProof Γ (unionFormula A B) n) : ScopedProof Γ P n :=
  ⟨ProofData.coverElim A B P Γ hd.proof ha.proof hb.proof hc.proof,
    Nat.le_trans (coverElimNeed hd.proof ha.proof hb.proof hc.proof)
      (Nat.max_le.mpr ⟨hd.need,Nat.max_le.mpr ⟨ha.need,Nat.max_le.mpr ⟨hb.need,hc.need⟩⟩⟩)⟩

/-- Finite proof recursion eliminating the actual arithmetic tag
disjunction into an arbitrary source formula. -/
def pairCoverElim {Γ k a p Q} (n : Nat)
    (hd : ScopedProof Γ (dneStatement Q) k)
    (hc : ScopedProof Γ (pairCover a p n) k)
    (cases : ∀ i, i<n → ScopedProof Γ (.imp (principalPairAtom i a p) Q) k) :
    ScopedProof Γ Q k :=
  match n with
  | 0 => exfalso hd hc
  | n+1 =>
    let ha : ScopedProof Γ (.imp (pairCover a p n) Q) k :=
      .impI (pairCoverElim n (weakenLeft hd) (.hyp 0 rfl)
        (fun i hi => weakenLeft (cases i (by omega))))
    coverUse hd ha (cases n (Nat.lt_succ_self _)) hc

end ScopedProof

def rnCoverageGoal (m k : Nat) : Formula := sectorSum (rnAlphabet m k) (m+1)
def rnCoverageDNE1 : Formula := allClose 1 (dneStatement (legalAtom (.var 0)))
def rnCoverageDNE2 (m k : Nat) : Formula :=
  allClose 2 (dneStatement ((rnAtPrior m 2 1).conj (rnAtBound m (k+1) 2 1)))
def rnCoverageDNE3 (m k : Nat) : Formula :=
  allClose 2 (dneStatement (rnAtBound m (k+1) 2 1))
def rnCoverageDNE4 (m k : Nat) : Formula :=
  allClose 2 (dneStatement (unaryAt (rnCoverageGoal m k) 2 0))

def rnCoverageRoster (m k : Nat) : List Formula :=
  [rnTagCoverStatement m k,rnCoverageDNE1,rnCoverageDNE2 m k,rnCoverageDNE3 m k,rnCoverageDNE4 m k]
    ++rnMemberRoster m k

namespace ScopedProof

/-- Actual finite source inclusion RN_{m,k+1} in legal words over
the finite union of earlier rows and the high RN_{m,k} sector.
The tag argument is computed and each sector's membership is
obtained by the corresponding checked finite proof. -/
def rnCoverage (m k : Nat) :
    ScopedProof (rnCoverageRoster m k)
      (subset (RNFormula m (k+1)) (wordDomain (rnCoverageGoal m k))) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.impI
  let Γ := rnCoverageRoster m k
  let R := RNFormula m (k+1)
  let S := rnCoverageGoal m k
  let Γt := R::Γ.map Formula.shift
  change ScopedProof Γt (wordDomain S) 1
  have hR : ScopedProof Γt ((legalAtom (.var 0)).conj ((priorRows m).conj
    (ltAtom (.var 0) (.lit (code (B m (k+1))))))) 1 := .hyp 0 rfl
  have hL := conjLeft (weakenLeft (openShifted (show ScopedProof Γ rnCoverageDNE1 0 from .hyp 1 rfl))) hR
  apply conjI hL
  apply ScopedProof.allI
  apply ScopedProof.impI
  let M := memberAtom (.var 0) (.var 1)
  let Γp := M::Γt.map Formula.shift
  change ScopedProof Γp (unaryAt S 2 0) 2
  let open2 {q} (h : ScopedProof Γ (allClose 2 q) 0) : ScopedProof Γp q 2 :=
    weakenLeft (openShifted (weakenLeft (openShifted h)))
  have hR' : ScopedProof Γp (unaryAt R 2 1) 2 := by
    rw [← unaryAtShiftSelf]
    exact weakenLeft (shift (show ScopedProof Γt R 1 from .hyp 0 rfl))
  have hRt : ScopedProof Γp ((rnAtLegal 2 1).conj ((rnAtPrior m 2 1).conj (rnAtBound m (k+1) 2 1))) 2 := by
    rwa [rnAtExact] at hR'
  have hU := conjRight (open2 (show ScopedProof Γ (rnCoverageDNE2 m k) 0 from .hyp 2 rfl)) hRt
  have hB := conjRight (open2 (show ScopedProof Γ (rnCoverageDNE3 m k) 0 from .hyp 3 rfl)) hU
  have hd : ScopedProof Γp (dneStatement (unaryAt S 2 0)) 2 :=
    open2 (show ScopedProof Γ (rnCoverageDNE4 m k) 0 from .hyp 4 rfl)
  have htag : ScopedProof Γp (existsF (rnTagCoverMatrix m k)) 2 :=
    open2 (show ScopedProof Γ (rnTagCoverStatement m k) 0 from .hyp 0 rfl)
  have hLeg : ScopedProof Γp (legalAtom (.var 1)) 2 := weakenLeft (shift hL)
  have hM : ScopedProof Γp M 2 := .hyp 0 rfl
  apply existsElim hd htag
  let Γa := rnTagCoverMatrix m k::Γp.map Formula.shift
  change ScopedProof Γa (unaryAt S 2 0).shift 3
  rw [unaryAtShift]
  let lift1 {q} (h : ScopedProof Γp q 2) : ScopedProof Γa q.shift 3 := weakenLeft (shift h)
  have hc := ScopedProof.impE (ScopedProof.impE (ScopedProof.impE
    (show ScopedProof Γa (rnTagCoverMatrix m k) 3 from .hyp 0 rfl) (lift1 hLeg))
    (lift1 hB)) (lift1 hM)
  have hd' : ScopedProof Γa (dneStatement (unaryAt S 3 1)) 3 := by
    have h := lift1 hd
    change ScopedProof Γa (dneStatement ((unaryAt S 2 0).shift)) 3 at h
    rw [unaryAtShift] at h
    exact h
  have hR'' : ScopedProof Γa (unaryAt R 3 2) 3 := by
    rw [← unaryAtShift]
    exact lift1 hR'
  apply pairCoverElim (m+1) hd' hc
  intro i hi
  have hmem : rnMemberStatement m k i S ∈ Γ := by
    unfold Γ rnCoverageRoster rnMemberRoster S
    apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨i,List.mem_range.mpr hi,rfl⟩
  have h' : ScopedProof Γa (.imp (unaryAt R 3 2)
    (.imp (memberAtom (.var 1) (.var 2))
      (.imp (principalPairAtom i (.var 0) (.var 1)) (unaryAt S 3 1)))) 3 :=
    weakenLeft (openShifted (open2 (show ScopedProof Γ (rnMemberStatement m k i S) 0 from .hypMem hmem)))
  exact .impE (.impE h' hR'') (lift1 hM)

end ScopedProof

namespace RowProgram

def arithmetic (grade : Nat) (a : ExtendedIDAxiom rowPrefixSignature grade) (hb : a.numericBounded prefixLimit) : RowProgram grade a.formula :=
  ⟨ProofTrace.arithmetic a,a.programLevelTyped,fun Mdl R ν => Mdl.axiomReal a hb R ν⟩

def dne (grade n : Nat) (Q : Formula) : RowProgram grade (allClose n (dneStatement Q)) where
  trace := ProofTrace.dne grade n Q
  level := closedDNELevel (rowBaseType arithmeticBaseTy grade) (fun s =>
    ⟨(rowBaseTypeProperties arithmeticBaseTy (fun s =>
      ⟨(arithmeticBaseTyProperties s).1,(arithmeticBaseTyProperties s).2.1⟩) grade s).2,
      rowBaseTypeLevel arithmeticBaseTy (fun s => (arithmeticBaseTyProperties s).2.2) grade s⟩) n Q
  real Mdl R ν := closedDNEReal Mdl.op R _ n Q ν

end RowProgram

def rnCoverageProgram (grade m k : Nat) : RowProgram grade
    (subset (RNFormula m (k+1)) (wordDomain (rnCoverageGoal m k))) :=
  RowRoster.compile (ScopedProof.rnCoverage m k)
    (RowRoster.cons (RowProgram.arithmetic grade (rnTagCoverAxiom grade m k) (by prefix_bounded))
      (RowRoster.cons (RowProgram.dne grade 1 (legalAtom (.var 0)))
        (RowRoster.cons (RowProgram.dne grade 2 ((rnAtPrior m 2 1).conj (rnAtBound m (k+1) 2 1)))
          (RowRoster.cons (RowProgram.dne grade 2 (rnAtBound m (k+1) 2 1))
            (RowRoster.cons (RowProgram.dne grade 2 (unaryAt (rnCoverageGoal m k) 2 0))
              (rnMemberPrograms grade m k))))))

#print axioms ScopedProof.pairCoverElim
#print axioms rnCoverageProgram

end ParameterFreeReaders.ObjectID
