import ParameterFreeReaders.ObjectIDCompiler
import ParameterFreeReadersCoding.LiteralRows

namespace ParameterFreeReaders.ObjectID
open RowRealizability

/-- Literal finite proof data, with the actual arithmetical guard,
actual predecessor relation, and exact row symbol. The two leastness
instances are discharged to give a closed implication. -/
def actualRowTIProof (i : Nat) (Q : Formula) :=
  Proof.impI (Proof.impI (ProofData.rowTI (guard i) orderTemplate (rowAtom i (.var 0)) Q))

def actualRowTIStatement (i : Nat) (Q : Formula) : Formula :=
  .imp (leastness (guard i) orderTemplate (rowAtom i (.var 0)) (.imp (rowAtom i (.var 0)) Q))
    (.imp (leastness (guard i) orderTemplate (rowAtom i (.var 0)) (guard i))
      (.imp (progress (rowAtom i (.var 0)) orderTemplate Q)
        (subset (rowAtom i (.var 0)) Q)))

theorem needFormulaCast {Γ p q} (h : p=q) (d : Proof Γ p) :
    (cast (congrArg (Proof Γ) h) d).need = d.need := by
  cases h
  rfl

theorem openedInNeed {Γ p} (h : Proof Γ (Formula.all p).shift) :
    (ProofData.openedIn h).need = max h.need 1 := by
  unfold ProofData.openedIn
  change (cast (congrArg (Proof Γ) (Formula.shift_all_inst p))
    (Proof.allE 0 h)).need = max h.need 1
  exact needFormulaCast (Formula.shift_all_inst p) (Proof.allE 0 h)

theorem openedTwiceNeed {Γ p} (h : Proof Γ (Formula.all p).shift.shift) :
    (ProofData.openedTwiceIn h).need = max h.need 1 := by
  unfold ProofData.openedTwiceIn
  change (cast (congrArg (Proof Γ) (twice_open (p:=p)))
    (Proof.allE 0 h)).need = max h.need 1
  exact needFormulaCast (twice_open (p:=p)) (Proof.allE 0 h)

theorem openShiftedNeed {Γ p} (h : Proof Γ (.all p)) :
    (ProofData.openShifted h).need = max (h.need+1) 1 := by
  unfold ProofData.openShifted
  change (cast (congrArg (Proof (Γ.map Formula.shift)) (Formula.shift_all_inst p))
    (Proof.allE 0 (Proof.shiftVars h))).need = max (h.need+1) 1
  exact needFormulaCast (Formula.shift_all_inst p) (Proof.allE 0 (Proof.shiftVars h))

theorem rowProgressNeed (M L W P : Formula) :
    (ProofData.rowProgress M L W P).need=0 := by
  simp only [ProofData.rowProgress,Proof.hypMem,Proof.need,id]
  apply Nat.sub_eq_zero_of_le
  apply Nat.max_le.mpr
  constructor
  · apply Nat.max_le.mpr
    constructor
    · change (ProofData.openedIn (p:=.imp W (.imp (predecessors W L P) P)) _).need ≤ 1
      exact Nat.le_of_eq (openedInNeed _)
    · decide
  · apply Nat.sub_le_sub_right (m:=2) (k:=1)
    apply Nat.max_le.mpr
    constructor
    · apply Nat.max_le.mpr
      constructor
      · apply Nat.max_le.mpr
        constructor
        · change (ProofData.openedIn (p:=.imp L (.imp (underY M) (underY (.imp W P)))) _).need ≤ 2
          exact Nat.le_trans (Nat.le_of_eq (openedInNeed _)) (by change 1 ≤ 2; decide)
        · decide
      · apply Nat.max_le.mpr
        constructor
        · change (ProofData.openedTwiceIn (p:=.imp W M) _).need ≤ 2
          exact Nat.le_trans (Nat.le_of_eq (openedTwiceNeed _)) (by change 1 ≤ 2; decide)
        · decide
    · decide

theorem rowSubsetNeed (M L W : Formula) :
    (ProofData.rowSubset M L W).need=0 := by rfl

theorem subsetContractNeed {Γ W P} (h : Proof Γ (subset W (.imp W P))) :
    (ProofData.subsetContract h).need=h.need := by
  simp only [ProofData.subsetContract,ProofData.weakenLeft,Proof.hypMem,Proof.need]
  have e := openShiftedNeed (p:=.imp W (.imp W P)) h
  change max (max (ProofData.openShifted (p:=.imp W (.imp W P)) h).need 0) 0 - 1 = h.need
  rw [e]
  simp <;> rfl

theorem rowTINeed (M L W Q : Formula) :
    (ProofData.rowTI M L W Q).need=0 := by
  unfold ProofData.rowTI
  change (ProofData.subsetContract _).need=0
  rw [subsetContractNeed]
  simp only [Proof.need]
  change max 0 (max (ProofData.rowProgress M L W Q).need (ProofData.rowSubset M L W).need)=0
  rw [rowProgressNeed,rowSubsetNeed]
  rfl

theorem actualRowTIProof_need (i : Nat) (Q : Formula) :
    (actualRowTIProof i Q).need=0 :=
  rowTINeed _ _ _ _

def actualRowTIReader (i : Nat) (Q : Formula) : Term :=
  (actualRowTIProof i Q).compile id id

theorem actualRowTIReaderTyped (i : Nat) (Q : Formula)
    (atomTy : Nat → Ty) (hpf : ∀ s, (atomTy s).parameterFree) :
    Typed [] (actualRowTIReader i Q) ((actualRowTIStatement i Q).readerType atomTy) :=
  (actualRowTIProof i Q).compileClosedTyped (actualRowTIProof_need i Q) atomTy hpf

theorem actualRowTIReaderReal (i : Nat) (Q : Formula)
    (op : Op) (R : Candidate) (A : AtomReal) (ν : Nat → Nat) :
    RealComp op ((actualRowTIStatement i Q).real op R A ν) (actualRowTIReader i Q) [] :=
  (actualRowTIProof i Q).compileClosedReal (actualRowTIProof_need i Q) op R A ν

#print axioms actualRowTIReaderTyped
#print axioms actualRowTIReaderReal

end ParameterFreeReaders.ObjectID
