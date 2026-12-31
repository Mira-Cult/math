import ParameterFreeReadersCoding.BooleanProofs

namespace ParameterFreeReaders.ObjectID

/-- A literal object proof paired with its checked bound on free
numerical runtime register reads. Combinators carry the scope
invariant compositionally, avoiding re-normalization of a whole
large proof merely to determine its register demand. -/
structure ScopedProof (Γ : List Formula) (p : Formula) (n : Nat) where
  proof : Proof Γ p
  need : proof.need≤n

namespace ScopedProof

def hyp {Γ p n} (i : Nat) (hi : Γ[i]?=some p) : ScopedProof Γ p n :=
  ⟨.hyp i hi,Nat.zero_le _⟩

def hypMem {Γ p n} (h : p∈Γ) : ScopedProof Γ p n :=
  ⟨Proof.hypMem h,Nat.zero_le _⟩

def mono {Γ p n m} (h : ScopedProof Γ p n) (hle : n≤m) : ScopedProof Γ p m :=
  ⟨h.proof,Nat.le_trans h.need hle⟩

def impI {Γ p q n} (h : ScopedProof (p::Γ) q n) : ScopedProof Γ (.imp p q) n :=
  ⟨.impI h.proof,h.need⟩

def impE {Γ p q n} (h : ScopedProof Γ (.imp p q) n) (a : ScopedProof Γ p n) :
    ScopedProof Γ q n := ⟨.impE h.proof a.proof,Nat.max_le.mpr ⟨h.need,a.need⟩⟩

def allI {Γ p n} (h : ScopedProof (Γ.map Formula.shift) p (n+1)) :
    ScopedProof Γ (.all p) n := ⟨.allI h.proof,by have := h.need; change h.proof.need-1≤n; omega⟩

def allE {Γ p n} (i : Nat) (hi : i<n) (h : ScopedProof Γ (.all p) n) :
    ScopedProof Γ (p.inst i) n := ⟨.allE i h.proof,Nat.max_le.mpr ⟨h.need,hi⟩⟩

def allENum {Γ p n} (i : Nat) (h : ScopedProof Γ (.all p) n) :
    ScopedProof Γ (p.atNumeral i) n := ⟨.allENum i h.proof,h.need⟩

def weaken {Γ Δ p n} (sub : ∀ a∈Γ,a∈Δ) (h : ScopedProof Γ p n) :
    ScopedProof Δ p n := ⟨.weaken sub h.proof,h.need⟩

def weakenLeft {Γ p q n} (h : ScopedProof Γ p n) : ScopedProof (q::Γ) p n :=
  ⟨ProofData.weakenLeft h.proof,h.need⟩

def shift {Γ p n} (h : ScopedProof Γ p n) :
    ScopedProof (Γ.map Formula.shift) p.shift (n+1) :=
  ⟨ProofData.shift h.proof,Nat.succ_le_succ h.need⟩

def openedIn {Γ p n} (h : ScopedProof Γ (Formula.all p).shift (n+1)) :
    ScopedProof Γ p (n+1) := ⟨ProofData.openedIn h.proof,by
      rw [openedInNeed]; exact Nat.max_le.mpr ⟨h.need,by omega⟩⟩

def openShifted {Γ p n} (h : ScopedProof Γ (.all p) n) :
    ScopedProof (Γ.map Formula.shift) p (n+1) := ⟨ProofData.openShifted h.proof,by
      rw [openShiftedNeed]; exact Nat.max_le.mpr ⟨Nat.succ_le_succ h.need,by omega⟩⟩

def existsElim {Γ p q n} (hd : ScopedProof Γ (dneStatement q) n)
    (he : ScopedProof Γ (existsF p) n)
    (branch : ScopedProof (p::Γ.map Formula.shift) q.shift (n+1)) : ScopedProof Γ q n :=
  ⟨ProofData.existsElim hd.proof he.proof branch.proof,by
    rw [existsElimNeed]
    exact Nat.max_le.mpr ⟨hd.need,Nat.max_le.mpr ⟨he.need,by have := branch.need; omega⟩⟩⟩

def botDNE (Γ : List Formula) (n : Nat) : ScopedProof Γ (dneStatement .bot) n :=
  .impI (.impE (.hyp 0 rfl) (.impI (.hyp 0 rfl)))

def shiftTwoHyp {Γ p b c n} (d : ScopedProof Γ p n) :
    ScopedProof (c::(b::Γ.map Formula.shift).map Formula.shift) p.shift.shift (n+2) :=
  weakenLeft (shift (weakenLeft (shift d)))

end ScopedProof

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID
namespace ScopedProof

def discharge {Γ p n} (d : ScopedProof Γ p n) :
    ScopedProof [] (dischargeFormula Γ p) n :=
  ⟨d.proof.discharge Γ,by rw [Proof.dischargeNeed]; exact d.need⟩

end ScopedProof
end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID
namespace ScopedProof

def conjI {Γ : List Formula} {p q : Formula} {n : Nat} (a : ScopedProof Γ p n) (b : ScopedProof Γ q n) : ScopedProof Γ (p.conj q) n :=
  ⟨ProofData.conjIntro a.proof b.proof,by rw [conjIntroNeed]; exact Nat.max_le.mpr ⟨a.need,b.need⟩⟩

def conjLeft {Γ : List Formula} {p q : Formula} {n : Nat} (hd : ScopedProof Γ (dneStatement p) n)
    (hc : ScopedProof Γ (p.conj q) n) : ScopedProof Γ p n :=
  ⟨ProofData.conjLeft hd.proof hc.proof,by rw [conjLeftNeed]; exact Nat.max_le.mpr ⟨hd.need,hc.need⟩⟩

def conjRight {Γ : List Formula} {p q : Formula} {n : Nat} (hd : ScopedProof Γ (dneStatement q) n)
    (hc : ScopedProof Γ (p.conj q) n) : ScopedProof Γ q n :=
  ⟨ProofData.conjRight hd.proof hc.proof,by rw [conjRightNeed]; exact Nat.max_le.mpr ⟨hd.need,hc.need⟩⟩

def shiftThree {Γ p n} (h : ScopedProof Γ p n) :
    ScopedProof (((Γ.map Formula.shift).map Formula.shift).map Formula.shift) p.shift.shift.shift (n+3) :=
  shift (shift (shift h))

def openThree {Γ p n} (h : ScopedProof Γ (.all (.all (.all p))) n) :
    ScopedProof (((Γ.map Formula.shift).map Formula.shift).map Formula.shift) p (n+3) :=
  openShifted (openShifted (openShifted h))

end ScopedProof
end ParameterFreeReaders.ObjectID
