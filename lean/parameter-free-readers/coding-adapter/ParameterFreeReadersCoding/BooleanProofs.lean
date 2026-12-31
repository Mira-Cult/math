import ParameterFreeReadersCoding.ExistentialProofs
import ParameterFreeReaders.FormulaRenaming

namespace ParameterFreeReaders.ObjectID
namespace ProofData

/-- Literal introduction/elimination for the existing classical
conjunction encoding. Eliminations expose the exact DNE instance
instead of importing an implicit classical proof-search routine. -/
def conjIntro {Γ : List Formula} {p q : Formula} (hp : Proof Γ p) (hq : Proof Γ q) : Proof Γ (p.conj q) := by
  apply Proof.impI
  exact .impE (.impE (.hyp 0 rfl) (weakenLeft hp)) (weakenLeft hq)

def conjLeft {Γ : List Formula} {p q : Formula} (hd : Proof Γ (dneStatement p)) (hc : Proof Γ (p.conj q)) :
    Proof Γ p := by
  apply Proof.impE hd
  apply Proof.impI
  apply Proof.impE (weakenLeft hc)
  apply Proof.impI
  apply Proof.impI
  exact .impE (.hyp 2 rfl) (.hyp 1 rfl)

def conjRight {Γ : List Formula} {p q : Formula} (hd : Proof Γ (dneStatement q)) (hc : Proof Γ (p.conj q)) :
    Proof Γ q := by
  apply Proof.impE hd
  apply Proof.impI
  apply Proof.impE (weakenLeft hc)
  apply Proof.impI
  apply Proof.impI
  exact .impE (.hyp 2 rfl) (.hyp 0 rfl)

def allApplyVar {Γ p} (n : Nat) (d : Proof Γ (.all p)) :
    Proof Γ (p.inst n) := .allE n d

def allApplyNum {Γ p} (n : Nat) (d : Proof Γ (.all p)) :
    Proof Γ (p.atNumeral n) := .allENum n d

end ProofData

theorem conjIntroNeed {Γ : List Formula} {p q : Formula} (hp : Proof Γ p) (hq : Proof Γ q) :
    (ProofData.conjIntro hp hq).need=max hp.need hq.need := by
  simp [ProofData.conjIntro,ProofData.weakenLeft,Proof.need]
  try rfl

theorem conjLeftNeed {Γ : List Formula} {p q : Formula} (hd : Proof Γ (dneStatement p)) (hc : Proof Γ (p.conj q)) :
    (ProofData.conjLeft hd hc).need=max hd.need hc.need := by
  simp [ProofData.conjLeft,ProofData.weakenLeft,Proof.need]
  try rfl

theorem conjRightNeed {Γ : List Formula} {p q : Formula} (hd : Proof Γ (dneStatement q)) (hc : Proof Γ (p.conj q)) :
    (ProofData.conjRight hd hc).need=max hd.need hc.need := by
  simp [ProofData.conjRight,ProofData.weakenLeft,Proof.need]
  try rfl

#print axioms ProofData.conjIntro
#print axioms ProofData.conjLeft
#print axioms ProofData.conjRight

end ParameterFreeReaders.ObjectID
