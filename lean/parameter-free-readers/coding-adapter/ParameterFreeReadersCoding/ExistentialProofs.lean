import ParameterFreeReaders.ArithmeticWitness
import ParameterFreeReadersCoding.InductionProofs

namespace ParameterFreeReaders.ObjectID
namespace ProofData

/-- Literal existential introduction with a variable witness. -/
def existsIntroVar {Γ : List Formula} {p : Formula} (v : Nat) (d : Proof Γ (p.inst v)) : Proof Γ (existsF p) :=
  .impI (.impE (.allE (p:=.imp p .bot) v (.hyp 0 rfl)) (weakenLeft d))

/-- Literal existential introduction with a numeral witness. -/
def existsIntroNum {Γ : List Formula} {p : Formula} (n : Nat) (d : Proof Γ (p.atNumeral n)) : Proof Γ (existsF p) :=
  .impI (.impE (.allENum (p:=.imp p .bot) n (.hyp 0 rfl)) (weakenLeft d))

/-- Literal existential elimination; only the conclusion's explicit
classical DNE instance is used. The witness variable is fresh, as
enforced by the exact shifted context of the branch. -/
def existsElim {Γ p q} (hd : Proof Γ (dneStatement q))
    (he : Proof Γ (existsF p)) (branch : Proof (p::Γ.map Formula.shift) q.shift) : Proof Γ q := by
  apply Proof.impE hd
  apply Proof.impI
  apply Proof.impE (weakenLeft he)
  apply Proof.allI
  apply Proof.impI
  let Δ := p::(.imp q.shift .bot)::Γ.map Formula.shift
  change Proof Δ .bot
  apply Proof.impE (show Proof Δ (.imp q.shift .bot) from .hypMem (by simp [Δ]))
  exact .weaken (fun f h => by
    rcases List.mem_cons.mp h with heq|hm
    · exact List.mem_cons.mpr (.inl heq)
    · exact List.mem_cons.mpr (.inr (List.mem_cons_of_mem _ hm))) branch

end ProofData

theorem existsIntroVarNeed {Γ : List Formula} {p : Formula} (v : Nat) (d : Proof Γ (p.inst v)) :
    (ProofData.existsIntroVar v d).need=max (v+1) d.need := by
  simp [ProofData.existsIntroVar,ProofData.weakenLeft,Proof.need]
  rfl

theorem existsIntroNumNeed {Γ : List Formula} {p : Formula} (n : Nat) (d : Proof Γ (p.atNumeral n)) :
    (ProofData.existsIntroNum n d).need=d.need := by
  simp [ProofData.existsIntroNum,ProofData.weakenLeft,Proof.need]
  rfl

theorem existsElimNeed {Γ p q} (hd : Proof Γ (dneStatement q))
    (he : Proof Γ (existsF p)) (branch : Proof (p::Γ.map Formula.shift) q.shift) :
    (ProofData.existsElim hd he branch).need=max hd.need (max he.need (branch.need-1)) := by
  simp [ProofData.existsElim,ProofData.weakenLeft,Proof.hypMem,Proof.need,id]
  rfl

#print axioms ProofData.existsElim
#print axioms existsElimNeed

end ParameterFreeReaders.ObjectID
