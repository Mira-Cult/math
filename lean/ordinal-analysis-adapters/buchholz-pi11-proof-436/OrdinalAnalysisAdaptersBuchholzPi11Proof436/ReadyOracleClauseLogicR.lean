import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyProofArithmetic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open ReadyProof
variable {B:Bank}{history:PR 2}{op:PR 3}

def closeNElimR (n:Nat)(F:Formula)(σ:Nat→NTerm)(Γ:Sequent)
    (d:ReadyProof.D B history op Γ (closeN n F)):
    ReadyProof.D B history op Γ (F.subst (slotSub n σ)):=by
  induction n generalizing F with
  | zero=>
    have e:slotSub 0 σ=NTerm.var:=by funext i;simp [slotSub]
    rw [e,Formula.subst_var];exact d
  | succ m ih=>
    have d':=ReadyProof.allElim (σ m) d
    change ReadyProof.D B history op Γ ((closeN m F).at (σ m)) at d'
    rw [Formula.at,closeNSubst] at d'
    have h:=ih (F.subst (liftN m (argSub (σ m)))) d'
    rw [Formula.subst_comp,slotSubStep] at h
    exact h

def closeNIntroR (n:Nat)(F:Formula)(Γ:Sequent)
    (d:ReadyProof.D B history op (closeContext n Γ) F):ReadyProof.D B history op Γ (closeN n F):=by
  induction n generalizing Γ with
  | zero=>exact d
  | succ m ih=>exact ReadyProof.allIntro (ih _ d)

noncomputable def impChainElimR (ps:Sequent)(F:Formula)(Γ:Sequent)
    (d:ReadyProof.D B history op Γ (impChain ps F))
    (h:∀ p∈ps,ReadyProof.D B history op Γ p):ReadyProof.D B history op Γ F:=by
  induction ps with
  | nil=>exact d
  | cons p ps ih=>exact ih (ReadyProof.impElim d (h _ List.mem_cons_self)) (fun q hq=>h _ (List.mem_cons_of_mem _ hq))

noncomputable def impChainIntroR (ps:Sequent)(F:Formula)(Γ:Sequent)
    (d:ReadyProof.D B history op (ps++Γ) F):ReadyProof.D B history op Γ (impChain ps F):=by
  induction ps generalizing Γ with
  | nil=>exact d
  | cons p ps ih=>
    apply ReadyProof.impIntro
    apply ih
    exact ReadyProof.weaken (by
      intro q hq
      simp only [List.cons_append,List.mem_cons,List.mem_append] at hq ⊢
      rcases hq with h|h
      · exact Or.inr (Or.inl h)
      · rcases h with h|h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)) d
#print axioms closeNElimR
#print axioms impChainElimR
end ParameterFreeReaders.Buchholz.ID.ND
