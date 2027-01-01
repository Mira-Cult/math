import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalSubstitution
/-! Actual free-name dependence of the functional matrix; both
numerical and type-one bound variables are interpreted by challenge
values. This supports the freshness premises of universal introduction. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary.Functional
open L2Logic.L2

theorem termCongr (t : NumTerm) (a b : Nat→Nat) (h : ∀ x∈t.vars,a x=b x) :
    t.eval a=t.eval b := by
  induction t with
  | zero=>rfl
  | var x=>exact h x (by simp [PALogic.Spec.PA.Term.vars])
  | succ t ih=>simp [PALogic.Spec.PA.Term.eval,ih (fun x hx=>h x hx)]
  | add t u it iu=>
    simp only [PALogic.Spec.PA.Term.eval]
    rw [it (fun x hx=>h x (List.mem_append_left _ hx)),iu (fun x hx=>h x (List.mem_append_right _ hx))]
  | mul t u it iu=>
    simp only [PALogic.Spec.PA.Term.eval]
    rw [it (fun x hx=>h x (List.mem_append_left _ hx)),iu (fun x hx=>h x (List.mem_append_right _ hx))]

theorem holdsCongr (p : Form) (a b : DEnvS)
    (hn : ∀ x∈p.freeNumVars,a.num x=b.num x)
    (hs : ∀ X∈p.freeSetVars,a.set X=b.set X)
    (w : Values (shape p).witness) (c : Values (shape p).counter) :
    holds a p w c↔holds b p w c := by
  induction p generalizing a b with
  | eq t u=>
    simp only [holds]
    rw [termCongr t a.num b.num (fun x hx=>hn x (List.mem_append_left _ hx)),
      termCongr u a.num b.num (fun x hx=>hn x (List.mem_append_right _ hx))]
  | lt t u=>
    simp only [holds]
    rw [termCongr t a.num b.num (fun x hx=>hn x (List.mem_append_left _ hx)),
      termCongr u a.num b.num (fun x hx=>hn x (List.mem_append_right _ hx))]
  | mem t X=>
    simp only [holds]
    rw [termCongr t a.num b.num hn,hs X (by simp [Form.freeSetVars])]
  | imp p q ip iq=>
    simp only [holds]
    exact imp_congr (ip a b
      (fun x hx=>hn x (List.mem_append_left _ hx)) (fun X hx=>hs X (List.mem_append_left _ hx)) _ _)
      (iq a b (fun x hx=>hn x (List.mem_append_right _ hx)) (fun X hx=>hs X (List.mem_append_right _ hx)) _ _)
  | neg p ih=>
    simp only [holds]
    exact not_congr (ih a b hn hs _ _)
  | all0 x p ih=>
    cases c with
    | cons n rest=>
      simp only [holds]
      apply ih
      · intro j hj
        by_cases eq : x=j
        · simp [DEnvS.withNum,eq]
        · simp [DEnvS.withNum,eq]
          apply hn
          simp [Form.freeNumVars,hj,Ne.symm eq]
      · exact hs
  | all1 X p ih=>
    cases c with
    | cons n rest=>
      simp only [holds]
      apply ih
      · exact hn
      · intro J hJ
        by_cases eq : X=J
        · simp [DEnvS.withSet,eq]
        · simp [DEnvS.withSet,eq]
          apply hs
          simp [Form.freeSetVars,hJ,Ne.symm eq]

theorem contextCongr (ps : List Form) (a b : DEnvS)
    (hn : ∀ p∈ps,∀ x∈p.freeNumVars,a.num x=b.num x)
    (hs : ∀ p∈ps,∀ X∈p.freeSetVars,a.set X=b.set X)
    (w : Values (contextWitness ps)) (c : Values (contextCounter ps)) :
    contextHolds a ps w c↔contextHolds b ps w c := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    simp only [contextHolds]
    exact and_congr (holdsCongr p a b (hn p (by simp)) (hs p (by simp)) _ _)
      (ih (fun q h=>hn q (List.mem_cons_of_mem _ h))
        (fun q h=>hs q (List.mem_cons_of_mem _ h)) _ _)

theorem contextWithNum (ps : List Form) (e : DEnvS) (x n : Nat)
    (fresh : ∀ p∈ps,x∉p.freeNumVars) (w : Values (contextWitness ps)) (c : Values (contextCounter ps)) :
    contextHolds (e.withNum x n) ps w c↔contextHolds e ps w c := by
  apply contextCongr
  · intro p hp j hj
    have neq : x≠j:=fun e=>fresh p hp (e.symm ▸ hj)
    simp [DEnvS.withNum,neq]
  · intros; rfl

theorem contextWithSet (ps : List Form) (e : DEnvS) (X : Nat) (g : Nat→Nat)
    (fresh : ∀ p∈ps,X∉p.freeSetVars) (w : Values (contextWitness ps)) (c : Values (contextCounter ps)) :
    contextHolds (e.withSet X g) ps w c↔contextHolds e ps w c := by
  apply contextCongr
  · intros; rfl
  · intro p hp j hj
    have neq : X≠j:=fun e=>fresh p hp (e.symm ▸ hj)
    simp [DEnvS.withSet,neq]

#print axioms holdsCongr
#print axioms contextWithNum
#print axioms contextWithSet
end Ground.Elementary.Functional
