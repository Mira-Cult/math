import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalGraphClauses
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2 L2Logic.CodedOmega
open L2Logic.ACA0.PRWellFoundedness Aperture.Bridge Aperture.Code Aperture.Batch

theorem allWitness_at {Γ p} (w : Pack (.nat::Γ) (shape p).witness) (x : Nat)
    (e : Env Γ) (f : Nat→Nat) (ρ : DEnv Γ) (i : Nat) (k : Values (shape p).counter) :
    holds (e.den f ρ) (.all0 x p) ((allWitness w x).den f ρ) (.cons i k) ↔
    holds ((body0 e x).den f (extendD ρ i)) p (w.den f (extendD ρ i)) k := by
  change holds ((e.den f ρ).withNum x i) p
    (Values.call [.nat] (shape p).witness ((Pack.abstract [.nat] Γ w).den f ρ) (.cons i .nil)) k ↔ _
  erw [Pack.abstract_den,body0Exact]
  rfl

theorem descWitness_valid {Γ} (p : PR 2) (e : Env Γ) (f : Nat→Nat) (ρ : DEnv Γ)
    (h : StreamEnv f (e.den f ρ))
    (c : Values (shape (descendingGraph (rel p (.var 2) (.var 1)))).counter)
    (edge : ¬Ground.Source.failure p f (headVal c)) :
    holds (e.den f ρ) (descendingGraph (rel p (.var 2) (.var 1))) ((descWitness p e).den f ρ) c := by
  cases c with
  | cons i k =>
    have edge' : test p (f (i+1)) (f i)=1 := Classical.byContradiction edge
    unfold descWitness descendingGraph
    cases k with
    | cons u k' =>
      cases k' with
      | cons v k'' =>
        erw [allWitness_at,allWitness_at,allWitness_at]
        let E:=body3 e
        let δ : DEnv (.nat::.nat::.nat::Γ):=extendD (extendD (extendD ρ i) u) v
        have valid:=descDecision_valid p E
        apply valid.good
        apply (valid.exact f δ).mpr
        change truth (E.den f δ) (g 0 1)→truth (E.den f δ) gNext→_
        unfold E body3 body2
        rw [body0Exact,body0Exact,body0Exact]
        unfold g gNext
        rw [graphMemberTruth _ _ _ _ _ (by decide) (by decide),
            graphMemberTruth _ _ _ _ _ (by decide) (by decide)]
        simp only [DEnvS.withNum,PALogic.Spec.PA.Term.eval]
        simp
        intro hu hv
        have eu: f i=u := (h i u).mp hu
        have ev: f (i+1)=v := (h (i+1) v).mp hv
        unfold rel L2Logic.ACA0.Context.graph
        rw [truth_ofPA,PALogic.PRRepresentation.compileCorrect]
        simp [pairTerms,PALogic.Spec.PA.Term.eval,PALogic.Spec.PA.Term.num]
        have eq : (fun j : Fin 2 => (pairTerms (.var 2) (.var 1) j).eval
            (fun y=>if 2=y then v else if 1=y then u else if 0=y then i else (e.den f ρ).num y)) =
            Aperture.Bridge.cons v (Aperture.Bridge.cons u Fin.elim0) := by
          funext j
          refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun z=>Fin.elim0 z) k) j <;> rfl
        rw [show (fun j : Fin 2 => (PALogic.Spec.PA.Term.eval
          (fun y=>if 2=y then v else if 1=y then u else if 0=y then i else (e.den f ρ).num y)
          (Fin.cases (.var 2) (fun j=>Fin.cases (.var 1) Fin.elim0 j) j))) =
          Aperture.Bridge.cons v (Aperture.Bridge.cons u Fin.elim0) from eq]
        change test p v u=1
        rw [←ev,←eu]
        exact edge'

#print axioms descWitness_valid
end Ground.Elementary.Functional
