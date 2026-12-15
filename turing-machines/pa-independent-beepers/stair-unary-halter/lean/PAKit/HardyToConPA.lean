import PAKit.BuchholzHardy
import PAKit.ObjectConEmbed

/-!
# Full PA-Internal Half B: `PAKit.CNF.H_Hardy → StairCore.ObjectCon.ConPA`

Composes:
1. `PAKit.Buchholz.hasProofOfBottom_to_valid_root` (`PAKit.ObjectConEmbed`):
   an object-level PA proof of `⊥` (`StairCore.ObjectCon.hasProofOfBottom`) yields a cut-free
   Buchholz `Valid paOracle` derivation of the empty sequent `nilL` at ordinal `α < τ(k)`
   with shift `0`.
2. `PAKit.Buchholz.valid_root_tau_not_hardy` (`PAKit.BuchholzHardy`) instantiated at
   `paStepOracle`: under `PAKit.CNF.H_Hardy`, no valid root proof code at `nilL`, cut rank `0`,
   and shift `0` can have ordinal `α < τ(k)`.
-/

namespace PAKit.HardyToConPA

open BeeperPA.Spec.PA
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.Buchholz

set_option autoImplicit false

private theorem h_hardy_closed (z : Nat) : z ∉ H_Hardy.freeVars := by
  simp only [H_Hardy, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append]
  rintro ⟨⟨h1 | h2, hne1⟩, hne0⟩
  · rcases (pairT_vars (.succ (.succ (.succ (.var 0)))) (.var 1) z).mp
      (hornDerivable_freeVars tauBody_valid _ z h1) with h | h <;>
      simp [Term.vars] at h <;> omega
  · simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at h2
    exact haltsIn_not_free (z := z) (by simp [Term.vars]; omega)
      (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h2.1

/-- Half B headline theorem: inside `BeeperPA.Spec.PA`, the shared Hardy termination sentence
    `PAKit.CNF.H_Hardy` implies object-level consistency `StairCore.ObjectCon.ConPA`. -/
theorem hardy_implies_ConPA :
    BeeperPA.Spec.PA.Derives (.imp PAKit.CNF.H_Hardy StairCore.ObjectCon.ConPA) := by
  change Prov [] (.imp H_Hardy (.neg StairCore.ObjectCon.hasProofOfBottom))
  refine impI (negI ?_)
  have hEx : Prov [StairCore.ObjectCon.hasProofOfBottom, H_Hardy]
      (exList [hv0, hv1, hv2, hv3, hv4]
        (.and (Valid paOracle (.var hv0) (.var hv1) nilL (.var hv2) .zero .zero)
        (.and (TauO (.var hv3) (.var hv4)) (LtO (.var hv2) (.var hv4))))) :=
    impE (ofDerives hasProofOfBottom_to_valid_root) assumeHead
  suffices hBot : Prov [exList [hv0, hv1, hv2, hv3, hv4]
      (.and (Valid paOracle (.var hv0) (.var hv1) nilL (.var hv2) .zero .zero)
      (.and (TauO (.var hv3) (.var hv4)) (LtO (.var hv2) (.var hv4)))), H_Hardy] .bot from
    cut hEx (weakSub (fun _ hf => by
      rcases List.mem_cons.mp hf with rfl | h1
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1)) hBot)
  have hFr : ∀ z, FreshInCtx z [H_Hardy] ∧ z ∉ Form.bot.freeVars := fun z =>
    ⟨freshInCtx_cons (h_hardy_closed z) (freshInCtx_nil z), by simp [Form.bot, Form.freeVars, Term.vars]⟩
  refine exE_list_fresh_head [hv0, hv1, hv2, hv3, hv4] [0, 1, 2, 3, 4] rfl
    (by decide) (by decide) (by decide) (by decide)
    (allBoundIn_and (valid_boundIn paOracle _ _ _ _ _ _)
      (allBoundIn_and (tauO_boundIn _ _) (cmpO_boundIn _ _ _)))
    (fun y _ => hFr y)
    (fun v hv => ⟨(hFr v).1, (hFr v).2, by
      intro hm
      simp only [exList, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne] at hm
      rcases hm with ⟨⟨⟨⟨⟨hB, h4⟩, h3⟩, h2⟩, h1⟩, h0⟩
      rcases hB with hV | hT | hL
      · have h := (validTuple_vars (.var hv0) (.var hv1) nilL (.var hv2) .zero .zero v).mp
          (hornDerivable_freeVars (validBody_valid paOracle) _ v hV)
        simp [Term.vars] at h
        rcases h with rfl | rfl | rfl <;> contradiction
      · have h := (pairT_vars (.var hv3) (.var hv4) v).mp
          (hornDerivable_freeVars tauBody_valid _ v hT)
        simp [Term.vars] at h
        rcases h with rfl | rfl <;> contradiction
      · have h := (pair3T_vars (.var hv2) (.var hv4) .zero v).mp
          (hornDerivable_freeVars cmpBody_valid _ v hL)
        simp [Term.vars] at h
        rcases h with rfl | rfl <;> contradiction⟩) ?_
  simp (disch := first | omega | decide | (left; decide) | (right; decide)) only
    [substVars, form_subst_and, valid_subst paOracle, tauO_subst, cmpO_subst, nilL, Term.subst, if_neg, ↓reduceIte]
  exact valid_root_tau_not_hardy paStepOracle
    (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
    (termBelow_var (by omega)) (termBelow_var (by omega))
    (weakHead assumeHead) (andEL assumeHead) (andEL (andER assumeHead)) (andER (andER assumeHead))

#print axioms PAKit.HardyToConPA.hardy_implies_ConPA

end PAKit.HardyToConPA
