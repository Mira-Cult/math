import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryReadyDerive
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyCandidateCore
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyDeriveDischarge
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralGraphEquationReady
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.OracleRelativePackedPRA
import ParameterFreeReadersCoding.EnvEvalOracleEquivalence
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric
open Candidates (PRAReady)
variable {B : Bank} {truth : Nat→List Nat→Bool}
namespace LookupEquiv
variable {xs ys : List Nat} {e : NTerm} {σ : Nat→NTerm} {P Q R S : Formula} {history : PR 2} {op : PR 3}
def ready (h : LookupEquiv B truth xs e σ P Q) (history : PR 2) (op : PR 3) : Prop :=
  PRAReady history op h.forward ∧ PRAReady history op h.backward

theorem readyCast {xs' : List Nat} {e' : NTerm} {σ' : Nat→NTerm} {P' Q' : Formula}
    (hx : xs=xs') (he : e=e') (hσ : σ=σ') (hp : P=P') (hq : Q=Q')
    (h : LookupEquiv B truth xs e σ P Q) (hc : LookupEquiv B truth xs e σ P Q=LookupEquiv B truth xs' e' σ' P' Q')
    (hr : h.ready history op) : (_root_.cast hc h).ready history op := by
  subst xs';subst e';subst σ';subst P';subst Q'; exact hr

theorem refl_ready (xs : List Nat) (e : NTerm) (σ : Nat→NTerm) (P : Formula) :
    (LookupEquiv.refl (B:=B) (truth:=truth) xs e σ P).ready history op := by
  constructor <;> exact Candidates.ND.hyp_ready List.mem_cons_self history op

theorem lookupProofCast_ready {Γ : Sequent} {P Q : Formula} (d : Candidates.ND.Derives B truth Γ P) (h : P=Q)
    (hd : PRAReady history op d) : PRAReady history op (lookupProofCast d h) := by
  subst Q; exact hd

theorem applyForward_ready (h : LookupEquiv B truth xs e σ P Q) (hh : h.ready history op) {Γ : Sequent}
    (hp : Candidates.ND.Derives B truth Γ P) (hr : ∀ i∈xs,Candidates.ND.Derives B truth Γ (lookup e σ i))
    (hpR : PRAReady history op hp) (hrR : ∀ i hi,PRAReady history op (hr i hi)) :
    PRAReady history op (h.applyForward hp hr) := by
  unfold LookupEquiv.applyForward
  apply Candidates.useSequent_ready
  · exact hh.1
  · intro a ha
    split
    · subst a;exact hpR
    · apply lookupProofCast_ready
      exact hrR _ _

theorem applyBackward_ready (h : LookupEquiv B truth xs e σ P Q) (hh : h.ready history op) {Γ : Sequent}
    (hp : Candidates.ND.Derives B truth Γ Q) (hr : ∀ i∈xs,Candidates.ND.Derives B truth Γ (lookup e σ i))
    (hpR : PRAReady history op hp) (hrR : ∀ i hi,PRAReady history op (hr i hi)) :
    PRAReady history op (h.applyBackward hp hr) := by
  unfold LookupEquiv.applyBackward
  apply Candidates.useSequent_ready
  · exact hh.2
  · intro a ha
    split
    · subst a;exact hpR
    · apply lookupProofCast_ready
      exact hrR _ _

theorem neg_ready (h : LookupEquiv B truth xs e σ P Q) (hh : h.ready history op) :
    h.neg.ready history op := by
  constructor
  · unfold LookupEquiv.neg
    repeat' first | exact hh.2 | strip_ready_cast | strip_ready_id | apply PRAReady.weaken | rfl | simp only [Formula.neg_neg]
  · unfold LookupEquiv.neg
    repeat' first | exact hh.1 | strip_ready_cast | strip_ready_id | apply PRAReady.weaken | rfl | simp only [Formula.neg_neg]

theorem conj_ready (h : LookupEquiv B truth xs e σ P Q) (g : LookupEquiv B truth ys e σ R S)
    (hh : h.ready history op) (hg : g.ready history op) : (h.conj g).ready history op := by
  constructor
  · unfold LookupEquiv.conj
    apply Candidates.ND.andIntro_ready
    · apply applyForward_ready h hh
      · apply Candidates.ND.andLeft_ready;apply Candidates.ND.hyp_ready
      · intro i hi; apply Candidates.ND.hyp_ready
    · apply applyForward_ready g hg
      · apply Candidates.ND.andRight_ready;apply Candidates.ND.hyp_ready
      · intro i hi; apply Candidates.ND.hyp_ready
  · unfold LookupEquiv.conj
    apply Candidates.ND.andIntro_ready
    · apply applyBackward_ready h hh
      · apply Candidates.ND.andLeft_ready;apply Candidates.ND.hyp_ready
      · intro i hi; apply Candidates.ND.hyp_ready
    · apply applyBackward_ready g hg
      · apply Candidates.ND.andRight_ready;apply Candidates.ND.hyp_ready
      · intro i hi; apply Candidates.ND.hyp_ready

theorem disj_ready (h : LookupEquiv B truth xs e σ P Q) (g : LookupEquiv B truth ys e σ R S)
    (hh : h.ready history op) (hg : g.ready history op) : (h.disj g).ready history op := by
  unfold LookupEquiv.disj
  apply readyCast (by rfl) (by rfl) (by rfl)
  · simp [Formula.neg,Formula.neg_neg]
  · simp [Formula.neg,Formula.neg_neg]
  · exact neg_ready _ (conj_ready _ _ (neg_ready _ hh) (neg_ready _ hg))
end LookupEquiv
end ParameterFreeReaders.Buchholz.ID.ND

namespace ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
open Aperture.Bridge ParameterFreeReaders.Numeric ParameterFreeReaders.Buchholz.ID.ND
open PRSource (graphAtom graphBody graphFunctional)
variable {B : Bank} {truth : Nat→List Nat→Bool} {history : PR 2} {op : PR 3}
theorem envTermFrom (parity : PRSource.GraphParity truth) (t : NTerm) (e : NTerm) (σ : Nat→NTerm)
    {Γ : Sequent} (hr : ∀ i∈t.free,Candidates.ND.Derives B truth Γ (lookup e σ i))
    (hR : ∀ i hi,PRAReady history op (hr i hi)) : PRAReady history op (ParameterFreeReaders.Buchholz.ID.ND.envTermFrom parity t e σ hr) := by
  cases t <;> unfold ParameterFreeReaders.Buchholz.ID.ND.envTermFrom
  · apply Candidates.useSequent_ready
    · apply envTermGraphVar
    · intro a ha; have he:=List.mem_singleton.mp ha; subst a; exact hR _ _
  · apply Candidates.useSequent_ready
    · apply envTermGraphVar
    · intro a ha; have he:=List.mem_singleton.mp ha; subst a; exact hR _ _
  · apply Candidates.ND.theoremIn_ready;apply envTermGraphConst
end ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
#print axioms ParameterFreeReaders.Buchholz.ID.ND.LookupEquiv.disj_ready
#print axioms ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady.envTermFrom
