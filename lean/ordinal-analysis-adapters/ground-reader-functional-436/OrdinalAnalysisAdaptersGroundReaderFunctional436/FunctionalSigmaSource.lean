import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalSigmaSound
/-! Atomization of every literal prenex Sigma1 formula accepted by
the original RCA0 source grammar. Existential components are packed
by the existing Cantor pairing convention. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2

def sigmaBridge : (p : Form)→(Γ : List Ty)→Env Γ→RCA0.SigmaOne p→SigmaBridge Γ p
  | .neg q,Γ,e,h=>match q with
    | .all0 x b=>match b with
      | .neg p=>
        let d:=sigmaBridge p (.nat::Γ) (body0 e x) (h.resolve_left (by simp [RCA0.Bounded]))
        d.ex x
      | .eq t u => SigmaBridge.ofDecision (boundedDecision (.neg (.all0 x (.eq t u))) Γ e h)
      | .lt t u => SigmaBridge.ofDecision (boundedDecision (.neg (.all0 x (.lt t u))) Γ e h)
      | .mem t X => SigmaBridge.ofDecision (boundedDecision (.neg (.all0 x (.mem t X))) Γ e h)
      | .imp p q => SigmaBridge.ofDecision (boundedDecision (.neg (.all0 x (.imp p q))) Γ e h)
      | .all0 z p => SigmaBridge.ofDecision (boundedDecision (.neg (.all0 x (.all0 z p))) Γ e h)
      | .all1 X p => SigmaBridge.ofDecision (boundedDecision (.neg (.all0 x (.all1 X p))) Γ e h)
    | .eq t u => SigmaBridge.ofDecision (boundedDecision (.neg (.eq t u)) Γ e h)
    | .lt t u => SigmaBridge.ofDecision (boundedDecision (.neg (.lt t u)) Γ e h)
    | .mem t X => SigmaBridge.ofDecision (boundedDecision (.neg (.mem t X)) Γ e h)
    | .imp p q => SigmaBridge.ofDecision (boundedDecision (.neg (.imp p q)) Γ e h)
    | .neg p => SigmaBridge.ofDecision (boundedDecision (.neg (.neg p)) Γ e h)
    | .all1 X p => SigmaBridge.ofDecision (boundedDecision (.neg (.all1 X p)) Γ e h)
  | .eq t u,Γ,e,h=>SigmaBridge.ofDecision (boundedDecision (.eq t u) Γ e h)
  | .lt t u,Γ,e,h=>SigmaBridge.ofDecision (boundedDecision (.lt t u) Γ e h)
  | .mem t X,Γ,e,h=>SigmaBridge.ofDecision (boundedDecision (.mem t X) Γ e h)
  | .imp p q,Γ,e,h=>SigmaBridge.ofDecision (boundedDecision (.imp p q) Γ e h)
  | .all0 x p,Γ,e,h=>SigmaBridge.ofDecision (boundedDecision (.all0 x p) Γ e h)
  | .all1 X p,Γ,e,h=>SigmaBridge.ofDecision (boundedDecision (.all1 X p) Γ e h)

theorem sigmaBridge_valid (p : Form) (Γ : List Ty) (e : Env Γ) (h : RCA0.SigmaOne p) :
    (sigmaBridge p Γ e h).Valid e := by
  fun_induction sigmaBridge p Γ e h
  all_goals first
    | exact SigmaBridge.ex_valid _ _ _ (by assumption)
    | exact SigmaBridge.ofDecision_valid _ _ (boundedDecision_valid _ _ _ _)

#print axioms sigmaBridge
#print axioms sigmaBridge_valid
end Ground.Elementary.Functional
