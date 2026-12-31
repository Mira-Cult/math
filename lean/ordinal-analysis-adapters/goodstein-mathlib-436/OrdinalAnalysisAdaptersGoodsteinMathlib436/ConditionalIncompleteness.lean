import L2Logic.ProvabilityLogic
import OrdinalAnalysisAdaptersGoodsteinMathlib436.ConditionalTaggedSource

/-! Bind the actual conditional-order source reduction to the chosen
proof predicate's derivability conditions. The internal code-to-box
identification and HBL/diagonal derivations are explicit hypotheses;
the source cut exclusion and incompleteness inference are proved. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge Aperture.PRA.Packed.ConditionalOrder
variable {T : L2.Form→Prop}

def noAcceptedCode (p : PR 1) : L2.Form :=
  .all0 4 (.neg (conditionalAccepted p (.var 4)))

def rightCutAt (p dom : PR 1) (r : PR 2) (a : Nat) :=
  (taggedCutWO p dom r).subst0 5 (.num a)

private theorem safeClosedSubst (x : Nat) (t : Term) (h : t.vars=[]) (A : L2.Form) :
    SafeSubst0 x t A := by
  induction A with
  | eq _ _ => trivial
  | lt _ _ => trivial
  | mem _ _ => trivial
  | imp _ _ ih jh => exact ⟨ih,jh⟩
  | neg _ ih => exact ih
  | all1 _ _ ih => exact ih
  | all0 y _ ih =>
    by_cases e:y=x
    · exact Or.inl e
    · exact Or.inr ⟨by simp [h],ih⟩

theorem fixedRightCutExcludesProof (p dom : PR 1) (r : PR 2) (a : Nat) :
    D T [] (.imp (rightCutAt p dom r a) (noAcceptedCode p)) := by
  have d := taggedRightCutExcludesProof (T:=T) p dom r
  have all : D T [] (.all0 5 (.imp (taggedCutWO p dom r) (noAcceptedCode p))) := gen0 d (by simp)
  have h := all0Elim all (.num a) (safeClosedSubst 5 (.num a) (PALogic.PATrace.vars_num _) _)
  have fresh : 5∉(noAcceptedCode p).freeNumVars := by
    change 5∉(L2.Form.all0 4 (.neg (conditionalAccepted p (.var 4)))).freeNumVars
    have fresh' : 5∉(conditionalAccepted p (.var 4)).freeNumVars :=
      graphFreshNumber _ _ _ 5 (fun _=>by simp [Term.vars]) (by decide)
    simp [L2.Form.freeNumVars,List.mem_filter,fresh']
  change D T [] (.imp (rightCutAt p dom r a) ((noAcceptedCode p).subst0 5 (.num a))) at h
  rw [substNumFresh _ _ _ fresh] at h
  exact h

/-- The selected arithmetic proof predicate for contradiction must be
related by an actual source implication to the chosen internal box.
This is the substantive coding hypothesis used in Gödel II. -/
theorem noAcceptedImpliesInternalConsistency (p : PR 1) (box : L2.Form→L2.Form)
    (code : D T [] (.imp (box L2.Form.bot) (.neg (noAcceptedCode p)))) :
    D T [] (.imp (noAcceptedCode p) (.imp (box L2.Form.bot) L2.Form.bot)) := by
  apply introImp
  apply introImp
  let Γ := [noAcceptedCode p,box L2.Form.bot]
  have no : D T Γ (noAcceptedCode p) := hyp (by simp [Γ])
  have neg : D T Γ (.neg (noAcceptedCode p)) :=
    mp (weaken code (by simp)) (hyp (by simp [Γ]))
  exact mp (mp ((under T Γ).ex_falso _ _) neg) no

theorem conditionalWOUnprovable (p : PR 1) (box : L2.Form→L2.Form)
    (H : DerivabilityConditions T box) (consistent : ¬D T [] L2.Form.bot)
    (code : D T [] (.imp (box L2.Form.bot) (.neg (noAcceptedCode p)))) :
    ¬D T [] (conditionalWO p) :=
  secondIncompleteness H consistent _ (implicationTrans (conditionalWOExcludesProof p)
    (noAcceptedImpliesInternalConsistency p box code))

theorem taggedRightCutUnprovable (p dom : PR 1) (r : PR 2) (a : Nat) (box : L2.Form→L2.Form)
    (H : DerivabilityConditions T box) (consistent : ¬D T [] L2.Form.bot)
    (code : D T [] (.imp (box L2.Form.bot) (.neg (noAcceptedCode p)))) :
    ¬D T [] (rightCutAt p dom r a) :=
  secondIncompleteness H consistent _ (implicationTrans (fixedRightCutExcludesProof p dom r a)
    (noAcceptedImpliesInternalConsistency p box code))

#print axioms fixedRightCutExcludesProof
#print axioms conditionalWOUnprovable
#print axioms taggedRightCutUnprovable
end L2Logic.ACA0.Context
