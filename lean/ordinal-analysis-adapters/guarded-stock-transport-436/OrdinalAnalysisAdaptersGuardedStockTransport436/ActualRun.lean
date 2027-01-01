import OrdinalAnalysisAdaptersGuardedStockTransport436.ExactInference
import ArithmeticCalculus.LiteralCutObstruction

/-! Every admitted source reaches an actual published Board output.
The one-cut source obstruction itself is a concrete successful example
of the guard-extended calculus, not of original cut-free Stock. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.GuardedStockTransport
open OrdinalAnalysis Operational Capability.Reduction
open RichGentzen Z3Source
open StockSponsor.Live.Gentzen (Input)
open GuardedTerminal (controller target machine)
open QuietTerminal (Source State)

theorem actualSourceRun {k : Nat} (h : 1<k) (p : Pf) (j : Equation)
    (e : atomInfer k p=some j) :
    ∃ (t : Tree) (x : State (controller k)) (ls : List (Label (QuietTerminal.signature (controller k)))),
      Trace (target h) ((machine k).view ((machine k).init (proofMap h (.original p)))) ls x ∧
      (machine k).invariant (proofMap h (.original p)) x ∧
      (target h).finished ((machine k).view x) (proofMap h (.certified p t)) ∧
      sourceNormal k (.original p) (.certified p t) := by
  let i := Input.closedInput h (Fm.eqN j.1 j.2) p ((atomInferExact _ _ _).mp e)
  have hi : input h p=some i := inputSome h e
  have pMap : proofMap h (.original p)=.original i := by rw [proofMap,hi]
  have tMap : proofMap h (.certified p i.result)=.guarded i i.result := by rw [proofMap,hi]
  obtain ⟨ls,run,norm⟩ := GuardedTerminal.actualSuccessfulRun h i
  obtain ⟨inv,fin⟩ := GuardedTerminal.actualPublishedInvariant h i
  refine ⟨i.result,.published i i.result,ls,?_⟩
  rw [pMap,tMap]
  exact ⟨run,inv,fin,normalizationReflected h (.original p) (.certified p i.result)
    (by simp [source,admitted,e]) (by change (target h).normal (proofMap h (.original p)) (proofMap h (.certified p i.result)); rw [pMap,tMap]; exact norm)⟩

/-- The very same theorem whose literal Stock cut-free derivation is
impossible produces an audited guarded normal result, as a genuine
terminal run of the existing controller. -/
theorem oneCutRun :
    ∃ (t : Tree) (x : State (controller 2))
      (ls : List (Label (QuietTerminal.signature (controller 2)))),
      Trace (target (by decide : 1<2))
        ((machine 2).view ((machine 2).init
          (proofMap (by decide : 1<2) (.original LiteralCutObstruction.acceptedProof)))) ls x ∧
      (machine 2).invariant (proofMap (by decide : 1<2)
        (.original LiteralCutObstruction.acceptedProof)) x ∧
      (target (by decide : 1<2)).finished ((machine 2).view x)
        (proofMap (by decide : 1<2) (.certified LiteralCutObstruction.acceptedProof t)) ∧
      sourceNormal 2 (.original LiteralCutObstruction.acceptedProof)
        (.certified LiteralCutObstruction.acceptedProof t) := by
  apply actualSourceRun (by decide) _ ((.add .zero .zero),.zero)
  apply (atomInferExact _ _ _).mpr
  exact LiteralCutObstruction.accepted

theorem oneCutIsGenuine : LiteralCutObstruction.cutFree LiteralCutObstruction.acceptedProof=false :=
  LiteralCutObstruction.noCutFreeProof _ LiteralCutObstruction.accepted

#print axioms actualSourceRun
#print axioms oneCutRun
#print axioms oneCutIsGenuine
end OrdinalAnalysisAdapters.GuardedStockTransport
