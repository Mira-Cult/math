import OrdinalAnalysisAdaptersGuardedStockTransport436.ArithmeticFragment
import OrdinalAnalysisAdaptersGuardedController436.GuardedTerminal
import OrdinalAnalysis.Capability.SourceTransport

/-! Terminal lifting and reflection for the actual guarded Board,
restricted to closed numerical equations with a guarded normal
certificate grammar. Invalid input is mapped to a rejected certificate,
not to an admitted dummy proof. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.GuardedStockTransport
open Z3Source RichGentzen RichGentzen.Signed
open StockSponsor.Live.Gentzen (Input)
open OrdinalAnalysis Operational Capability.Reduction
open GuardedTerminal (controller target machine ordinary)
open QuietTerminal (Source State signature)

def invalidCertificate : Tree := .clash .zero .zero

theorem invalidAudit {k : Nat} (h : 1<k) :
    invalidCertificate.audit k (ordinary h).goal = false := by
  simp [invalidCertificate,Tree.audit,Tree.check,ordinary,Input.goal,translate,guards_empty,
    RichGentzen.form]

def reject {k : Nat} (h : 1<k) : Source (controller k) :=
  .guarded (ordinary h) invalidCertificate

theorem inputNone {k : Nat} (h : 1<k) {p : Pf}
    (e : atomInfer k p=none) : input h p=none := by
  unfold input
  split
  · rfl
  · rename_i j ee
    rw [e] at ee
    contradiction

def proofMap {k : Nat} (h : 1<k) : Proof → Source (controller k)
  | .original p =>
      match input h p with
      | none => reject h
      | some i => .original i
  | .certified p t =>
      match input h p with
      | none => reject h
      | some i => .guarded i t

def source (k : Nat) (h : 1<k) : TransportSource (signature (controller k)) where
  Proof := Proof
  Judgment := Equation
  admitted := admitted k
  contradiction _ := False
  infer := sourceInfer k
  normal := sourceNormal k
  ordinaryWitness := ⟨.original reflexiveProof,(.zero,.zero),
    by simp [admitted,reflexiveAccepted h],reflexiveAccepted h⟩

def translation {k : Nat} (h : 1<k) : SourceTranslation (source k h) where
  proof := proofMap h
  judgment := translated

theorem admissionPreserved {k : Nat} (h : 1<k) :
    SourceAdmissionPreserved (source k h) (target h) (translation h) := by
  intro p a
  cases p with
  | certified => exact False.elim a
  | original p =>
    cases e : atomInfer k p with
    | none => simp [source,admitted,e] at a
    | some j =>
      change QuietTerminal.admitted (proofMap h (.original p))
      rw [proofMap,inputSome h e]
      trivial

theorem admissionReflected {k : Nat} (h : 1<k) :
    SourceAdmissionReflected (source k h) (target h) (translation h) := by
  intro p a
  cases p with
  | original p =>
    cases e : atomInfer k p with
    | none =>
      change QuietTerminal.admitted (proofMap h (.original p)) at a
      rw [proofMap,inputNone h e] at a
      exact False.elim a
    | some j => simp [source,admitted,e]
  | certified p t =>
    change QuietTerminal.admitted (proofMap h (.certified p t)) at a
    cases e : atomInfer k p with
    | none =>
      rw [proofMap,inputNone h e] at a
      exact False.elim a
    | some j =>
      rw [proofMap,inputSome h e] at a
      exact False.elim a

theorem judgmentInjective {k : Nat} (h : 1<k) :
    SourceJudgmentInjective (source k h) (translation h) :=
  translatedInjective

/-- The real controller's actual output certificate can be reified
at the retained source proof root. No hypothetical terminal is
manufactured by the translation. -/
theorem terminalLift {k : Nat} (h : 1<k) :
    SourceTerminalLift (source k h) (target h) (machine k) (translation h) := by
  intro p x q a inv fin
  cases p with
  | certified => exact False.elim a
  | original p =>
    cases e : atomInfer k p with
    | none => simp [source,admitted,e] at a
    | some j =>
      change QuietTerminal.invariant (proofMap h (.original p)) x at inv
      change QuietTerminal.finished x q at fin
      cases x with
      | active => exact False.elim fin
      | published i t =>
        have eq := inv.1
        rw [proofMap,inputSome h e] at eq
        have ei := Source.original.inj eq
        subst i
        refine ⟨.certified p t,?_⟩
        change proofMap h (.certified p t)=_
        simp only [proofMap,inputSome h e]

/-- Reflect normalization at the original arithmetic equation,
rather than weakening it to equal translated guarded judgments.
The guarded certificate is independently checked. -/
theorem normalizationReflected {k : Nat} (h : 1<k) :
    SourceNormalizationReflected (source k h) (target h) (translation h) := by
  intro p q a n
  cases p with
  | certified => exact False.elim a
  | original p =>
    cases e : atomInfer k p with
    | none => simp [source,admitted,e] at a
    | some j =>
      let i := Input.closedInput h (Fm.eqN j.1 j.2) p ((atomInferExact _ _ _).mp e)
      have hi : input h p=some i := inputSome h e
      have gi := inputGoal h e hi
      change QuietTerminal.normal (proofMap h (.original p)) (proofMap h q) at n
      rw [proofMap,hi] at n
      cases q with
      | original q =>
        cases eq : atomInfer k q with
        | none =>
          rw [proofMap,inputNone h eq] at n
          have audit := n.2
          change invalidCertificate.audit k (ordinary h).goal=true at audit
          rw [invalidAudit h] at audit
          contradiction
        | some l =>
          rw [proofMap,inputSome h eq] at n
          exact False.elim n
      | certified q t =>
        cases eq : atomInfer k q with
        | none =>
          rw [proofMap,inputNone h eq] at n
          have audit := n.2
          change invalidCertificate.audit k (ordinary h).goal=true at audit
          rw [invalidAudit h] at audit
          contradiction
        | some l =>
          let i' := Input.closedInput h (Fm.eqN l.1 l.2) q ((atomInferExact _ _ _).mp eq)
          have hi' : input h q=some i' := inputSome h eq
          have gj := inputGoal h eq hi'
          rw [proofMap,hi'] at n
          have n' : i.goal=i'.goal ∧ t.audit k i'.goal=true := n
          rw [gi,gj] at n'
          have jl := translatedInjective _ _ n'.1
          subst l
          exact ⟨j,e,eq,n'.2⟩

#print axioms admissionPreserved
#print axioms admissionReflected
#print axioms terminalLift
#print axioms normalizationReflected
end OrdinalAnalysisAdapters.GuardedStockTransport
