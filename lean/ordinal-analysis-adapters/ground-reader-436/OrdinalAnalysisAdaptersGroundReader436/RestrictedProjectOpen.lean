import OrdinalAnalysisAdaptersGroundReader436.RestrictedLexFresh
/-! Generic source existential envelope elimination with a checked
external freshness roster. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace L2Logic.RCA0.Least.TupleRows
open L2Logic.L2 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.RCA0.Least (project)
open PALogic.Spec.PA (Term)
open Ground.Tuple.Edge.TraceArithmetic (obtainEx)
theorem openProject {Γ : List Form} (xs keep : List Nat) (p : Form)
    (uniq : xs.Nodup)
    (fresh : ∀ x∈xs,x∉Γ.flatMap Form.freeNumVars)
    (kept : ∀ x∈keep,x∉xs ∧ x∉p.freeNumVars ∧ x∉Γ.flatMap Form.freeNumVars)
    (witness : D Γ (project xs p))
    (finish : ∀ Δ,(∀ f∈Γ,f∈Δ) → D Δ p →
      (∀ x∈keep,x∉Δ.flatMap Form.freeNumVars) → D Δ Form.bot) : D Γ Form.bot := by
  induction xs generalizing Γ with
  | nil=>exact finish Γ (fun _ h=>h) witness (fun x h=>(kept x h).2.2)
  | cons x xs ih=>
    have hd := List.nodup_cons.mp uniq
    apply obtainEx witness (fresh x List.mem_cons_self) (by simp [Form.bot,Form.freeNumVars,Term.vars])
    intro row
    have f : ∀ y∈xs,y∉(Γ++[project xs p]).flatMap Form.freeNumVars := by
      intro y hy
      simp [fresh y (List.mem_cons_of_mem _ hy),projectBinds hy p]
    have k : ∀ y∈keep,y∉xs ∧ y∉p.freeNumVars ∧
        y∉(Γ++[project xs p]).flatMap Form.freeNumVars := by
      intro y hy
      obtain ⟨a,b,c⟩:=kept y hy
      exact ⟨fun g=>a (List.mem_cons_of_mem _ g),b,by simp [c,projectFresh xs b]⟩
    apply ih hd.2 f k row
    intro Δ inc result fresh'
    exact finish Δ (fun a h=>inc a (List.mem_append_left _ h)) result fresh'
#print axioms openProject
end L2Logic.RCA0.Least.TupleRows
