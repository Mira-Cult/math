import OrdinalAnalysisAdaptersGroundReader436.RestrictedLexWitness
/-! Actual elimination of a finite sequence of lexicographic least
witnesses, retaining every individual source first-coordinate obligation. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace L2Logic.RCA0.Least.TupleRows
open L2Logic.L2 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.RCA0.Least (project firstAt lexMinimum)
open L2Logic.ACA0.Context (boundNums boundNums_subst substNumFresh substNumSelf formSubstFree indPrefix)
open PALogic.Spec.PA (Term)
open Ground.Tuple.Edge.TraceArithmetic (obtainEx)
def minima : List Nat→Form→List Form
  | [],_ => []
  | x::xs,p => firstAt x (project xs p)::minima xs p

theorem firstFresh (p : Form) (x y : Nat) (hf : y∉p.freeNumVars)
    (h1 : y≠1) (h2 : y≠2) (hx : y≠x) :
    y∉(firstAt x p).freeNumVars := by
  have sub (q : Form) (a b : Nat) (f : y∉q.freeNumVars) (ne : y≠b) :
      y∉(q.subst0 a (v b)).freeNumVars := by
    intro h
    rcases formSubstFree h with ⟨g,_⟩|g
    · exact f g
    · exact ne (by simpa [Term.vars,v] using g)
  simp [firstAt,indPrefix,Form.freeNumVars,Term.vars,v,h1,h2,hx,sub _ _ _ (sub _ _ _ hf h1) h2]

theorem lexBinds (xs : List Nat) (p : Form) (x : Nat) (h : x∈xs)
    (high : ∀ z∈xs,5<z) (uniq : xs.Nodup) :
    x∉(lexMinimum xs p).freeNumVars := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp h with e|e
    · subst x; simp [lexMinimum,Form.ex0,Form.freeNumVars]
    · have ne : x≠y := by
        intro f; subst x; exact (List.nodup_cons.mp uniq).1 e
      have big := high x h
      have child := ih e (fun z hz=>high z (List.mem_cons_of_mem _ hz)) (List.nodup_cons.mp uniq).2
      have rest := firstFresh (project ys p) y x (projectBinds e p) (by omega) (by omega) ne
      simp [lexMinimum,Form.ex0,Form.and,Form.freeNumVars,child,rest]

/-- Open all least witnesses in the original restricted logic. No choice
of a host-language least tuple is used. The callback receives the actual
row derivation and every original source minimum formula in the same
extended context. -/
theorem openLex {Γ : List Form} (xs : List Nat) (p : Form)
    (high : ∀ x∈xs,5<x) (uniq : xs.Nodup)
    (fresh : ∀ x∈xs,x∉Γ.flatMap Form.freeNumVars)
    (d : D Γ (lexMinimum xs p))
    (finish : ∀ Δ, (∀ f∈Γ,f∈Δ) → D Δ p →
      (∀ f∈minima xs p,D Δ f) → D Δ Form.bot) : D Γ Form.bot := by
  induction xs generalizing Γ with
  | nil => exact finish Γ (fun _ h=>h) d (by simp [minima])
  | cons x xs ih =>
    have hd := List.nodup_cons.mp uniq
    apply obtainEx d (fresh x List.mem_cons_self) (by simp [Form.bot,Form.freeNumVars,Term.vars])
    intro row
    let Δ := Γ++[Form.and (lexMinimum xs p) (firstAt x (project xs p))]
    have ready : ∀ y∈xs,y∉Δ.flatMap Form.freeNumVars := by
      intro y hy
      have big := high y (List.mem_cons_of_mem _ hy)
      have ne : y≠x := fun e=>hd.1 (e▸hy)
      have no : y∉(lexMinimum xs p).freeNumVars :=
        lexBinds xs p y hy (fun z hz=>high z (List.mem_cons_of_mem _ hz)) hd.2
      have no' := firstFresh (project xs p) x y (projectBinds hy p) (by omega) (by omega) ne
      simp [Δ,Form.and,Form.freeNumVars,no,no',fresh y (List.mem_cons_of_mem _ hy)]
    apply ih (fun z hz=>high z (List.mem_cons_of_mem _ hz)) hd.2 ready (left row)
    intro Θ incl result obligations
    apply finish Θ (fun f hf=>incl f (List.mem_append_left _ hf)) result
    intro f hf
    rcases List.mem_cons.mp hf with rfl|h
    · exact weaken (right row) incl
    · exact obligations f h
#print axioms openLex
end L2Logic.RCA0.Least.TupleRows
