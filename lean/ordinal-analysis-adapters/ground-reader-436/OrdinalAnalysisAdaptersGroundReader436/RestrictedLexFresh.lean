import OrdinalAnalysisAdaptersGroundReader436.RestrictedLexOpen
/-! Free-variable exactness of lexicographic witness opening, used to
open further actual graph witnesses in the same source context. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
namespace L2Logic.RCA0.Least.TupleRows
open L2Logic.L2 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.RCA0.Least (project firstAt lexMinimum)
open L2Logic.ACA0.Context (boundNums substNumFresh formSubstFree formVarRemoved indPrefix)
open Ground.Tuple.Edge.TraceArithmetic (obtainEx)
open PALogic.Spec.PA (Term)

theorem firstFreshAny (p : Form) (x y : Nat) (_hx : 5<x)
    (hf : y∉p.freeNumVars) (hne : y≠x) :
    y∉(firstAt x p).freeNumVars := by
  by_cases h : y=1
  · subst y
    have h' := formVarRemoved (p.subst0 x (v 1)) 1 2 (by decide)
    simp [firstAt,indPrefix,Form.freeNumVars,Term.vars,v,h',hne]
  · by_cases h2 : y=2
    · subst y; simp [firstAt,indPrefix,Form.freeNumVars]
    · exact firstFresh p x y hf h h2 hne

theorem lexFresh (xs : List Nat) (p : Form) (y : Nat)
    (hi : ∀ x∈xs,5<x) (h : y∉xs) (f : y∉p.freeNumVars) :
    y∉(lexMinimum xs p).freeNumVars := by
  induction xs with
  | nil=>exact f
  | cons x xs ih=>
    have hy : y≠x := fun e=>h (by simp [e])
    have tail : y∉xs := fun m=>h (List.mem_cons_of_mem _ m)
    have rest := ih (fun x hx=>hi x (List.mem_cons_of_mem _ hx)) tail
    simp [lexMinimum,Form.ex0,Form.and,Form.freeNumVars,rest,
      firstFreshAny _ _ _ (hi x List.mem_cons_self) (projectFresh _ f) hy]

/-- Strengthened literal opening retains a chosen roster of fresh
external names for further graph/tuple witnesses. -/
theorem openLexFresh {Γ : List Form} (xs keep : List Nat) (p : Form)
    (hi : ∀ x∈xs,5<x) (uniq : xs.Nodup)
    (fresh : ∀ x∈xs,x∉Γ.flatMap Form.freeNumVars)
    (keepNames : ∀ x∈keep,x∉xs ∧ x∉p.freeNumVars ∧ x∉Γ.flatMap Form.freeNumVars)
    (d : D Γ (lexMinimum xs p))
    (finish : ∀ Δ, (∀ f∈Γ,f∈Δ) → D Δ p →
      (∀ f∈minima xs p,D Δ f) → (∀ x∈keep,x∉Δ.flatMap Form.freeNumVars) →
      D Δ Form.bot) : D Γ Form.bot := by
  induction xs generalizing Γ with
  | nil => exact finish Γ (fun _ h=>h) d (by simp [minima]) (fun x hx=>(keepNames x hx).2.2)
  | cons x xs ih =>
    have hd := List.nodup_cons.mp uniq
    apply obtainEx d (fresh x List.mem_cons_self) (by simp [Form.bot,Form.freeNumVars,Term.vars])
    intro row
    let Δ := Γ++[Form.and (lexMinimum xs p) (firstAt x (project xs p))]
    have ready : ∀ y∈xs,y∉Δ.flatMap Form.freeNumVars := by
      intro y hy
      have big := hi y (List.mem_cons_of_mem _ hy)
      have ne : y≠x := fun e=>hd.1 (e▸hy)
      have no : y∉(lexMinimum xs p).freeNumVars :=
        lexBinds xs p y hy (fun z hz=>hi z (List.mem_cons_of_mem _ hz)) hd.2
      have no' := firstFresh (project xs p) x y (projectBinds hy p) (by omega) (by omega) ne
      simp [Δ,Form.and,Form.freeNumVars,no,no',fresh y (List.mem_cons_of_mem _ hy)]
    have kept : ∀ y∈keep,y∉xs ∧ y∉p.freeNumVars ∧ y∉Δ.flatMap Form.freeNumVars := by
      intro y hy
      obtain ⟨n,f,c⟩ := keepNames y hy
      have nx : y≠x := fun e=>n (by simp [e])
      have nr : y∉xs := fun e=>n (List.mem_cons_of_mem _ e)
      have lc := lexFresh xs p y (fun z hz=>hi z (List.mem_cons_of_mem _ hz)) nr f
      have fc := firstFreshAny (project xs p) x y (hi x List.mem_cons_self) (projectFresh xs f) nx
      refine ⟨nr,f,?_⟩
      simp [Δ,Form.and,Form.freeNumVars,c,lc,fc]
    apply ih (fun z hz=>hi z (List.mem_cons_of_mem _ hz)) hd.2 ready kept (left row)
    intro Θ incl result obligations fixed
    apply finish Θ (fun f hf=>incl f (List.mem_append_left _ hf)) result _ fixed
    intro f hf
    rcases List.mem_cons.mp hf with rfl|h
    · exact weaken (right row) incl
    · exact obligations f h
#print axioms openLexFresh
end L2Logic.RCA0.Least.TupleRows
