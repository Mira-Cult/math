import StockModelSourceGrammar

/-!
**Search terms** · tagged grammar lanes | one-level parser inversion | source term and formula

Generalize StockModelSourceGrammar.proof_node and original_proof_case
using the same table bound for the four tagged lanes. Only the outer clause list
and the arity are host data. All child words remain model elements.
-/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelSourceGrammar
open Bridge Code
open StockSponsorSourceWordCheck (Kind Rule parsePR gateSlots gates dispatch checkAt clauses)
open StockWordFields (const_model field_model push_model tailN)
open StockStackGo (field_fit)
open StockPairRaw (mass_strict head_zero tail_zero)
open StockActualTable (rows result result_at prior_exact)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRArithmetic (field)

variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem tagged_check {n : Nat} (x y : PR n) (k : Kind) (tagged : k ≠ .forms ∧ k ≠ .sequent) :
    checkAt x y k = chooseZero x .zero
      (dispatch x y (one first (one pred x)) (one second (one pred x)) (clauses k)) := by
  cases k <;> first | rfl | exact False.elim (tagged.1 rfl) | exact False.elim (tagged.2 rfl)

theorem syntax_node (k : Kind) (tagged : k ≠ .forms ∧ k ≠ .sequent) (t p : M) :
    Parsed k (consN t p) ↔
      match pickModel t (clauses k) with
      | none => False
      | some ls => at1 lenPR p = lit ls.length ∧ Slots p 0 ls := by
  let w := consN t p
  let a := push w (push (rows StockSponsorSourceWordCheck.step w) Fin.elim0)
  have a0 : a 0 = w := rfl
  have a1 : a 1 = rows StockSponsorSourceWordCheck.step w := rfl
  unfold Parsed
  rw [read_lane,result_at,lane_step]
  change eval (checkAt (.proj 0) (.proj 1) k) a = O ↔ _
  rw [tagged_check _ _ _ tagged]
  rw [chooseE,Equations.proj,a0]
  have nz : w ≠ Z := Equations.nz _
  rw [condNZ nz]
  have tt : eval (one first (one pred (.proj 0))) a = t := by
    rw [oneE,oneE,Equations.proj,a0]
    exact headCons _ _
  have pp : eval (one second (one pred (.proj 0))) a = p := by
    rw [oneE,oneE,Equations.proj,a0]
    exact tailCons _ _
  have href : eval (PR.proj 0) a = w := by rw [Equations.proj,a0]
  have rt : eval (PR.proj 1) a = rows StockSponsorSourceWordCheck.step (eval (PR.proj 0) a) := by
    rw [Equations.proj,a1,href]
  have bound (i : Nat) : S (StockWordFields.nth (eval (one second (one pred (.proj 0))) a) i) ≤ₚ eval (PR.proj 0) a := by
    rw [pp,href]
    exact nth_payload_lower _ _ _
  rw [dispatch_exact _ _ _ _ _ rt bound,tt,pp]
  cases pickModel t (clauses k) <;> rfl

theorem syntax_nonzero (k : Kind) (tagged : k ≠ .forms ∧ k ≠ .sequent) : ¬ Parsed k (Z : M) := by
  unfold Parsed
  rw [read_lane,result_at,lane_step]
  unfold at2
  rw [tagged_check _ _ _ tagged]
  rw [chooseE,Equations.proj]
  change cond Z _ _ ≠ O
  rw [condZ,Equations.zero]
  exact fun h => Equations.nz _ h.symm

/-- Genuine one-level source syntax, including exact field count,
original clause and model-valued recursive parser success on children. -/
theorem syntax_case (k : Kind) (tagged : k ≠ .forms ∧ k ≠ .sequent) (w : M) (ok : Parsed k w) :
    ∃ tag : Nat, ∃ ls : List StockSponsorSourceWordCheck.Slot, ∃ xs : List M,
      (tag,ls) ∈ clauses k ∧ xs.length = ls.length ∧
      w = consN (lit tag) (vec xs) ∧ Slots (vec xs) 0 ls := by
  have nz : w ≠ Z := fun e => syntax_nonzero k tagged (e ▸ ok)
  have q := (syntax_node k tagged (head w) (tail w)).mp ((StockPairRaw.cons_eta w nz).symm ▸ ok)
  cases c : pickModel (head w) (clauses k) with
  | none => rw [c] at q; exact False.elim q
  | some ls =>
    rw [c] at q
    obtain ⟨tag,mem,which⟩ := pick_list _ _ _ c
    obtain ⟨xs,size,v⟩ := exact_payload ls.length (tail w) q.1
    refine ⟨tag,ls,xs,mem,size,?_,v.symm ▸ q.2⟩
    conv => rhs; rw [← which,v]
    exact (StockPairRaw.cons_eta w nz).symm

#print axioms syntax_case

end Aperture.PRA.StockModelSourceGrammar
