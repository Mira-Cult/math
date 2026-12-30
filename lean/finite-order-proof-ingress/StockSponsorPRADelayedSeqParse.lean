import StockSponsorPRADelayedLiftFormula
import StockSponsorPRADelayedGrammar

/-!
**Search terms** · sequent parser | formula list inversion | untagged grammar lanes
-/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelSourceGrammar
open Bridge Code StockSponsor.PRA
open StockSponsorSourceWordCheck (Kind readChild parsePR gates checkAt)
open StockActualTable (rows result_at prior_exact)
open StockWordFields (nth const_model field_model)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockLegacyInitGate (equalEval)
variable {M : Type} [Ops M] [Model M]

private theorem child {k : Nat} (c : Kind) (x a t : PR k) (g : Fin k → M)
    (tab : eval t g = rows StockSponsorSourceWordCheck.step (eval x g))
    (lt : eval a g <ₚ eval x g) :
    eval (readChild c x a t) g = at1 (parsePR c) (eval a g) := by
  rw [readChild,field_model,prior_exact _ _ _ _ _ tab lt]
  unfold at1 parsePR
  rw [field_model,oneE,Equations.proj]
  rfl

theorem forms_cons (a r : M) (p : Parsed .forms (consN a r)) :
    Parsed .formula a ∧ Parsed .forms r := by
  let w := consN a r
  let v := push w (push (rows StockSponsorSourceWordCheck.step w) Fin.elim0)
  have z : eval (PR.proj 0) v = w := Equations.proj _ _
  have tab : eval (PR.proj 1) v = rows StockSponsorSourceWordCheck.step (eval (PR.proj 0) v) := by
    rw [z,Equations.proj]; rfl
  have l : eval (one first (one pred (.proj 0))) v = a := by
    rw [oneE,oneE,z,fE,predE]; exact headCons _ _
  have t : eval (one second (one pred (.proj 0))) v = r := by
    rw [oneE,oneE,z,gE,predE]; exact tailCons _ _
  have hl : a <ₚ w := leSucc (leTrans (leParts _ _) (StockPairRaw.pair_large a r))
  unfold Parsed at p
  rw [read_lane,result_at,lane_step] at p
  change eval (checkAt (.proj 0) (.proj 1) .forms) v = O at p
  unfold checkAt at p
  rw [chooseE,z,condNZ (show w ≠ Z from Equations.nz _),equalEval,equalEval,
    child .formula _ _ _ _ tab (by rw [l,z]; exact hl),
    child .forms _ _ _ _ tab (by rw [t,z]; exact consGrows _ _),l,t,const_model,Equations.zero] at p
  split at p
  · rename_i e
    split at p
    · rename_i f; exact ⟨e,f⟩
    exact False.elim (Equations.nz _ p.symm)
  exact False.elim (Equations.nz _ p.symm)

theorem sequent_lists (w : M) (p : Parsed .sequent w) :
    Parsed .forms (nth w 0) ∧ Parsed .forms (nth w 1) := by
  let v := push w (push (rows StockSponsorSourceWordCheck.step w) Fin.elim0)
  have z : eval (PR.proj 0) v = w := Equations.proj _ _
  have tab : eval (PR.proj 1) v = rows StockSponsorSourceWordCheck.step (eval (PR.proj 0) v) := by
    rw [z,Equations.proj]; rfl
  unfold Parsed at p
  rw [read_lane,result_at,lane_step] at p
  change eval (gates (.proj 0) (.proj 1) (.proj 0) [.child .forms,.child .forms]) v = O at p
  have nz : w ≠ Z := by
    intro e
    rw [gates,equalEval,oneE,z,e,lenPR_Z,const_model] at p
    erw [ite_eq_right (show (Z : M) ≠ lit 2 from lit_ne (a:=0) (b:=2) (by decide)),Equations.zero] at p
    exact Equations.nz _ p.symm
  have low (i : Nat) : S (nth (eval (PR.proj 0) v) i) ≤ₚ eval (PR.proj 0) v := by
    rw [z]
    exact leTrans (leSucc (StockStackGo.field_fit i w)) (StockPairRaw.mass_strict _ w nz)
  rw [gates_exact _ _ _ _ tab low,z] at p
  exact ⟨p.2.1,p.2.2.1⟩

#print axioms forms_cons
#print axioms sequent_lists
end Aperture.PRA.StockModelSourceGrammar
