import OrdinalAnalysisAdaptersPAClockReflection436.CNFPlusModel
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetRefinementModel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model OrdinalProperties.Goodstein.Coded
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
def plusStrictCheck : PR 2 :=
  let x := PR.proj (0:Fin 2)
  let a := one first (.proj 1)
  let b := one second (.proj 1)
  eqIf (two rawLess a b) (constant 1)
    (two rawLess (two plusPR x a) (two plusPR x b)) (constant 1)
theorem plusStrictCheckExact (x a b:M):at2 plusStrictCheck x (pairN a b)=O↔
    (lessM a b=O→lessM (plusM x a) (plusM x b)=O) := by
  unfold plusStrictCheck at2
  simp only [eqIfE',twoE,oneE,Equations.proj,fE,gE,constE]
  change (if lessM (F (pairN a b)) (G (pairN a b))=O then
    lessM (plusM x (F (pairN a b))) (plusM x (G (pairN a b))) else O)=O↔_
  simp only [fstPair,sndPair]
  by_cases h:lessM a b=O <;> simp [h]

/-- Strict monotonicity in the right operand of normalized CNF sum:
the literal operation and raw comparator satisfy this even on all
raw packed words in every PRA model. -/
theorem plusStrictRight (x a b:M)(ab:lessM a b=O):
    lessM (plusM x a) (plusM x b)=O := by
  apply (plusStrictCheckExact x a b).mp _ ab
  apply strongBool plusStrictCheck (pairN a b)
  intro x ih
  apply (plusStrictCheckExact x a b).mpr
  intro h
  have bn:b≠Z:=by intro e;rw [e,lessZeroRight] at h;exact Equations.nz _ h.symm
  rcases splitWord x with e|⟨u,r,e⟩
  · rw [e,plusZeroLeft,plusZeroLeft];exact h
  · have hrec:lessM (plusM r a) (plusM r b)=O :=
      (plusStrictCheckExact r a b).mp (ih r (e ▸ consGrows u r)) h
    rw [e,plusCons u r b bn]
    have hbhead:(head b)=F (P b):=rfl
    by_cases az:a=Z
    · rw [az,plusZeroRight]
      by_cases ub:lessM u (head b)=Z
      · rw [ite_eq_left ub,lessCons,ite_eq_left rfl]
        rw [az,plusZeroRight] at hrec;exact hrec
      · rw [ite_eq_right ub]
        have uh:lessM u (head b)=O:=(lessBoolean _ _).resolve_left ub
        obtain ⟨f,s,be⟩:∃f s,b=consN f s:=by rcases splitWord b with z|v;exact False.elim (bn z);exact v
        rw [be,headCons] at uh
        rw [be,lessCons,ite_eq_right (fun q=>by rw [q,lessIrreflexive] at uh;exact Equations.nz _ uh.symm)]
        exact uh
    · rw [plusCons u r a az]
      by_cases ua:lessM u (head a)=Z <;> by_cases ub:lessM u (head b)=Z
      · rw [ite_eq_left ua,ite_eq_left ub,lessCons,ite_eq_left rfl];exact hrec
      · rw [ite_eq_left ua,ite_eq_right ub]
        have uh:lessM u (head b)=O:=(lessBoolean _ _).resolve_left ub
        rcases splitWord b with z|⟨f,s,be⟩
        · exact False.elim (bn z)
        rw [be,headCons] at uh
        rw [be,lessCons,ite_eq_right (fun q=>by rw [q,lessIrreflexive] at uh;exact Equations.nz _ uh.symm)]
        exact uh
      · exfalso
        have uh:lessM u (head a)=O:=(lessBoolean _ _).resolve_left ua
        have heads:=headLessOrEq a b az bn h
        rcases heads with hl|he
        · have tr:=lessTrans _ _ _ uh hl
          rw [ub] at tr;exact Equations.nz _ tr.symm
        · rw [he,ub] at uh;exact Equations.nz _ uh.symm
      · rw [ite_eq_right ua,ite_eq_right ub];exact h
#print axioms plusStrictRight
/-- E's ordinal exponentiation is strictly increasing for the actual
numerical comparator. -/
theorem omegaStrict (a b:M)(h:lessM a b=O):lessM (consN a Z) (consN b Z)=O := by
  rw [lessCons,ite_eq_right (fun e=>by rw [e,lessIrreflexive] at h;exact Equations.nz _ h.symm)];exact h
#print axioms omegaStrict
end Aperture.PRA.LiteralDiagonal.Model
