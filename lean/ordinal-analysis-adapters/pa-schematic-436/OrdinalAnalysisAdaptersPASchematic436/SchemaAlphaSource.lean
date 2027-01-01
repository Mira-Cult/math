import OrdinalAnalysisAdaptersPASchematic436.SchemaAlphaInitial
import L2Logic.AlphaEnvironment

/-! Exact compatibility of the canonical raw model interpreter with
the existing finite source alpha environment, independently of the
numerical values assigned to its free term parameters. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open L2Logic.L2 L2Logic.ACA0.Context
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]

theorem termEnvCongr (E E' : Nat→M) (t : NTerm)
    (h : ∀ i∈t.vars,E i=E' i) : termEnv E t=termEnv E' t := by
  induction t with
  | var i=>exact h i (by simp [PALogic.Spec.PA.Term.vars])
  | zero=>rfl
  | succ t ih=>rw [termEnv,termEnv,ih h]
  | add t u ih jh=>rw [termEnv,termEnv,ih (fun i hi=>h i (List.mem_append_left _ hi)),jh (fun i hi=>h i (List.mem_append_right _ hi))]
  | mul t u ih jh=>rw [termEnv,termEnv,ih (fun i hi=>h i (List.mem_append_left _ hi)),jh (fun i hi=>h i (List.mem_append_right _ hi))]

theorem termEnvRename (E : Nat→M) (e : Nat→NTerm) (t : NTerm) :
    termEnv E (renameTerm e t)=termEnv (fun i=>termEnv E (e i)) t := by
  induction t with
  | var=>rfl
  | zero=>rfl
  | succ t ih=>rw [renameTerm,termEnv,termEnv,ih]
  | add t u ih jh=>rw [renameTerm,termEnv,termEnv,ih,jh]
  | mul t u ih jh=>rw [renameTerm,termEnv,termEnv,ih,jh]

theorem schemaNormCongr (a o : M) (p : Form) (E E' : Nat→M)
    (h : ∀ i∈p.freeNumVars,E i=E' i) :
    schemaNormEnv a o p E=schemaNormEnv a o p E' := by
  induction p generalizing E E' with
  | eq t u=>rw [schemaNormEnv,schemaNormEnv,termEnvCongr E E' t (fun i hi=>h i (List.mem_append_left _ hi)),
      termEnvCongr E E' u (fun i hi=>h i (List.mem_append_right _ hi))]
  | lt t u=>rw [schemaNormEnv,schemaNormEnv,termEnvCongr E E' t (fun i hi=>h i (List.mem_append_left _ hi)),
      termEnvCongr E E' u (fun i hi=>h i (List.mem_append_right _ hi))]
  | mem t X=>rw [schemaNormEnv,schemaNormEnv,termEnvCongr E E' t h]
  | imp p q ih jh=>rw [schemaNormEnv,schemaNormEnv,ih E E' (fun i hi=>h i (List.mem_append_left _ hi)),
      jh E E' (fun i hi=>h i (List.mem_append_right _ hi))]
  | neg p ih=>rw [schemaNormEnv,schemaNormEnv,ih E E' h]
  | all0 x p ih=>
    rw [schemaNormEnv,schemaNormEnv]
    apply congrArg (fun t=>pairN (lit 5) (pairN (o⊕ₚ S (schemaSize a p)) t))
    apply ih
    intro i hi
    unfold envSet
    by_cases e : i=x
    · rw [ite_eq_left e,ite_eq_left e]
    · rw [ite_eq_right e,ite_eq_right e]
      apply h
      simp [Form.freeNumVars,hi,e]
  | all1 X p ih=>exact ih E E' h

theorem schemaSizeAlphaEnv (a : M) (p : Form) (e : Nat→NTerm) (n : Nat) :
    schemaSize a (alphaEnv e p n)=schemaSize a p := by
  induction p generalizing e n with
  | eq=>rfl
  | lt=>rfl
  | mem=>rfl
  | imp p q ih jh=>rw [alphaEnv,schemaSize,schemaSize,ih,jh]
  | neg p ih=>rw [alphaEnv,schemaSize,schemaSize,ih]
  | all0 x p ih=>rw [alphaEnv,schemaSize,schemaSize,ih]
  | all1 X p ih=>exact ih e n

theorem schemaNormAlphaEnv (a o : M) (p : Form) (e : Nat→NTerm) (n : Nat) (E : Nat→M)
    (h : ∀ i∈p.freeNumVars,∀ j∈(e i).vars,j<n) :
    schemaNormEnv a o (alphaEnv e p n) E =
      schemaNormEnv a o p (fun i=>termEnv E (e i)) := by
  induction p generalizing e n E with
  | eq t u=>rw [alphaEnv,schemaNormEnv,schemaNormEnv,termEnvRename,termEnvRename]
  | lt t u=>rw [alphaEnv,schemaNormEnv,schemaNormEnv,termEnvRename,termEnvRename]
  | mem t X=>rw [alphaEnv,schemaNormEnv,schemaNormEnv,termEnvRename]
  | imp p q ih jh=>
    rw [alphaEnv,schemaNormEnv,schemaNormEnv,ih e n E (fun i hi=>h i (List.mem_append_left _ hi)),
      jh e n E (fun i hi=>h i (List.mem_append_right _ hi))]
  | neg p ih=>rw [alphaEnv,schemaNormEnv,schemaNormEnv,ih e n E h]
  | all0 x p ih=>
    let y := o⊕ₚ S (schemaSize a p)
    let e' := updateEnv e x (.var n)
    have fresh : ∀ i∈p.freeNumVars,∀ j∈(e' i).vars,j<n+1 := by
      intro i hi j hj
      unfold e' updateEnv at hj
      by_cases g : i=x
      · rw [ite_eq_left g] at hj
        simp only [PALogic.Spec.PA.Term.vars,List.mem_singleton] at hj
        rw [hj];exact Nat.lt_succ_self _
      · rw [ite_eq_right g] at hj
        exact Nat.lt_succ_of_lt (h i (by simp [Form.freeNumVars,hi,g]) j hj)
    rw [alphaEnv,schemaNormEnv,schemaNormEnv,schemaSizeAlphaEnv]
    change pairN (lit 5) (pairN y (schemaNormEnv a o (alphaEnv e' p (n+1)) (envSet E n (pairN Z y)))) =
      pairN (lit 5) (pairN y (schemaNormEnv a o p (envSet (fun i=>termEnv E (e i)) x (pairN Z y))))
    rw [ih e' (n+1) (envSet E n (pairN Z y)) fresh]
    apply congrArg (fun t=>pairN (lit 5) (pairN y t))
    apply schemaNormCongr
    intro i hi
    unfold e' updateEnv
    by_cases g : i=x
    · rw [ite_eq_left g,termEnv,envSet,ite_eq_left rfl,envSet,ite_eq_left g]
    · rw [ite_eq_right g,envSet,ite_eq_right g]
      apply termEnvCongr
      intro j hj
      have hh := h i (by simp [Form.freeNumVars,hi,g]) j hj
      rw [envSet,ite_eq_right (Nat.ne_of_lt hh)]
  | all1 X p ih=>exact ih e n E h

#print axioms schemaNormAlphaEnv
end PALogic.Schematic.Numeric
