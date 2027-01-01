import ArithmeticHenkin.CanonicalNumberQuotient
import ArithmeticHenkin.DiagramQuantifiers

/-! Numeral variables can name every model number while avoiding any
prescribed finite set of variable names. This is a syntactic witness
argument, not a standardness assumption. -/
set_option autoImplicit false
namespace L2Logic.ACA0.ArithmeticHenkin
open L2Logic.L2 L2Logic.ACA0.Context
open PALogic.Spec.PA (Term)
open PALogic.PAControls

def tautNames : List Nat → Form
  | [] => .top
  | v::vs => .and (.eq (.var v) (.var v)) (tautNames vs)

theorem tautNames_mem {vs : List Nat} {v : Nat} (h : v ∈ vs) :
    v ∈ (tautNames vs).freeNumVars := by
  induction vs with
  | nil => simp at h
  | cons w ws ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp [tautNames,Form.and,Form.freeNumVars,Term.vars]
    · simp [tautNames,Form.and,Form.freeNumVars,Term.vars,ih h]

theorem tautNames_safe (vs : List Nat) (x : Nat) (s : Term) :
    SafeSubst0 x s (tautNames vs) := by
  induction vs with
  | nil => trivial
  | cons v vs ih => exact ⟨trivial,ih⟩

theorem tautNames_subst {vs : List Nat} {x : Nat} (s : Term) (h : x ∉ vs) :
    (tautNames vs).subst0 x s = tautNames vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.mem_cons,not_or] at h
    simp [tautNames,Form.and,Form.subst0,Term.subst,Ne.symm h.1,ih h.2]

theorem tautNames_proof (T : Form → Prop) (Γ : List Form) (vs : List Nat) :
    D T Γ (tautNames vs) := by
  induction vs with
  | nil => exact eqRefl _
  | cons v vs ih => exact (under T Γ).and_intro (eqRefl _) ih

theorem freshRepresentative {T : Form → Prop} (Dg : LogicalDiagram T)
    (a : Number Dg) (avoid : List Nat) :
    ∃ y,y ∉ avoid ∧ mkNumber Dg (.var y) = a := by
  let t := representative Dg a
  let x := freshVar (avoid ++ t.vars)
  have f : x ∉ avoid ++ t.vars := freshVar_not_mem _
  have fa : x ∉ avoid := fun e=>f (List.mem_append_left _ e)
  have ft : x ∉ t.vars := fun e=>f (List.mem_append_right _ e)
  let p : Form := .and (.eq (.var x) t) (tautNames avoid)
  have h : D T [] (p.subst0 x t) := by
    simp only [p,Form.and,Form.subst0,Term.subst,ite_true,
      term_subst_of_not_mem _ _ _ ft,tautNames_subst t fa]
    exact (under T []).and_intro (eqRefl _) (tautNames_proof _ _ _)
  have ex := Dg.proof (ex0Intro (show SafeSubst0 x t p from ⟨trivial,tautNames_safe _ _ _⟩) h)
  obtain ⟨y,_,fy,_,v⟩ := Dg.witness ex
  refine ⟨y,fun e=>fy ?_,?_⟩
  · have e' := tautNames_mem e
    simp [p,Form.and,Form.freeNumVars,e']
  · have q := Dg.and.mp (show Dg.Has (.and (.eq (.var y) t) (tautNames avoid)) from by
      simpa only [p,Form.and,Form.subst0,Term.subst,ite_true,
        term_subst_of_not_mem _ _ _ ft,tautNames_subst (.var y) fa] using v)
    exact ((numberEqual Dg _ _).mpr q.1).trans (representativeExact Dg a)

#print axioms freshRepresentative
end L2Logic.ACA0.ArithmeticHenkin
