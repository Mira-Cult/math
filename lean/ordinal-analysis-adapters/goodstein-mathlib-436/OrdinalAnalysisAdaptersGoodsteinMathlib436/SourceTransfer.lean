import OrdinalAnalysisAdaptersGoodsteinMathlib436.ActualGraphFormulas
import L2Logic.ACA0Certificate
import PALogic.PRRepresentation
import Mathlib.Computability.PartrecCode

/-! Soundness of actual accepted arithmetic totality certificates in
the coded omega-model of ACA0 plus the exact Goodstein totality
sentence. Object proof certificates are checked before model truth is
used; the direction is proof-to-truth, not truth-to-proof. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.L2
open PALogic.Spec.PA Aperture.Bridge
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Denumerable

def flag (e x k : Nat)  := bif (evaln k (ofNat Code e) x).isSome then 1 else 0

theorem literalFlag : ∃ d : PR 3, ∀ e x k, d.eval (v3 e x k)=flag e x k := by
  let g := fun v : List.Vector Nat 3 => flag (v.get 0) (v.get 1) (v.get 2)
  have v0 : Primrec (fun v : List.Vector Nat 3 => v.get 0) := Primrec.vector_get.comp Primrec.id (Primrec.const (0:Fin 3))
  have v1' : Primrec (fun v : List.Vector Nat 3 => v.get 1) := Primrec.vector_get.comp Primrec.id (Primrec.const (1:Fin 3))
  have v2' : Primrec (fun v : List.Vector Nat 3 => v.get 2) := Primrec.vector_get.comp Primrec.id (Primrec.const (2:Fin 3))
  have ev := primrec_evaln.comp ((v2'.pair ((Primrec.ofNat Code).comp v0)).pair v1')
  have h : Primrec g := Primrec.cond (Primrec.option_isSome.comp ev) (Primrec.const 1) (Primrec.const 0)
  obtain ⟨d,hd⟩ := Aperture.ComputabilityBridge.literalPR (Nat.Primrec'.prim_iff.mpr h)
  refine ⟨d,fun e x k=>?_⟩
  rw [hd]
  rfl

def programTotality (d : PR 3) (e : Nat) : PALogic.Spec.PA.Form :=
  totalityFormula (PALogic.PRRepresentation.compile d (v3 (.num e) (.var 0) (.var 1)) (.num 1))

theorem flagTotality (e x : Nat) :
    (∃ k, flag e x k=1) ↔ (eval (ofNat Code e) x).Dom := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨k,hk⟩
    cases h : evaln k (ofNat Code e) x with
    | none => simp [flag,h] at hk
    | some y => exact ⟨y,evaln_sound (k:=k) (by simp [h])⟩
  · rintro ⟨y,hy⟩
    obtain ⟨k,hk⟩ := evaln_complete.mp hy
    exact ⟨k,by simp [flag,Option.mem_def.mp hk]⟩

theorem progFormulaExact (d : PR 3) (hd : ∀ e x k, d.eval (v3 e x k)=flag e x k)
    (e : Nat) (env : Env) :
    (programTotality d e).holds env ↔ ∀ x, (eval (ofNat Code e) x).Dom := by
  change (∀ x, (PALogic.Spec.PA.Form.ex 1
    (PALogic.PRRepresentation.compile d (v3 (.num e) (.var 0) (.var 1)) (.num 1))).holds (env.update 0 x)) ↔ _
  apply forall_congr' fun x => ?_
  rw [PALogic.PATrace.ex_holds]
  have hc (k : Nat) :
      (PALogic.PRRepresentation.compile d (v3 (.num e) (.var 0) (.var 1)) (.num 1)).holds ((env.update 0 x).update 1 k) ↔ flag e x k=1 := by
    rw [PALogic.PRRepresentation.compileCorrect d]
    simp only [PALogic.PATrace.eval_num]
    have he : (fun j => (v3 (Term.num e) (Term.var 0) (Term.var 1) j).eval ((env.update 0 x).update 1 k))=v3 e x k := by
      funext j
      refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun l=>Fin.cases ?_ (fun z=>Fin.elim0 z) l) i) j
      · exact PALogic.PATrace.eval_num _ e
      · rfl
      · rfl
    rw [he,hd]
  simp only [hc]
  exact flagTotality e x

/-- The same fixed actual arithmetic Goodstein sentence is valid on
all number/set assignments in every coded arithmetical-comprehension
omega-model. -/
theorem modelFormulaAll :
    ∃ p : PALogic.Spec.PA.Form, (∀ a : Env, p.holds a ↔ run (a 0) (a 1)=0) ∧
      ∀ R S : Real, Compositional R S → ModelArithmeticComprehension S →
        ∀ a b, Sat S a b (ofPA (totalityFormula p)) := by
  obtain ⟨p,hp⟩ := zeroTestFormula
  refine ⟨p,hp,fun R S h c a b=>?_⟩
  apply (coded_pa_absolute h _ _ _).mpr
  have total := modelGoodsteinClosed h ((modelComprehension_iff h).mp c)
  change ∀ n, (.ex 1 p : PALogic.Spec.PA.Form).holds (Env.update (lookup a) 0 n)
  intro n
  rw [PALogic.PATrace.ex_holds]
  obtain ⟨i,hi⟩ := total n
  refine ⟨i,?_⟩
  rw [hp]
  exact hi

theorem acceptedSourceTotality :
    ∃ p : PALogic.Spec.PA.Form, ∃ d : PR 3,
      (∀ a : Env, p.holds a ↔ run (a 0) (a 1)=0) ∧
      (∀ e x k, d.eval (v3 e x k)=flag e x k) ∧
      ∀ R S : Real, Compositional R S → ModelArithmeticComprehension S →
        ∀ (e : Nat) (pf : L2Logic.ACA0.Certificate),
        L2Logic.ACA0.Certificate.check
          (fun q=>decide (q=ofPA (totalityFormula p))) pf (ofPA (programTotality d e))=true →
        ∀ x, (eval (ofNat Code e) x).Dom := by
  obtain ⟨p,hp,model⟩ := modelFormulaAll
  obtain ⟨d,hd⟩ := literalFlag
  refine ⟨p,d,hp,hd,fun R S h c e pf ok=>?_⟩
  let C := ofPA (totalityFormula p)
  have chk : ∀ q : L2Logic.L2.Form, (decide (q=C))=true ↔ q=C := by simp
  have accepted := (L2Logic.ACA0.Certificate.checkExact chk pf _).mp ok
  have deriv := L2Logic.ACA0.Certificate.acceptsSound chk accepted
  have truth := L2Logic.ACA0.codedSound h c (T:=fun q=>q=C)
    (fun q he a b=>he.symm ▸ model R S h c a b) deriv [] []
  exact (progFormulaExact d hd e (lookup [])).mp ((coded_pa_absolute h _ _ _).mp truth)

#print axioms literalFlag
#print axioms progFormulaExact
#print axioms acceptedSourceTotality
end OrdinalProperties.Goodstein.Coded
