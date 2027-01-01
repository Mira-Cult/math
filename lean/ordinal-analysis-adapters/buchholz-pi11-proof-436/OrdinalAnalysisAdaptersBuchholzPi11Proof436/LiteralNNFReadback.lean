import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralNNFAtoms
import L2Logic.RelationObjectRules
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code
open L2Logic.Arithmetized L2Logic.L2
open L2Logic.ACA0.Context PALogic.PRRepresentation LogicCommon.Hilbert
abbrev PATerm := PALogic.Spec.PA.Term
abbrev L2Form := L2Logic.L2.Form
abbrev Deriv := L2Logic.ACA0.Context.D

def signForm (b : Bool) (P : L2Form) : L2Form := if b then P else .neg P

/-- Direct formulas use the actual PR predicate at original PA term
arguments, and unencoded membership at the same PA term.
Only numeric binders are introduced. -/
def directNNF (p : PR 2) (op : PR 3) : (f : Formula)→{n : Nat}→(Fin n→PATerm)→L2Form
  | .arith s args b,_,ts=>signForm b (graph (runtimePredicatePR p op s args.length)
      (fun i=>ntermAt ts args[i.val]) (.num 1))
  | .row i t b,_,ts=>signForm b (.mem (ntermAt ts t) i)
  | .conj A B,_,ts=>.and (directNNF p op A ts) (directNNF p op B ts)
  | .disj A B,_,ts=>.imp (.neg (directNNF p op A ts)) (directNNF p op B ts)
  | .all A,_,ts=>.all0 (bound ts .zero) (directNNF p op A (Fin.cases (.var (bound ts .zero)) ts))
  | .ex A,_,ts=>.ex0 (bound ts .zero) (directNNF p op A (Fin.cases (.var (bound ts .zero)) ts))

structure FormEquiv (T : L2Form→Prop) (P Q : L2Form) : Prop where
  forward : Deriv T [] (.imp P Q)
  backward : Deriv T [] (.imp Q P)

namespace FormEquiv
variable {T : L2Form→Prop}
theorem ofDerives {P Q : L2Form}
    (h : ∀ Γ : List L2Form,Deriv T Γ P ↔ Deriv T Γ Q) : FormEquiv T P Q :=
  ⟨introImp ((h [P]).mp (hyp (by simp))), introImp ((h [Q]).mpr (hyp (by simp)))⟩
theorem mp {Γ : List L2Form} {P Q : L2Form} (h : FormEquiv T P Q) (d : Deriv T Γ P) : Deriv T Γ Q :=
  L2Logic.ACA0.Context.mp (weaken h.forward (by simp)) d
theorem mpr {Γ : List L2Form} {P Q : L2Form} (h : FormEquiv T P Q) (d : Deriv T Γ Q) : Deriv T Γ P :=
  L2Logic.ACA0.Context.mp (weaken h.backward (by simp)) d
theorem neg {P Q : L2Form} (h : FormEquiv T P Q) : FormEquiv T (.neg P) (.neg Q) :=
  ⟨(under T []).contrapos h.backward,(under T []).contrapos h.forward⟩
theorem imp {P Q R S : L2Form} (h : FormEquiv T P Q) (g : FormEquiv T R S) :
    FormEquiv T (.imp P R) (.imp Q S) :=
  ⟨impCongr h.backward g.forward,impCongr h.forward g.backward⟩
theorem and {P Q R S : L2Form} (h : FormEquiv T P Q) (g : FormEquiv T R S) :
    FormEquiv T (.and P R) (.and Q S) :=
  (h.imp g.neg).neg
theorem all0 {P Q : L2Form} (x : Nat) (h : FormEquiv T P Q) : FormEquiv T (.all0 x P) (.all0 x Q) :=
  ⟨allCongr x h.forward,allCongr x h.backward⟩
theorem ex0 {P Q : L2Form} (x : Nat) (h : FormEquiv T P Q) : FormEquiv T (.ex0 x P) (.ex0 x Q) :=
  (h.neg.all0 x).neg
theorem sign {P Q : L2Form} (b : Bool) (h : FormEquiv T P Q) : FormEquiv T (signForm b P) (signForm b Q) := by
  cases b
  · exact h.neg
  · exact h
end FormEquiv

theorem directNNFReadback {T : L2Form→Prop} (p : PR 2) (op : PR 3)
    (f : Formula) (n : Nat) (ts : Fin n→PATerm) :
    FormEquiv T ((nnfRelation p op f n).compile ts) (directNNF p op f ts) := by
  induction f generalizing n with
  | arith s args b =>
    cases b <;> simp only [nnfRelation,signRel,signForm,ite_true,ite_false,Bool.false_eq_true,Relation.compile,directNNF]
    · exact (FormEquiv.ofDerives (fun _=>arithAtomReadback ts p op s args)).neg
    · exact FormEquiv.ofDerives (fun _=>arithAtomReadback ts p op s args)
  | row i t b =>
    cases b <;> simp only [nnfRelation,signRel,signForm,ite_true,ite_false,Bool.false_eq_true,directNNF]
    · exact (FormEquiv.ofDerives (fun _=>rowAtomReadback ts i t)).neg
    · exact FormEquiv.ofDerives (fun _=>rowAtomReadback ts i t)
  | conj f g ih jh=>exact (ih n ts).and (jh n ts)
  | disj f g ih jh=>exact (ih n ts).neg.imp (jh n ts)
  | all f ih=>exact (ih (n+1) _).all0 (bound ts .zero)
  | ex f ih=>exact (ih (n+1) _).ex0 (bound ts .zero)

#print axioms directNNFReadback
end ParameterFreeReaders.Buchholz.ID.Candidates
