import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RuntimeNNFRelation
import L2Logic.Pi11Accessibility
import L2Logic.PAEmbedding
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open L2Logic.Arithmetized L2Logic.L2
open PALogic.Spec.PA (Term)
open L2Logic.Pi11CA0.Accessibility
open L2Logic.ACA0.Context

/-- Earlier-row scope of the actual compiled relation. The arithmetic
templates introduce only number quantifiers; no new set name occurs. -/
theorem nnfRelationSetBound (p : PR 2) (op : PR 3)
    (i : Nat) (F : Formula) (h : F.lower i) (n : Nat) (ts : Fin n→PALogic.Spec.PA.Term) :
    ∀ X∈((nnfRelation p op F n).compile ts).freeSetVars, X<i := by
  induction F generalizing n with
  | arith s args b =>
    cases b <;> simp [nnfRelation,signRel,positiveRel,Relation.compile,
      Form.freeSetVars,L2Logic.ofPA_freeSetVars_nil]
  | row j t b=>
    cases b <;> simp [nnfRelation,signRel,Relation.compile,Form.ex0,Form.and,
      Form.freeSetVars,L2Logic.ofPA_freeSetVars_nil] <;> exact h
  | conj F G ih jh =>
    intro X hx
    simp only [nnfRelation,Relation.and,Relation.compile,Form.freeSetVars,List.mem_append] at hx
    exact hx.elim (ih h.1 n ts X) (jh h.2 n ts X)
  | disj F G ih jh =>
    intro X hx
    simp only [nnfRelation,Relation.compile,Form.freeSetVars,List.mem_append] at hx
    exact hx.elim (ih h.1 n ts X) (jh h.2 n ts X)
  | all F ih =>
    intro X hx
    exact ih h (n+1) _ X hx
  | ex F ih =>
    intro X hx
    exact ih h (n+1) _ X hx

def edgeFormula (p : PR 2) (op : PR 3) (R : Formula) : Form :=
    (nnfRelation p op R 2).compile (Fin.cases (.var 0) (fun _=>.var 1))

/-- Every actual earlier-row arithmetic relation admits its genuine
literal least accessibility set in Π¹₁-CA₀. This includes all
analytic alias-table rows, not only conventional term comparators. -/
def runtimeRowData (p : PR 2) (op : PR 3) (i : Nat) (R : Formula)
    (h : R.lower i) : Data where
  x:=1
  y:=0
  numDistinct:=by decide
  W:=i
  X:=i+1
  distinct:=by omega
  M:=.eq (.var 1) (.var 1)
  L:=edgeFormula p op R
  arithM:=by trivial
  arithL:=Relation.compile_arith _ _
  safeY:=by simp [SafeSubst0]
  freshY:=by simp [Form.freeNumVars,PALogic.Spec.PA.Term.vars]
  freshW_M:=by simp [Form.freeSetVars]
  freshW_L:=fun he=>by
    have hh:=nnfRelationSetBound p op i R h 2 _ i he
    omega
  freshX_M:=by simp [Form.freeSetVars]
  freshX_L:=fun he=>by
    have hh:=nnfRelationSetBound p op i R h 2 _ (i+1) he
    omega

theorem runtimeRowExists (p : PR 2) (op : PR 3) (i : Nat) (R : Formula)
    (h : R.lower i) :
    L2Logic.Pi11CA0.Derives (rowExists (runtimeRowData p op i R h)) :=
  rowExistsDerives _

#print axioms nnfRelationSetBound
#print axioms runtimeRowExists
end ParameterFreeReaders.Buchholz.ID.Candidates
