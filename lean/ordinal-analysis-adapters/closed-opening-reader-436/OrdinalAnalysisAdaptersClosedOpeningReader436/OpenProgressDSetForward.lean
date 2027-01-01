import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSequenceCollection
import ArithmeticHenkin.DefinableSoundness
import PALogic.NumericCheck.PATermPR

/-! The actual arithmetic-definable set domain of the ordinary-ID term
model. The threshold predicate stays a named arithmetical predicate;
the finitely many inductive rows are bundled into a single predicate
on literal numerical pairs. Full first-order induction transfers to
all formulas of this two-predicate language. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource Aperture.Bridge Aperture.PRA UniformHenkin
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open L2Logic.ACA0.DefinableSets
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressDSetForward : Ops M := modelOps parity s
local instance instModelOpenProgressDSetForward : Model M := modelPRA parity s
local notation "D" => s.Definable ES HE
local notation "E" => ModelExpr parity s
local notation "mulPR" => PALogic.Spec.PA.NumericSyntax.mulPR

def modelArithmetic : Arithmetic M :=
  ⟨Z,S,fun x y=>x⊕ₚ y,fun x y=>at2 mulPR y x,fun x y=>x<ₚ y⟩

def thresholdPred (x : M) : Prop := s.arithRel ES HE 1 [x]
def firstM (x : M) : M := Aperture.PRA.Packed.F x
def secondM (x : M) : M := Aperture.PRA.Packed.G x
def bundledRows (x : M) : Prop :=
  ∃ i : Fin B.operators.length, firstM parity s x=(lit i.val : M) ∧
    s.rowRel ES HE i.val (secondM parity s x)

theorem bundledRowAt (i : Fin B.operators.length) (x : M) :
    bundledRows parity s (pairN (lit i.val) x) ↔ s.rowRel ES HE i.val x := by
  unfold bundledRows firstM secondM
  rw [fstPair,sndPair]
  refine ⟨?_,fun h=>⟨i,rfl,h⟩⟩
  rintro ⟨j,hj,h⟩
  have he : j=i := Fin.ext ((litInjective _ _ hj).symm)
  subst j
  exact h

def thresholdDef : D (fun xs : Fin 1→M=>thresholdPred parity s (xs 0)) := by
  refine ⟨.arith 1 [.var 0] true,fun _=>s.zero ES HE,?_⟩
  intro xs
  rw [s.evalArith]
  simp only [List.map_cons,List.map_nil,s.termValueVar]
  rfl

def singleRowDef (i : Nat) : D (fun xs : Fin 1→M=>s.rowRel ES HE i (xs 0)) := by
  refine ⟨.row i (.var 0) true,fun _=>s.zero ES HE,?_⟩
  intro xs
  rw [s.evalRow,s.termValueVar]
  rfl

def bundledDef : D (fun xs : Fin 1→M=>bundledRows parity s (xs 0)) := by
  let a : E 1 := ModelExpr.arg 0
  let j := ModelExpr.one Aperture.Code.first a
  let v := ModelExpr.one Aperture.Code.second a
  let Q (i : Fin B.operators.length) (xs : Fin 1→M) :=
    j.value xs=lit i.val ∧ s.rowRel ES HE i.val (v.value xs)
  let ds (i : Fin B.operators.length) : D (Q i) :=
    (j.eq (ModelExpr.param (lit i.val))).conj (v.unary (singleRowDef parity s i.val))
  apply (Seed.Definable.finiteConj (s:=s) (eq:=ES) (hEq:=HE) B.operators.length
    (fun i xs=>¬Q i xs) (fun i=>(ds i).neg)).neg.congr
  intro xs
  change (¬∀ i,¬Q i xs) ↔ ∃ i,Q i xs
  exact Classical.not_forall_not

/-- Exact graph translation of finite arithmetic expressions into
the already verified ordinary model expression interface. -/
def arithExpr {k : Nat} : Expr M k→E k
  | .at i=>ModelExpr.arg i
  | .constant a=>ModelExpr.param a
  | .zero=>ModelExpr.param Z
  | .succ a=>(arithExpr a).succ
  | .add a b=>ModelExpr.two Aperture.Code.plus (arithExpr b) (arithExpr a)
  | .mul a b=>ModelExpr.two mulPR (arithExpr b) (arithExpr a)

theorem arithExprRead {k : Nat} (a : Expr M k) (xs : Fin k→M) :
    (arithExpr parity s a).value xs=a.eval (modelArithmetic parity s) xs := by
  induction a with
  | «at» | constant | zero=>rfl
  | succ a ih=>change S ((arithExpr parity s a).value xs)=S (a.eval _ xs);rw [ih]
  | add a b ih jh=>
    change (arithExpr parity s a).value xs⊕ₚ(arithExpr parity s b).value xs=
      a.eval _ xs⊕ₚb.eval _ xs
    rw [ih,jh]
  | mul a b ih jh=>
    change at2 mulPR ((arithExpr parity s b).value xs) ((arithExpr parity s a).value xs)=_
    rw [ih,jh]
    rfl

theorem dsetSource {k : Nat} {P : (Fin k→M)→Prop}
    (h : Def (modelArithmetic parity s) (thresholdPred parity s) (bundledRows parity s) k P) :
    Nonempty (D P) := by
  induction h with
  | eq a b =>
    exact ⟨((arithExpr parity s a).eq (arithExpr parity s b)).congr (fun xs=>by rw [arithExprRead parity s,arithExprRead parity s])⟩
  | less a b =>
    refine ⟨((arithExpr parity s a).lt (arithExpr parity s b)).congr ?_⟩
    intro xs
    rw [arithExprRead parity s,arithExprRead parity s]
    rfl
  | left a =>
    exact ⟨((arithExpr parity s a).unary (thresholdDef parity s)).congr (fun xs=>by rw [arithExprRead parity s];rfl)⟩
  | right a =>
    exact ⟨((arithExpr parity s a).unary (bundledDef parity s)).congr (fun xs=>by rw [arithExprRead parity s];rfl)⟩
  | @imp k p q h g ih jh =>
    obtain ⟨d⟩:=ih
    obtain ⟨e⟩:=jh
    refine ⟨(d.neg.disj e).congr ?_⟩
    intro xs
    constructor
    · intro h hp;exact h.resolve_left (fun hn=>hn hp)
    · intro h
      by_cases hp : p xs
      · exact Or.inr (h hp)
      · exact Or.inl hp
  | neg h ih =>
    obtain ⟨d⟩:=ih
    exact ⟨d.neg⟩
  | all h ih =>
    obtain ⟨d⟩:=ih
    exact ⟨d.all⟩
  | subst ts h ih =>
    obtain ⟨d⟩:=ih
    refine ⟨(substituteDef parity s d (fun i=>(arithExpr parity s (ts i)).value)
      (fun i=>(arithExpr parity s (ts i)).graph)).congr ?_⟩
    intro xs
    have e : (fun i=>(arithExpr parity s (ts i)).value xs)=fun i=>(ts i).eval (modelArithmetic parity s) xs :=
      funext (fun i=>arithExprRead parity s (ts i) xs)
    rw [e]

theorem modelPAWithPredicates : PAWithPredicates (modelArithmetic parity s)
    (thresholdPred parity s) (bundledRows parity s) where
  succNeZero := Equations.nz
  succInject := fun h=>Equations.inj _ _ h
  addZero := addZ
  addSucc := addS
  mulZero := by
    intro x
    change at2 mulPR Z x=Z
    unfold at2 PALogic.Spec.PA.NumericSyntax.mulPR
    rw [Equations.recZ,Equations.zero]
  mulSucc := by
    intro x y
    change at2 mulPR (S y) x=(at2 mulPR y x)⊕ₚx
    unfold at2 PALogic.Spec.PA.NumericSyntax.mulPR
    rw [Equations.recS,addE,Equations.proj,Equations.proj]
    rfl
  lessZero := noSuccZ
  lessSucc := by
    intro x y
    constructor
    · intro h
      exact ltOrEq (lePred h)
    · intro h
      rcases h with h|rfl
      · exact leTrans h (leStep _)
      · exact leR _
  induction := by
    intro q hq h0 hs
    obtain ⟨d⟩:=dsetSource parity s hq
    exact definableInduction parity s q d h0 hs

#print axioms dsetSource
#print axioms modelPAWithPredicates
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
