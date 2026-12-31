import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinNumericSum
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open ClassicalBuchholz.FullObject.Compare
open ClassicalBuchholz.FullNumeric.ModelSyntax (threeE)
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base}
namespace NumericInterpretation

open Aperture.Code in
def cutValid (selector : PR 1) (v : PR 2) : PR 2 :=
  let t : PR 2 := .proj 1
  eqIf (one selector t) (inc .zero) v .zero

open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
theorem cutValidEval (selector : PR 1) (v : PR 2) (p t : Q B) :
    at2 (cutValid selector v) p t=if at1 selector t=O then at2 v p t else 0 := by
  unfold at2 cutValid
  simp only [eqIfE',Equations.zero,oneE,incE,Equations.proj,Aperture.PRA.push,
    show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ,Fin.cases_zero,zeroExact,succExact]
  have oe : (O : Q B)=Numerics.S 0 := by unfold O;rw [succExact,zeroExact]
  rw [oe]

def domainCut {L : Parameter B} (A : NumericInterpretation L) {P : Q B→Prop}
    (pv : FiniteOrderAnalysis.HenkinOrderProduct.UnaryVisible B P) (sel : PR 1)
    (exactSel : ∀ t,P t↔Aperture.PRA.at1 sel t=Aperture.PRA.O) :
    NumericInterpretation (Parameter.domainCut L P pv) where
  supportCode:=A.supportCode
  validCode:=fun r=>cutValid sel (A.validCode r)
  beforeCode:=A.beforeCode
  supportExact:=A.supportExact
  supportBound:=A.supportBound
  validExact:=by
    intro r H p lin eq t
    rw [cutValidEval]
    change L.valid H t∧P t↔_
    rw [A.validExact r H p lin eq,exactSel]
    have nz:(0:Q B)≠Aperture.PRA.O := by unfold Aperture.PRA.O;rw [succExact,zeroExact];exact (S_ne_zero _).symm
    by_cases h:Aperture.PRA.at1 sel t=Aperture.PRA.O <;> simp [h,nz]
  beforeExact:=A.beforeExact

open Aperture.Code in
def noSeparator : PR 1 := eqIf (one first (.proj 0)) (inc .zero) .zero (inc .zero)

open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
theorem noSeparatorExact (t : Q B) :
    left t≠Numerics.S 0↔at1 noSeparator t=O := by
  unfold noSeparator at1
  simp only [eqIfE',Equations.zero,oneE,incE,fE,Equations.proj,Aperture.PRA.push,Fin.cases_zero,
    zeroExact,succExact]
  have oe : (O : Q B)=Numerics.S 0 := by unfold O; rw [succExact,zeroExact]
  rw [oe]
  by_cases h:left t=Numerics.S 0
  · simp [left] at h
    simp [h, left,Ne.symm (S_ne_zero (0:Q B))]
  · simp [left] at h
    simp [h,left]

def sum {A C : Parameter B} (a : NumericInterpretation A) (c : NumericInterpretation C) :
    NumericInterpretation (Parameter.sum A C) :=
  domainCut (prefixSum a c) (fun hr t=>(same (leftVisible hr t) (Term.fixed hr (S 0))).neg) noSeparator noSeparatorExact

open Aperture.Code in
def numericBefore : PR 3 := ltIf (.proj 1) (.proj 2) (inc .zero) .zero

open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
theorem numericBeforeExact (p a b : Q B) : a<b↔at3 numericBefore p a b=O := by
  unfold at3 numericBefore
  simp only [ClassicalBuchholz.RelativeNumeric.ModelSyntax.ltIfM,incE,Equations.zero,Equations.proj,
    Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,packedLT]
  have nz : (Z : Q B)≠O := by rw [zeroExact];unfold O;rw [succExact,zeroExact];exact (S_ne_zero _).symm
  by_cases h : a < b
  · simp [h,O]
  · simp [h,nz]

def numeric {P : Q B→Prop} (pv : FiniteOrderAnalysis.HenkinOrderProduct.UnaryVisible B P)
    (sel : PR 1) (exactSel : ∀ t,P t↔Aperture.PRA.at1 sel t=Aperture.PRA.O) :
    NumericInterpretation (Parameter.numeric P pv) where
  supportCode:=.zero
  validCode:=fun _=>Aperture.Code.one sel (.proj 1)
  beforeCode:=fun _=>numericBefore
  supportExact:=by
    intro p t
    change False↔Aperture.PRA.at2 .zero p t=Aperture.PRA.O
    have nz:(0:Q B)≠Aperture.PRA.O := by unfold Aperture.PRA.O;rw [succExact,zeroExact];exact (S_ne_zero _).symm
    unfold Aperture.PRA.at2
    rw [Aperture.PRA.Equations.zero,zeroExact]
    simp [nz]
  supportBound:=fun _ _ h=>False.elim h
  validExact:=by
    intro r H p lin eq t
    change P t↔Aperture.PRA.at2 (Aperture.Code.one sel (.proj 1)) p t=Aperture.PRA.O
    unfold Aperture.PRA.at2
    rw [Aperture.PRA.oneE,Aperture.PRA.Equations.proj]
    exact exactSel t
  beforeExact:=fun _ _ p _ _ a b=>numericBeforeExact p a b

def empty (B : Base) : NumericInterpretation (Parameter.empty B) :=
  numeric (B:=B) (fun _ u=>(same u u).neg.iffOf (fun _=>by simp)) (.zero : PR 1) (by
    intro t
    have nz:(0:Q B)≠Aperture.PRA.O := by unfold Aperture.PRA.O;rw [succExact,zeroExact];exact (S_ne_zero _).symm
    unfold Aperture.PRA.at1
    rw [Aperture.PRA.Equations.zero,zeroExact]
    simp [nz])
def omega (B : Base) : NumericInterpretation (Parameter.omega B) :=
  numeric (B:=B) (fun _ u=>(same u u).iffOf (fun _=>by simp)) (Aperture.Code.inc (.zero : PR 1)) (by
    intro t
    unfold Aperture.PRA.at1
    rw [Aperture.PRA.incE,Aperture.PRA.Equations.zero]
    change True↔Aperture.PRA.O=Aperture.PRA.O
    simp)

def clockBlocks (g : Nat) (bound : g+2≤B.level)
    (F : ∀ d,NumericInterpretation (HenkinDecoratedWords.fixedParameter g d bound)) :
    ∀ n, NumericInterpretation (Parameter.clockBlocks g bound n)
  | 0=>prefixSum (F 0) (empty B)
  | n+1=>sum (clockBlocks g bound F n) (prefixSum (F (n+1)) (empty B))
def clockCut (g n : Nat) (bound : g+2≤B.level)
    (F : ∀ d,NumericInterpretation (HenkinDecoratedWords.fixedParameter g d bound)) :
    NumericInterpretation (Parameter.clockCut g n bound) :=
  sum (omega B) (clockBlocks g bound F n)

#print axioms clockCut
end NumericInterpretation
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder

