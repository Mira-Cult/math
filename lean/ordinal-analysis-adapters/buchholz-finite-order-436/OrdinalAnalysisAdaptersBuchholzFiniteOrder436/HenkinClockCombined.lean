import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinClockParameter
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct
open HenkinCollapseWellFounded
noncomputable section
variable {B : Base}

namespace Parameter
def domainCut (L : Parameter B) (P : Q B→Prop) (pv : UnaryVisible B P) : Parameter B where
  support:=L.support
  supportVisible:=L.supportVisible
  valid:=fun h t=>L.valid h t∧P t
  before:=L.before
  validVisible:=fun hr g t=>Form.conj (L.validVisible hr g t) (pv hr t)
  beforeVisible:=L.beforeVisible
  validCongr:=fun H H' {_} vis eq t h=>and_congr_left (fun _=>L.validCongr H H' vis eq t h)
  beforeCongr:=L.beforeCongr
  trans:=fun H lin a b c ha hb hc=>L.trans H lin a b c ha.1 hb.1 hc.1
  irrefl:=fun H lin a ha=>L.irrefl H lin a ha.1
  total:=fun H lin a b ha hb=>L.total H lin a b ha.1 hb.1
  preserve:=fun H lin P pv wf=>NoBad.mono (L.preserve H lin P pv wf)
    (fun _ _ h=>⟨⟨h.1.1.1,h.1.2⟩,⟨h.2.1.1.1,h.2.1.2⟩,h.2.2⟩)

/-- Binary ordered sum, retaining exact component labels but no separator. -/
def sum (A C : Parameter B) : Parameter B :=
  domainCut (PrefixSum.parameter A C) (fun t=>left t ≠ S 0)
    (fun hr t=>(same (leftVisible hr t) (Term.fixed hr (S 0))).neg)

/-- Constant ordinal of numerical names on an arbitrary fixed visible domain. -/
def numeric (P : Q B→Prop) (pv : UnaryVisible B P) : Parameter B where
  support:=fun _ _=>False
  supportVisible:=fun _ u _=>(same u u).neg.iffOf (fun _=>by simp)
  valid:=fun _ t=>P t
  before:=fun _ a b=>a<b
  validVisible:=fun hr _ t=>pv hr t
  beforeVisible:=fun _ _ a b=>seenLt a b
  validCongr:=fun _ _ {_} _ _ _ _=>Iff.rfl
  beforeCongr:=fun _ _ {_} _ _ _ _ _ _=>Iff.rfl
  trans:=fun _ _ _ _ _ _ _ _=>Numerics.lt_trans
  irrefl:=fun _ _ a _=>Numerics.not_lt (Numerics.le_refl a)
  total:=fun _ _ a b _ _=>Numerics.trichotomy a b
  preserve:=fun _ _ _ _ _=>NoBad.mono (natNoBad B) (fun _ _ h=>h.2.2)

def empty (B : Base) : Parameter B :=
  numeric (fun _=>False) (fun _ u=>(same u u).neg.iffOf (fun _=>by simp))
def omega (B : Base) : Parameter B :=
  numeric (fun _=>True) (fun _ u=>(same u u).iffOf (fun _=>by simp))

/-- Finite width history blocks D_0+1,...,D_N+1. -/
def clockBlocks (g : Nat) (bound : g+2≤B.level) : Nat→Parameter B
  | 0=>PrefixSum.parameter (HenkinDecoratedWords.fixedParameter g 0 bound) (empty B)
  | n+1=>sum (clockBlocks g bound n)
    (PrefixSum.parameter (HenkinDecoratedWords.fixedParameter g (n+1) bound) (empty B))

def clockCut (g n : Nat) (bound : g+2≤B.level) : Parameter B :=
  sum (omega B) (clockBlocks g bound n)
end Parameter

theorem clockCombinedWF (T : ExposureTables B) (K : (boundSpec B).Scan) (E : (extSpec B).Scan)
    (g n : Nat) (bound : g+2≤B.level) :
    ∃ R : ((PrefixSum.parameter (uParameter T K E) (Parameter.clockCut g n bound)).evaluator).Bank,
      NoBad B (Restrict R.carrier R.less) :=
  prefixedBankWF T K E (Parameter.clockCut g n bound)

#print axioms Parameter.clockCut
#print axioms clockCombinedWF
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder

