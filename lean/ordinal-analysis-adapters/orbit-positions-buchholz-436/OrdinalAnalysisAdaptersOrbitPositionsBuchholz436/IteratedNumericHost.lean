import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.NormalizedHeight
import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.GeneralIndexPresentation
import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralIterationDefs
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open Ordinal Aperture.Bridge Aperture.Code Aperture.Batch
open ClassicalBuchholz Generalized GeneralNumeric
noncomputable section

/-- Host-level evidence for the exact recursive numerical program pair
used in the object-Z₂ derivation. The index and all code equalities
are supplied by the actual constructor, never chosen from ordinal ranks. -/
structure NumericHost (x : IndexPrograms) where
  index : Index
  encoding : Encoding index
  tags : CoherentTags index
  immediate : ImmediateSuccessors tags
  greatest : GreatestTag index
  wo : IsWellOrder (TagCarrier index) (@tagLT index)
  presentation : PRIndexPresentation index
  cmpEq : presentation.cmp=x.padded
  maskEq : presentation.valid=x.mask
  topEq : index.top=0
  bottomEq : index.bottom=x.bottom

abbrev NumericHost.height {x : IndexPrograms} (a : NumericHost x) : Ord :=
  @tagHeight a.index a.wo a.greatest

def omegaHost : NumericHost omegaPrograms where
  index:=omegaIndex
  encoding:=orbitEncoding (fun _=>oneEncoding)
  tags:=omegaTags
  immediate:=omegaImmediate
  greatest:=omegaGreatest
  wo:=omegaWO
  presentation:=omegaPresentation
  cmpEq:=rfl
  maskEq:=rfl
  topEq:=rfl
  bottomEq:=rfl

theorem omegaHostHeight : omegaHost.height=ω := omegaSeedHeight

theorem swapImmediate {I : Index} (C : CoherentTags I) (S : ImmediateSuccessors C) :
    ImmediateSuccessors (swapCoherent C) where
  cover := by
    intro i μ hi h j hj hjlt
    change I.valid (swapCode i)=true at hi
    change I.valid (swapCode j)=true at hj
    change I.before (swapCode j) (swapCode i)=true at hjlt
    change shiftCase swapCode (C.kind (swapCode i))=.succ μ at h
    cases e : C.kind (swapCode i) with
    | zero=>simp [e,shiftCase] at h
    | limit f=>simp [e,shiftCase] at h
    | succ m=>
      simp only [e,shiftCase] at h
      cases h
      rcases S.cover _ _ hi e _ hj hjlt with eq|lt
      · exact Or.inl ((swap_code_involutive j).symm.trans (congrArg swapCode eq))
      · right
        change I.before (swapCode j) (swapCode (swapCode m))=true
        rwa [swap_code_involutive]

def NumericHost.prepend {x : IndexPrograms} (a : NumericHost x) (hb : x.bottom≠0) :
    NumericHost x.prepend := by
  let : IsWellOrder (TagCarrier a.index) tagLT := a.wo
  let : IsWellOrder (TagCarrier (prependIndex a.index)) tagLT := prependWO a.tags a.encoding
  let G := prependGreatest a.tags a.encoding a.greatest
  refine {
    index := swapIndex (prependIndex a.index),
    encoding := swapEncoding (sumEncoding oneEncoding a.encoding),
    tags := swapCoherent (prependCoherent a.tags a.encoding),
    immediate := swapImmediate (prependCoherent a.tags a.encoding) (prependImmediate a.tags a.encoding a.immediate),
    greatest := swapGreatest G,
    wo := swapWO (sumEncoding oneEncoding a.encoding),
    presentation := prependNormalizedPresentation a.encoding a.presentation,
    cmpEq := ?_,
    maskEq := ?_,
    topEq := ?_,
    bottomEq := ?_ }
  · change pad (prependTopRawCmp a.presentation.cmp)
      (prependTopValid a.presentation.valid a.index.bottom)=_
    rw [a.cmpEq,a.maskEq,a.bottomEq]
    rfl
  · change prependTopValid a.presentation.valid a.index.bottom=_
    rw [a.maskEq,a.bottomEq];rfl
  · change swapCode (prependIndex a.index).top=0
    rw [prependTopEq,shiftTag,a.topEq,a.bottomEq]
    simp [Ne.symm hb,swapCode,prependSwapEval,show encode 1 0≠0 by decide]
  · change swapCode (encode 0 0)=encode 1 0
    have h : encode 0 0=0 := rfl
    rw [h,swapCode,prependSwapEval]
    rfl

theorem NumericHost.prependHeight {x : IndexPrograms} (a : NumericHost x) (hb : x.bottom≠0) :
    (a.prepend hb).height=1+a.height := by
  let : IsWellOrder (TagCarrier a.index) tagLT := a.wo
  let : IsWellOrder (TagCarrier (prependIndex a.index)) tagLT := prependWO a.tags a.encoding
  exact (swapHeightExact (sumEncoding oneEncoding a.encoding)
    (prependGreatest a.tags a.encoding a.greatest)).trans
      (prependHeightExact a.tags a.encoding a.greatest)

def NumericHost.labels {x : IndexPrograms} (a : NumericHost x) :
    OrdinalTags a.index a.height :=
  @ordinalTags a.index a.wo a.greatest a.tags

instance NumericHost.countableLabels {x : IndexPrograms} (a : NumericHost x) :
    Countable (Generalized.Index a.height) := a.labels.equiv.symm.injective.countable

def NumericHost.collapse {x : IndexPrograms} (a : NumericHost x) (h : 0<a.height) :
    NumericHost x.collapse := by
  let : Fact (0<a.height) := ⟨h⟩
  refine {
    index:=collapseIndex a.index,
    encoding:=collapseEncoding a.encoding,
    tags:=collapseCoherent a.tags a.encoding a.immediate a.greatest,
    immediate:=collapseImmediate a.tags a.encoding a.immediate a.greatest,
    greatest:=collapseGreatest a.index,
    wo:=collapseOrdinalWO a.labels a.tags,
    presentation:=collapsePresentation a.encoding a.presentation,
    cmpEq:=?_,
    maskEq:=?_,
    topEq:=rfl,
    bottomEq:=rfl }
  · change pad (collapsedRawCmp a.presentation.cmp)
      (collapsedValid a.presentation.cmp a.presentation.valid a.index.bottom)=_
    rw [a.cmpEq,a.maskEq,a.bottomEq]; rfl
  · change collapsedValid a.presentation.cmp a.presentation.valid a.index.bottom=_
    rw [a.cmpEq,a.maskEq,a.bottomEq]; rfl

theorem NumericHost.collapseHeight {x : IndexPrograms} (a : NumericHost x) (h : 0<a.height) :
    (a.collapse h).height = @Generalized.benchmark a.height ⟨h⟩ a.countableLabels := by
  let : Fact (0<a.height) := ⟨h⟩
  exact collapseHeightExact a.labels a.tags

def NumericHost.G {x : IndexPrograms} (a : NumericHost x) (hb : x.bottom≠0) : NumericHost x.G :=
  (a.prepend hb).collapse (by rw [a.prependHeight]; exact zero_lt_one.trans_le le_self_add)

theorem NumericHost.G_strict {x : IndexPrograms} (a : NumericHost x) (hb : x.bottom≠0) :
    a.height<(a.G hb).height := by
  have h : 0<(a.prepend hb).height := by rw [a.prependHeight]; exact zero_lt_one.trans_le le_self_add
  let : Fact (0<(a.prepend hb).height) := ⟨h⟩
  rw [NumericHost.G,NumericHost.collapseHeight]
  exact (show a.height≤(a.prepend hb).height by rw [a.prependHeight]; exact le_add_self).trans_lt
    (benchmark_strict (κ:=(a.prepend hb).height))

noncomputable def hostIteration : (n : Nat) → NumericHost (iteratePrograms n)
  | 0=>omegaHost
  | n+1=>(hostIteration n).G (by rw [iterationBottom]; decide)

theorem hostIteration_strict (n : Nat) :
    (hostIteration n).height<(hostIteration (n+1)).height :=
  (hostIteration n).G_strict (by rw [iterationBottom]; decide)

theorem benchmark_congr (a b : Ord) [Fact (0<a)] [Fact (0<b)]
    [Countable (Generalized.Index a)] [Countable (Generalized.Index b)] (h : a=b) :
    Generalized.benchmark a=Generalized.benchmark b := by subst b; rfl

theorem hostIterationHeightEq (n : Nat) :
    (hostIteration n).height=(omegaOrdinalSeed.G_iterate n).height := by
  induction n with
  | zero=>exact omegaHostHeight.trans omegaSeedHeight.symm
  | succ n ih=>
    have hb : (iteratePrograms n).bottom≠0 := by rw [iterationBottom]; decide
    have hp : 0<((hostIteration n).prepend hb).height := by
      rw [NumericHost.prependHeight]; exact zero_lt_one.trans_le le_self_add
    let : Fact (0<((hostIteration n).prepend hb).height) := ⟨hp⟩
    change ((hostIteration n).G hb).height=((omegaOrdinalSeed.G_iterate n).G).height
    rw [NumericHost.G,NumericHost.collapseHeight,CoherentOrdinalIndex.G_height]
    apply benchmark_congr
    rw [NumericHost.prependHeight,CoherentOrdinalIndex.prependHeight,ih]

#print axioms hostIterationHeightEq
#print axioms hostIteration_strict
#print axioms NumericHost.prependHeight
end
end NativeLongAsk.OrderSemantic.OrbitPosition
