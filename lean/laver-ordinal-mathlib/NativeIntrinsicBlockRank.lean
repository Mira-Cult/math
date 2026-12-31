import NativeGradeRootOrdinals
import NativeExactGradeCalibration
import Mathlib.Computability.Partrec
import FiniteOrderAnalysis.MasterGradePositions

/-! Exact ordered-sum theorem for native chart root rosters.

The structural premise is deliberately explicit: a complete
roster of literal, accepted quiet root codes. It is not replaced by an
enumeration of arbitrary provable orders. Once such a roster is supplied,
the comparator and domain use only the literal algebraic chart address
tests. No source proof is searched during comparison of two addresses. -/
namespace NativeQuery.NativeIntrinsicBlockRank
open NativeLongAsk NativeLongAsk.HistoricalQuietGraph
open NativeLongAsk.FinitePlan.Numeric NativeLongAsk.FinitePlan.Numeric.HistoricalCodec
open NativeLazyReceipt.Semantic NativeMarkerClassIso NativeConcreteOrdinal NativeCalibration
open NativeOrderAssembly NativeNumericalChartUpper NativeFiniteActorLD
open NativeQuery.TreeOrdinalInterpretation NativeQuery.PhysicalChartCalibration
open Aperture Aperture.Batch Aperture.MarkerAddress Aperture.Bridge Aperture.Levels
open FiniteOrderAnalysis.TaggedPresentations FiniteOrderAnalysis.MasterGradePositions
open Ordinal
structure RootRoster (g : Nat) where
  entry : Nat → Option Nat
  sound : ∀ i c, entry i=some c → ∃ q : State, GradeRoot (g+2) q ∧ stateCode q=c
  complete : ∀ q : State, GradeRoot (g+2) q → ∃ i, entry i=some (stateCode q)

variable {g : Nat} (R : RootRoster g)

def validAddress (x : Nat×Nat) : Bool :=
  match R.entry x.1 with
  | none=>decide (x.2=0)
  | some c=>validCode markerNative c x.2

def addressLess (x y : Nat×Nat) : Bool :=
  if x.1<y.1 then true else if x.1=y.1 then
    match R.entry y.1 with
    | none=>false
    | some c=>beforeCode markerNative c x.2 y.2
  else false

abbrev Block := {x : Nat×Nat // validAddress R x=true}
def lt (x y : Block R) : Prop := addressLess R x.val y.val=true

noncomputable section

/-- Each emitted literal code has the actual arithmetic certificate, not
merely a host well-order. -/
theorem rootPresent (i c : Nat) (h : R.entry i=some c) :
    ∃ p : Present (g+2), p.code=beforeCodePR markerNative c := by
  obtain ⟨q,hq,hc⟩ := R.sound i c h
  obtain ⟨t,a,ht,hs,trace⟩ := hq
  obtain ⟨p,hp⟩ := rawHistoricalRootStock (by omega) t a ht hs q.val trace
  exact ⟨fullPresent (g+2) (stateCode q) p hp,by simp [fullPresent,hc]⟩

def rowPresent (i : Nat) : Present (g+2) :=
  match h : R.entry i with
  | none=>numericPresent _ (by omega)
  | some c=>Classical.choose (rootPresent R i c h)

theorem rowNone (i : Nat) (h : R.entry i=none) :
    (rowPresent R i) = numericPresent _ (by omega) := by unfold rowPresent; split <;> simp_all
theorem rowSome (i c : Nat) (h : R.entry i=some c) :
    (rowPresent R i).code=beforeCodePR markerNative c := by
  unfold rowPresent
  split
  · simp_all
  · rename_i c' e
    rw [h] at e
    cases Option.some.inj e
    exact Classical.choose_spec (rootPresent R i c h)

theorem sameRowCompare (x y : Block R) (h : x.val.1=y.val.1) :
    lt R x y ↔ presentRelation (rowPresent R y.val.1) x.val.2 y.val.2 := by
  cases e : R.entry y.val.1 with
  | none=>
    have hx := x.property
    have hy := y.property
    simp [validAddress,h,e] at hx hy
    rw [rowNone R _ e]
    simp [lt,addressLess,h,e,presentRelation,numericOne,hx,hy]
  | some c=>
    rw [presentRelation,rowSome R _ _ e]
    simp [lt,addressLess,h,e]
    exact (relationExact _ _ _ _).symm

theorem compare (x y : Block R) : lt R x y ↔
    x.val.1<y.val.1 ∨ x.val.1=y.val.1 ∧ presentRelation (rowPresent R y.val.1) x.val.2 y.val.2 := by
  by_cases hx : x.val.1<y.val.1
  · simp [lt,addressLess,hx]
  · by_cases he : x.val.1=y.val.1
    · simp only [he,lt_irrefl,false_or,true_and]
      exact sameRowCompare R x y he
    · simp [lt,addressLess,hx,he]

def rankPair (x : Block R) : Nat×Ordinal.{0} :=
  (x.val.1,Ordinal.typein (presentRelation (rowPresent R x.val.1)) x.val.2)

theorem rankPairMono {x y : Block R} (h : lt R x y) :
    Prod.Lex (·<·) (·<·) (rankPair R x) (rankPair R y) := by
  rcases (compare R _ _).mp h with i|⟨e,h⟩
  · exact Prod.Lex.left _ _ i
  · unfold rankPair
    have ee := congrArg (fun i=>Ordinal.typein (presentRelation (rowPresent R i)) x.val.2) e
    rw [ee]
    simp only [e]
    exact Prod.Lex.right _ ((Ordinal.typein_lt_typein _).mpr h)

theorem blockWF : WellFounded (lt R) := by
  let A : WellFoundedRelation Nat := ⟨(·<·),Nat.lt_wfRel.wf⟩
  let B : WellFoundedRelation Ordinal.{0} := ⟨(·<·),Ordinal.lt_wf⟩
  exact Subrelation.wf (fun h=>rankPairMono R h) (InvImage.wf (rankPair R) (Prod.lex A B).wf)

instance blockWO : IsWellOrder (Block R) (lt R) where
  wf := blockWF R
  trichotomous x y hx hy := by
    by_cases e : x.val.1=y.val.1
    · have a := (compare R x y).mpr
      have b := (compare R y x).mpr
      rcases (rowPresent R y.val.1).linear x.val.2 y.val.2 with h|h|h
      · exact Subtype.ext (Prod.ext e h)
      · exact False.elim (hx (a (.inr ⟨e,h⟩)))
      · rw [←e] at h
        exact False.elim (hy (b (.inr ⟨e.symm,h⟩)))
    · rcases Nat.lt_or_gt_of_ne e with h|h
      · exact False.elim (hx ((compare R _ _).mpr (.inl h)))
      · exact False.elim (hy ((compare R _ _).mpr (.inl h)))

def finiteRows (d : Nat) : List (Nat×Present (g+2)) :=
  (List.finRange (d+1)).map fun i=>(i.val,rowPresent R i.val)

def finitePresent (d : Nat) := taggedPresent (by omega)
  (numericPresent (g+2) (by omega)) (finiteRows R d)

theorem finitePick (d i : Nat) (h : i≤d) :
    pick (numericPresent (g+2) (by omega)) (finiteRows R d) i = rowPresent R i := by
  apply pickUnique
  · apply List.mem_map.mpr
    exact ⟨⟨i,by omega⟩,by simp,rfl⟩
  · intro q hq hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    change j.val=i at hi
    simp [hi]

def BelowBlock (x : Block R) := {y : Block R // lt R y x}
theorem belowTag (x : Block R) (y : BelowBlock R x) : y.val.val.1≤x.val.1 := by
  rcases (compare R _ _).mp y.property with h|⟨h,_⟩ <;> omega

/-- The whole lower segment is embedded in one finite tagged sum of
accepted arithmetic presentations. Invalid certificates have only the
one dummy address and therefore cause no extra branch. -/
theorem lowerSegmentEmbedding (x : Block R) :
    Nonempty (RelEmbedding (fun y z : BelowBlock R x=>lt R y.val z.val)
      (presentRelation (finitePresent R x.val.1))) := by
  refine ⟨⟨⟨fun y=>encode y.val.val.1 y.val.val.2,?_⟩,?_⟩⟩
  · intro a b h
    have e:=congrArg decode h
    simp only [decoded] at e
    exact Subtype.ext (Subtype.ext e)
  · intro a b
    change test (finitePresent R x.val.1).code (encode a.val.val.1 a.val.val.2) (encode b.val.val.1 b.val.val.2)=1 ↔ lt R a.val b.val
    change test (FiniteOrderAnalysis.TaggedPresentations.code (numericPresent (g+2) (by omega)) (finiteRows R x.val.1)) _ _=1 ↔ _
    erw [FiniteOrderAnalysis.TaggedPresentations.codeOne,decoded,decoded,finitePick R _ _ (belowTag R x b),compare]
    rfl

theorem positionBound (x : Block R) : Ordinal.typein (lt R) x < gradeNorm (g+2) := by
  let B := BelowBlock R x
  let r : B→B→Prop := fun a b=>lt R a.val b.val
  let : IsWellOrder B r := inferInstanceAs (IsWellOrder _ (Subrel (lt R) (fun y=>lt R y x)))
  obtain ⟨e⟩ := lowerSegmentEmbedding R x
  have h := e.ordinal_type_le
  have e' : Ordinal.type r=Ordinal.typein (lt R) x := by
    exact (Ordinal.typein_top (PrincipalSeg.ofElement (lt R) x)).symm
  rw [e'] at h
  have t := Aperture.Levels.Zero.proper (k:=g+2) (by omega) (finitePresent R x.val.1) true
  have s := rankEarlier t
  rw [descentRank,levelRank] at s
  exact lt_of_le_of_lt h s

theorem upperBound : Ordinal.type (lt R) ≤ gradeNorm (g+2) := by
  by_contra! h
  obtain ⟨x,hx⟩ := Ordinal.typein_surj (lt R) h
  exact (ne_of_lt (positionBound R x)) hx

theorem chartEmbedding (q : State) (hq : GradeRoot (g+2) q) :
    Nonempty (RelEmbedding
      (classLt (Compile.compute source q CompileCanary.seed).board.good (allCompiledStair source q))
      (lt R)) := by
  obtain ⟨i,hi⟩ := R.complete q hq
  obtain ⟨E⟩ := exactSourceNumericalClassIso historicalExactReceipts q
  let f := E.symm
  let e := fun p=> (⟨(i,(f.f p).val),by simp [validAddress,hi,(f.f p).property]⟩ : Block R)
  refine ⟨⟨⟨e,?_⟩,?_⟩⟩
  · intro a b h
    exact f.inj (Subtype.ext (congrArg (fun x : Block R=>x.val.2) h))
  · intro a b
    change lt R (e a) (e b) ↔ _
    simp [lt,addressLess,e,hi]
    exact f.order a b

theorem exactOrdinal : Ordinal.type (lt R)=gradeNorm (g+2) := by
  apply le_antisymm (upperBound R)
  rw [←NativeLongAsk.HistoricalQuietGraph.nativeChartGradeNorm (k:=g+2) (by omega)]
  apply Ordinal.iSup_le
  intro q
  obtain ⟨e⟩ := chartEmbedding R q.val q.property
  exact le_of_lt (lt_of_lt_of_le (rootRankLTChart source q.val) e.ordinal_type_le)

#print axioms blockWF
#print axioms lowerSegmentEmbedding
#print axioms upperBound
#print axioms chartEmbedding
#print axioms exactOrdinal
end
end NativeQuery.NativeIntrinsicBlockRank
