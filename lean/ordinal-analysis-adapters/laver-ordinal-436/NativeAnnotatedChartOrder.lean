import NativeAnnotatedChartRoster

/-! The independently checked postorder certificate encoding has a
recursive domain and comparator, exact grade ordinal, and a whole row
for every actual independently typed native chart. Row numbers here
belong to the new encoding, not the original tree-certificate roster. -/
namespace NativeQuery.NativeAnnotatedChartOrder
open NativeLongAsk NativeLongAsk.HistoricalQuietGraph
open NativeLongAsk.FinitePlan.Numeric.HistoricalCodec
open NativeQuery.NativeAnnotatedChartRoster NativeQuery.NativeIntrinsicBlockRank
open NativeQuery.NativeUniformChartComputable
open NativeFiniteActorLD NativeOrderAssembly NativeMarkerClassIso NativeNumericalChartUpper
open NativeConcreteOrdinal NativeLazyReceipt.Semantic Aperture.MarkerAddress
open NativeQuery.TreeOrdinalInterpretation
open Ordinal

def validName (g n : Nat) := validAddress (roster g) n.unpair
def beforeName (g a b : Nat) := addressLess (roster g) a.unpair b.unpair

theorem nameTestsC (g : Nat) : Computable (validName g) ∧ Computable₂ (beforeName g) :=
  nameTestsComputable (roster g) (rootEntryC.comp (Computable.const g) Computable.id)

abbrev Name (g : Nat) := {n : Nat // validName g n=true}
def nameLt (g : Nat) (x y : Name g) : Prop := beforeName g x.val y.val=true

noncomputable section

def nameBlockIso (g : Nat) : RelIso (nameLt g) (lt (roster g)) where
  toEquiv := {
    toFun := fun x=>⟨x.val.unpair,x.property⟩
    invFun := fun x=>⟨Nat.pair x.val.1 x.val.2,by simpa [validName,Nat.unpair_pair] using x.property⟩
    left_inv := fun x=>Subtype.ext (Nat.pair_unpair _)
    right_inv := fun x=>Subtype.ext (Nat.unpair_pair _ _)
  }
  map_rel_iff' := by intro a b; rfl

instance nameWO (g : Nat) : IsWellOrder (Name g) (nameLt g) :=
  (nameBlockIso g).toRelEmbedding.isWellOrder

theorem intrinsicNameOrderExact (g : Nat) :
    Ordinal.type (nameLt g)=gradeNorm (g+2) := by
  rw [(nameBlockIso g).ordinalType_congr,exactOrdinal]

abbrev Slice (g i : Nat) := {x : Block (roster g) // x.val.1=i}
def sliceLt (g i : Nat) (a b : Slice g i) : Prop := lt (roster g) a.val b.val

def literalCodeSlice (g i c : Nat) (hi : rootEntry g i=some c) :
    Iso (codeLt markerNative c) (sliceLt g i) where
  f x := ⟨⟨(i,x.val),by simp [validAddress,roster,hi,x.property]⟩,rfl⟩
  inj := by
    intro a b h
    exact Subtype.ext (congrArg (fun x : Slice g i=>x.val.val.2) h)
  surj := by
    intro x
    have hv := x.val.property
    have e := x.property
    have h : validCode markerNative c x.val.val.2=true := by
      simpa [validAddress,roster,e,hi] using hv
    refine ⟨⟨x.val.val.2,h⟩,?_⟩
    apply Subtype.ext; apply Subtype.ext
    exact Prod.ext e.symm rfl
  order a b := by
    simp [sliceLt,lt,addressLess,roster,hi,codeLt]

theorem intrinsicChartBlock (g : Nat) (q : State) (h : GradeRoot (g+2) q) :
    ∃ i, Nonempty (Iso
      (classLt (Compile.compute source q CompileCanary.seed).board.good (allCompiledStair source q))
      (sliceLt g i)) := by
  obtain ⟨i,hi⟩ := rootEntryComplete q h
  obtain ⟨e⟩ := exactSourceNumericalClassIso historicalExactReceipts q
  exact ⟨i,⟨e.symm.trans (literalCodeSlice g i (stateCode q) hi)⟩⟩

#print axioms nameTestsC
#print axioms intrinsicNameOrderExact
#print axioms intrinsicChartBlock
end
end NativeQuery.NativeAnnotatedChartOrder
