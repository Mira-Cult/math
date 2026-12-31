import NativeRawRootRoster
import NativeIntrinsicBlockRank
import Mathlib.Tactic.DeriveEncodable

/-! Literal enumeration of every finite raw typing certificate and
source receipt chain. The executable decoder uses the usual numerical
encoding of finite trees, with the existing canonical historical type
and receipt encodings for payloads. -/
namespace NativeQuery.NativeRawRosterCode
open NativeLongAsk NativeLongAsk.ReceiptProofPlan.Numeric
open NativeLongAsk.HistoricalQuietGraph
open NativeQuery.NativeRawCertificate NativeQuery.NativeRawRootRoster
open NativeQuery.NativeIntrinsicBlockRank

@[instance_reducible] def rosterTypeEncoding : Encodable Ty where
  encode := tyCode
  decode n := decTy (treeDecode n)
  encodek a := by simp [tyCode,tree_roundtrip]

local instance : Encodable Ty := rosterTypeEncoding

deriving instance Encodable for NativeQuery.NativeRawCertificate.Certificate

@[instance_reducible] def traceEncoding : Encodable SourceReceipt where
  encode := sourceCode
  decode n := decSource (treeDecode n)
  encodek r := by simp [sourceCode,tree_roundtrip]

local instance : Encodable SourceReceipt := traceEncoding

def rootEntry (g n : Nat) : Option Nat := do
  let (p,trace) ← Encodable.decode (α:=Certificate×List SourceReceipt) n
  rootCheck g p trace

theorem rootEntrySound {g n c : Nat} (h : rootEntry g n=some c) :
    ∃ q : State, GradeRoot (g+2) q ∧ stateCode q=c := by
  cases e : Encodable.decode (α:=Certificate×List SourceReceipt) n with
  | none=>simp [rootEntry,e] at h
  | some r=>
    obtain ⟨p,trace⟩:=r
    exact rootCheckSound (by simpa [rootEntry,e] using h)

theorem rootEntryComplete {g : Nat} (q : State) (h : GradeRoot (g+2) q) :
    ∃ n, rootEntry g n=some (stateCode q) := by
  obtain ⟨p,trace,hp⟩:=rootCheckComplete q h
  exact ⟨Encodable.encode (p,trace),by simp [rootEntry,Encodable.encodek,hp]⟩

def roster (g : Nat) : RootRoster g where
  entry := rootEntry g
  sound _ _ := rootEntrySound
  complete := rootEntryComplete

def validName (g n : Nat) : Bool := validAddress (roster g) n.unpair
def beforeName (g a b : Nat) : Bool := addressLess (roster g) a.unpair b.unpair
abbrev Name (g : Nat) := {n : Nat // validName g n=true}
def nameLt (g : Nat) (x y : Name g) : Prop := beforeName g x.val y.val=true


noncomputable section

theorem intrinsicOrderExact (g : Nat) :
    Ordinal.type (lt (roster g))=gradeNorm (g+2) := exactOrdinal _

open NativeFiniteActorLD NativeOrderAssembly NativeMarkerClassIso NativeNumericalChartUpper
open NativeConcreteOrdinal NativeLazyReceipt.Semantic Aperture.MarkerAddress
open NativeLongAsk.FinitePlan.Numeric.HistoricalCodec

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
  rw [(nameBlockIso g).ordinalType_congr,intrinsicOrderExact]

/-- A whole block, not merely a cofinal embedded subset. -/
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

#print axioms rootEntrySound
#print axioms rootEntryComplete
#print axioms intrinsicOrderExact
#print axioms intrinsicNameOrderExact
#print axioms intrinsicChartBlock
end
end NativeQuery.NativeRawRosterCode
