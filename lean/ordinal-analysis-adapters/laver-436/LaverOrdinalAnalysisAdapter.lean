import OrdinalAnalysis.Spec
import OrdinalAnalysis.Registry
import NativeIntrinsicAllMoveRank
import NativeHRootStock
import NativeRawForwardBridge
import GraphMarkerOriginalDirect

namespace OrdinalAnalysisAdapters.Laver
open NativeLazyReceipt.Semantic NativeFiniteActorLD
open OrdinalAnalysis

/-- The intrinsic quotient is a legal order independently of the arithmetic
    compiler. No source-theory assertion occurs in its definition. -/
def intrinsicOrder {M : Carrier} (G : Good M) (P : LocalStair G) :
    Order (RankClass G P) :=
  ⟨fun _ => True, classLt G P⟩

theorem intrinsicWF {M : Carrier} (G : Good M) (P : LocalStair G) :
    WellFoundedSpec (intrinsicOrder G P) :=
  WellFoundedSpec.ofAmbient (classWF G P)

def intrinsic {M : Carrier} (G : Good M) (P : LocalStair G) :=
  Registry.entry ⟨"Intrinsic algebra (good carrier with local staircase)",
    "Native Laver-algebra rank quotient"⟩ (PLift.up (intrinsicWF G P))

open Z3Source NativeLongAsk NativeLongAsk.FinitePlan.Numeric
open Aperture.Bridge Aperture.MarkerAddress Aperture.Formula

structure TypedRootInput where
  k : Nat
  t : Term
  a : HType
  q : PR 1

def typedAdmitted (i : TypedRootInput) : Prop :=
  2 ≤ i.k ∧ HTyped i.k (fun _ => 0) [] i.t i.a ∧ tmScoped 0 0 i.t

def typedResult (i : TypedRootInput) (p : Pf) : Prop :=
  infer (Ctx.empty i.k) p = some ⟨[], [WO (formula (beforeCodePR (canonicalI i.q) (tmCode i.t)))]⟩

theorem typedProofExistence : ProofExistence TypedRootInput Pf typedAdmitted typedResult :=
  ⟨fun i h => hRootStock h.1 i.t i.a h.2.1 h.2.2 i.q⟩

structure RawRootInput where
  k : Nat
  t : Term
  a : Ty
  quiet : Term

def rawAdmitted (i : RawRootInput) : Prop :=
  2 ≤ i.k ∧ RawTypedFwd i.k (fun _ => 0) [] i.t i.a ∧
    tmScoped 0 0 i.t ∧ LiteralSourceTrace (HistoricalCodec.tCode i.t) (HistoricalCodec.tCode i.quiet)

def rawResult (i : RawRootInput) (p : Pf) : Prop :=
  infer (Ctx.empty i.k) p = some ⟨[], [WO (formula (beforeCodePR HistoricalCodec.markerNative (HistoricalCodec.tCode i.quiet)))]⟩

theorem rawProofExistence : ProofExistence RawRootInput Pf rawAdmitted rawResult :=
  ⟨fun i h => rawHistoricalRootStock h.1 i.t i.a h.2.1 h.2.2.1 i.quiet h.2.2.2⟩

def typedUpper :=
  Registry.entry ⟨"Finite-order arithmetic", "Same-grade typed-root proof existence"⟩
    (PLift.up typedProofExistence)

def rawUpper :=
  Registry.entry ⟨"Finite-order arithmetic", "Admitted raw-root proof existence"⟩
    (PLift.up rawProofExistence)

def originalDescent :=
  Registry.entry ⟨"Finite-order arithmetic", "Original-source intrinsic object-PRA descent"⟩
    (PLift.up Aperture.MarkerAddress.Graph.OriginalDirect.originalIntrinsicDescent)

#print axioms intrinsicWF
#print axioms typedUpper
#print axioms rawUpper
#print axioms originalDescent
end OrdinalAnalysisAdapters.Laver
