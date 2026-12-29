import NativeCanonicalMacro
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula Aperture.MarkerAddress
open Aperture.MarkerAddress.Model
noncomputable section
variable {B : Base}

abbrev canonicalI (qu : PR 1) : Interface := nativeI qu (syntaxFlagPR .term) (syntaxFlagPR .macro)

def CanonicalSourceEdge (a b : Q B) : Prop :=
    ∃ z : Q B, Canon .source z ∧ Aperture.PRA.at1 sourceRelPR z = Aperture.PRA.O ∧ l z = a ∧ l (r z) = b

def CanonicalSourcePrune (q A : Nat) : Prop :=
  setMem B A (Aperture.PRA.lit q) ∧
    ∀ t : Q B, setMem B A t → ∃ u, CanonicalSourceEdge t u ∧ setMem B A u

theorem canonReceiptRow (qu : PR 1) (q : Nat) (p rr : Q B)
    (h : receiptEval (canonicalI qu) (ck (canonicalI qu) p (Aperture.PRA.lit q)) rr ≠ Aperture.PRA.Z) :
      Canon .macro (rowReceipt rr) := by
  have he := receiptEval_eq_status _ _ _ h
  rw [he] at h
  exact (canonNativeMacro qu _ _ _ h).2.1

theorem canonQuietSuccessor (qu : PR 1) (q A : Nat)
    (hA : MarkerPrune (B:=B) (canonicalI qu) q A) (p : Q B) (hp : setMem B A p) :
    ∃ u, CanonicalSourceEdge (quietAt (canonicalI qu) q p) u ∧
      SourceBad qu (syntaxFlagPR .term) (syntaxFlagPR .macro) q A u := by
  obtain ⟨rr,hrr,hr⟩ := (hA.2 p hp).2
  have hc := (canonMacroFields _ (canonReceiptRow qu q p rr hrr)).1
  obtain ⟨hm,_⟩ := admittedMacro qu (syntaxFlagPR .term) (syntaxFlagPR .macro) q p rr hrr
  obtain ⟨_,he,hs,_⟩ := macroInitialGuard qu sourceRelPR _ _ _ hm
  obtain ⟨k,hinit,hvalid⟩ := macroInitShape qu sourceRelPR (quietAt (canonicalI qu) q p) (rowReply rr) (rowReceipt rr)
  have hk := macroAllPrefixesLive qu sourceRelPR _ _ _ Aperture.PRA.Z hm (Aperture.PRA.leZ _)
  rw [Aperture.PRA.runZ,hinit,Aperture.PRA.sndPair] at hk
  have hk' := (hvalid hk).2
  refine ⟨l (r (l (rowReceipt rr))),⟨l (rowReceipt rr),hc,hs,he,rfl⟩,.inr
    ⟨p,rr,Aperture.PRA.Z,hp,hr,?_,?_⟩⟩
  · rw [praZero]; exact zero_le _
  · unfold traceTerm silentAt initialState
    rw [Aperture.PRA.runZ,hinit,Aperture.PRA.sndPair,hk',Aperture.PRA.predS]

theorem canonTraceSuccessor (qu : PR 1) (q A : Nat)
    (hA : MarkerPrune (B:=B) (canonicalI qu) q A) (p rr j : Q B)
    (hp : setMem B A p) (hr : setMem B A (snoc p rr)) (hj : j ≤ silentLen rr) :
    ∃ u, CanonicalSourceEdge (traceTerm qu (syntaxFlagPR .term) (syntaxFlagPR .macro) q p rr j) u ∧
      SourceBad qu (syntaxFlagPR .term) (syntaxFlagPR .macro) q A u := by
  let tf := syntaxFlagPR .term
  let cf := syntaxFlagPR .macro
  obtain ⟨hm,_⟩ := liveTrace qu tf cf q A hA p rr hp hr
  have hrr := (hA.2 _ hr).1
  rw [ckAppend _ _ _ _ (hA.2 _ hp).1] at hrr
  have hc := canonReceiptRow qu q p rr hrr
  let st := silentAt qu tf cf q p rr j
  have hk : Aperture.PRA.G st ≠ Aperture.PRA.Z :=
    macroAllPrefixesLive qu sourceRelPR _ _ _ j hm ((praLeBridge _ _).mpr hj)
  by_cases hw : Aperture.PRA.F st = Aperture.PRA.Z
  · have ef : Aperture.PRA.at1 (silentStepPR sourceRelPR) st = st := by
      rw [← Aperture.PRA.Specialize.decode st,hw,silentNil]
    have endEq : silentAt qu tf cf q p rr (silentLen rr) = st :=
      Aperture.PRA.pad rfl ef ((praLeBridge _ _).mpr hj)
    have eq : traceTerm qu tf cf q p rr j = quietAt (canonicalI qu) q (snoc p rr) := by
      rw [← traceEndpoint qu tf cf q A hA p rr hp hr]
      unfold traceTerm
      rw [endEq]
    rw [eq]
    exact canonQuietSuccessor _ _ _ hA _ hr
  · rcases Aperture.PRA.ltOrEq ((praLeBridge _ _).mpr hj) with hlt|he
    · have canon := canonMacroPrefix qu (quietAt (canonicalI qu) q p) (rowReply rr) (rowReceipt rr) j hc hm ((praLeBridge _ _).mpr hj)
      have hsource : Canon .source (l (Aperture.PRA.F st)) := (canonSourcesFields _ canon.1 hw).1
      have nextLive := macroAllPrefixesLive qu sourceRelPR _ _ _ (Aperture.PRA.S j) hm hlt
      have eq : silentAt qu tf cf q p rr (Aperture.PRA.S j) =
        Aperture.PRA.at1 (silentStepPR sourceRelPR) st := Aperture.PRA.runS _ _ _
      change Aperture.PRA.G (silentAt qu tf cf q p rr (Aperture.PRA.S j)) ≠ Aperture.PRA.Z at nextLive
      rw [eq] at nextLive
      have hn : Aperture.PRA.G (Aperture.PRA.at1 (silentStepPR sourceRelPR)
          (Aperture.PRA.pairN (Aperture.PRA.F st) (Aperture.PRA.G st))) ≠ Aperture.PRA.Z := by
        rwa [Aperture.PRA.Specialize.decode]
      obtain ⟨hb,hs,_,hout⟩ := silentStepModel sourceRelPR (Aperture.PRA.F st) (Aperture.PRA.G st) hw hk hn
      rw [Aperture.PRA.Specialize.decode] at hout
      refine ⟨traceTerm qu tf cf q p rr (Aperture.PRA.S j),?_,?_⟩
      · refine ⟨l (Aperture.PRA.F st),hsource,hs,hb,?_⟩
        unfold traceTerm
        rw [eq,hout,Aperture.PRA.sndPair,Aperture.PRA.predS]
      · exact .inr ⟨p,rr,Aperture.PRA.S j,hp,hr,(praLeBridge _ _).mp hlt,rfl⟩
    · rw [he,traceEndpoint qu tf cf q A hA p rr hp hr]
      exact canonQuietSuccessor _ _ _ hA _ hr

/-- Exact original syntax flags ensure every source edge of the
projected pruning set carries a fully canonical encoded source receipt.
This is a theorem about all admitted paths, not a restriction. -/
theorem projectCanonicalPruning (qu : PR 1) (q A : Nat)
    (hA : MarkerPrune (B:=B) (canonicalI qu) q A) :
    ∃ T : Nat, CanonicalSourcePrune (B:=B) q T := by
  let tf := syntaxFlagPR .term
  let cf := syntaxFlagPR .macro
  obtain ⟨T,hT⟩ := (sourceBadWitness (B:=B) qu tf cf q A).comprehension B.enough
  have conv (t : Q B) : setMem B T t ↔ SourceBad qu tf cf q A t := by
    unfold setMem; simpa only [lit_raw] using hT (raw t)
  refine ⟨T,(conv _).mpr (.inl ⟨Aperture.PRA.Z,hA.1,?_⟩),?_⟩
  · unfold quietAt
    rw [ckEmpty,Aperture.PRA.predS]
  · intro t ht
    rcases (conv t).mp ht with ⟨p,hp,rfl⟩|⟨p,rr,j,hp,hr,hj,rfl⟩
    · obtain ⟨u,he,hh⟩ := canonQuietSuccessor qu q A hA p hp
      exact ⟨u,he,(conv _).mpr hh⟩
    · obtain ⟨u,he,hh⟩ := canonTraceSuccessor qu q A hA p rr j hp hr hj
      exact ⟨u,he,(conv _).mpr hh⟩

theorem canonicalSourceSNToKB (qu : PR 1) (q : Nat)
    (hSN : ¬ ∃ A : Nat, CanonicalSourcePrune (B:=B) q A) :
    Terminates B.table (beforeCodePR (canonicalI qu) q) := by
  apply internalKB
  rintro ⟨A,hA⟩
  exact hSN (projectCanonicalPruning qu q A hA)

#print axioms projectCanonicalPruning
#print axioms canonicalSourceSNToKB
end
end NativeLongAsk.FinitePlan.Numeric
