import NativeReaderClock.DialogueInversion
import NativeConcreteOrdinal
import NativeHistoricalQuietGraph
import TreeOrdinalInterpretation
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace NativeQuery.NativeReaderClock
open NativeQuery.NativeAnnotationErasure
open NativeLongAsk.OrderTraversalShape.S
open NativeLongAsk.HistoricalQuietGraph
open NativeLongAsk (Term)
open NativeLazyReceipt.Semantic
open NativeConcreteOrdinal NativeQuery.TreeOrdinalInterpretation
open Aperture Ordinal

/-- Exact selection of the target root dialogue from the closed addressed
expression, not from a proof of source well-foundedness. -/
theorem decodeClosed {t : Aperture.Pure.S} {d : Nat} (h : Aperture.Pure.Scoped d t) : ClosedAt d (decode t) := by
  induction t generalizing d with
  | var i=>exact h
  | lam b ih=>exact ih h
  | app f x ihf ihx=>exact ⟨ihf h.1,ihx h.2⟩
  | draw=>simp [decode,rawDraw,ClosedAt]

theorem renId (t : Sh) : t.ren id=t := by
  induction t with
  | var=>rfl
  | lam b ih=>
    have e : NativeLongAsk.upRen id=id := by funext i; cases i <;> rfl
    simp [Shape.ren,e,ih]
  | app f x ihf ihx=>simp [Shape.ren,ihf,ihx]
  | gen b ih=>simp [Shape.ren,ih]
  | spec b ih=>simp [Shape.ren,ih]
  | ask b ih=>simp [Shape.ren,ih]

theorem normalizedDialogueBound {g : Nat} {m : Sh} {a : Aperture.Tier.Ty}
    (d : NormalizedCheck g [] m a) :
    ∃ T : Tree Nat,Dialogue (translateShape m) T ∧ rank T≤rank (Graded.cap g d.width true) := by
  obtain ⟨T,hT,hb⟩:=normalizedWidthBound d
  have hd:=pureRunsDialogue hT
  have hc : ClosedAt 0 (decode (lower m id)) := decodeClosed (d.root.scope)
  have eroot : readConfig (Aperture.Pure.start (lower m id))=translateShape m := by
    change (decode (lower m id)).sub (readEnv Aperture.Pure.Value.free)=translateShape m
    rw [subClosedZero hc,decodeLower,renId]
  exact ⟨T,eroot ▸ hd,mono hb⟩

/-- The exact actual historical quiet source rank is bounded by the
selected target tree. We use the genuine one-reply macro and all
numerical replies, including every repeated fair schedule index. -/
theorem quietDialogueRankBound (q : State) (T : Tree Nat)
    (h : Dialogue (nativeRep q.val) T) : sourceOrdinalRank source q≤rank T := by
  induction q using source.wf.induction generalizing T with
  | h q ih=>
    cases e : active q with
    | false=>
      rw [(sourceOrdinalSpec source).1 q e]
      exact bot_le
    | true=>
      obtain ⟨u,hu,hs⟩:=queryAtMacro q 0 e
      obtain ⟨f,ef,_⟩:=consumeNativeReply h hu
      subst T
      rw [(sourceOrdinalSpec source).2 q e]
      apply Ordinal.iSup_le
      intro i
      let n:=(diagPair i).1
      obtain ⟨v,hv,hvs⟩:=queryAtMacro q n e
      obtain ⟨f',e',h'⟩:=consumeNativeReply h hv
      have ee : f=f' := Tree.node.inj e'
      subst f'
      have hp := consumeNativeSilent h' hvs
      have hr := ih (source.next q i) (source.step q e i) (f n) hp
      change sourceOrdinalRank source (source.next q i)+1≤rank (.node f)
      exact le_trans (add_le_add hr (le_refl _)) (Ordinal.le_iSup (fun j=>rank (f j)+1) n)

/-- A direct fixed-width all-legal clock bound for any actual native
term supplied with its normalized type annotation certificate. The
source accessibility used to form the actual quiet state is derived
from the typed target's own clock dialogue. No numerical receipt
well-ordering result or accepted Stock source proof is invoked. -/
theorem actualNativeClockBound {g : Nat} {t : Term} {a : Aperture.Tier.Ty}
    (d : NormalizedCheck g [] (shape t) a) :
    ∃ q : State, NativeLazyReceipt.Silent t q.val ∧
      sourceOrdinalRank source q≤rank (Graded.cap g d.width true) := by
  obtain ⟨T,hT,hb⟩:=normalizedDialogueBound d
  obtain ⟨q,hq⟩:=normalize t (nativeAccessible hT)
  exact ⟨q,hq,le_trans (quietDialogueRankBound q T (consumeNativeSilent hT hq)) hb⟩

#print axioms normalizedDialogueBound
#print axioms quietDialogueRankBound
#print axioms actualNativeClockBound
end NativeQuery.NativeReaderClock
