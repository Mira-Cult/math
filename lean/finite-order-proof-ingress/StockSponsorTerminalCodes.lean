import StockSponsorLogicalCodes
import StockIndexedSponsorForkQuotient
import SourceProofTransport.Indexed.StockIndexedWeakLWith
import SourceProofTransport.Indexed.StockIndexedWeakRWith
import SourceProofTransport.Indexed.StockIndexedLazyExchange
/-!
**Search terms** · first literal read | physical identity slot |
arbitrary source evidence | left guard block | direct bot terminal
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (proof nodeArgSmaller)
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open Z3Source (SortTy NumTm Tm Fm Pf Seq Ctx Site infer)
open RichGentzen RichGentzen.Signed
open StockIndexedCutTree (Frame Role Read Row ThinMap)
open StockIndexedCutTree renaming bracket → rows
open StockTheoryLeafEnvelope (Root Cursor nominal move moveWith seek asRule)
open StockLazyShellLocal (Handle Origin hdr)
open StockLazyUnifiedFront (Code Head originalHead revealHead)
open StockLazyLogicalPlan (routeIndices)
open Occurrence

variable {X Y Z A B : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}
variable {R : Root} {k : Nat} {F D P : Frame} {h : Handle R k F}

open StockLazyShellLocal (View sideG sideL sideR seekKid splitFrame)
open StockLazyTerminal (prepare exactRead)
open StockLazyUnifiedPreparation (guardWidth)
open StockLazyUnifiedFront (thinView)
open StockIndexedCutTree.AndGate (parentIndex readParent readParent_index)
open StockIndexedCutTree.Full.Graft.LazyView (dropSlot)
open StockIndexedCutTree.Full.Graft.LazyStructural
open StockIndexedCutTree.Full.Graft.LazyExchange
open StockLazyStructuralRun (unfocusView focusInput)
open StockIndexedSponsorForkQuotient (listOf routeLength)
open Paths
open Rules

namespace Rules

theorem left_width (c : Cursor) : (sideG c).length = left0 c.ctx := guardWidth _ _

theorem right_width (c : Cursor) (q : Seq) :
    (sideG c ++ sideL c q.ant).length = right0 c.ctx q := by
  simp only [List.length_append,left_width,sideL,List.length_map]
  rfl

theorem origin_width (u : Handle R k F) :
    F.length = right0 u.source.cursor.ctx u.source.header + u.source.header.suc.length := by
  simpa only [rows,List.length_map,hdr,StockNominalShells.bracket,List.length_append,
    guardWidth,right0,Nat.add_assoc] using congrArg List.length u.frame

theorem reads_slot {s : Signed} {i : Nat} {e : (rows F)[i]? = some s} :
    (exactRead i e).1.2.slot = i := (exactRead _ _).2

theorem terminal_id (hk : 1 < k) {a : Fm} (own : h.source.cursor.proof = .id a) :
    write hk (.authored h) = link (left0 h.source.cursor.ctx) (left0 h.source.cursor.ctx + 1) := by
  rcases h with ⟨⟨path,⟨ctx,sp,tp,p,sco⟩,orig,seq,checked⟩,height,frame,sorted⟩
  dsimp only at own
  cases own
  rw [write_eq]
  simp only [revealHead,originalHead,prepare,head,reads_slot,left_width]

theorem terminal_bot (hk : 1 < k) (own : h.source.cursor.proof = .botL) :
    write hk (.authored h) = haltAt (left0 h.source.cursor.ctx) := by
  rcases h with ⟨⟨path,⟨ctx,sp,tp,p,sco⟩,orig,seq,checked⟩,height,frame,sorted⟩
  dsimp only at own
  cases own
  rw [write_eq]
  simp only [revealHead,originalHead,prepare,head,instruction,reads_slot,left_width]

def caseId : Task (At.word (shape:=Pf.id)) At.descend At.plan := by
  let s := (At.scenePR (shape:=Pf.id)).first.Paths_left0
  exact ((s.StockSponsor_link (s.sum (Rep.K 1))).change fun z =>
    (terminal_id z.n.hk (h:=z.n.owner) z.face).symm).finish

def mkBotL (_ : Unit) := Pf.botL

def caseBotL : Task (At.word (shape:=mkBotL)) At.descend At.plan := by
  let s := (At.scenePR (shape:=mkBotL)).first.Paths_left0
  exact (s.StockSponsor_haltAt.change fun z =>
    (terminal_bot z.n.hk (h:=z.n.owner) z.face).symm).finish

#print axioms caseBotL
#print axioms caseId
end Rules
end StockSponsor.Static
