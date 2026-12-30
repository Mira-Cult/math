import StockSponsorStructuralLaws
/-!
**Search terms** · exact unilateral structural instructions | ordinary left and
right contraction | unfocus | weakening | ordered administrative thinnings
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

def wkL (S : Setting) := redirected (dropSlot (left0 S.1)) S.1

theorem wkL_eq (hk : 1 < k) {a : Fm} {p : Pf} (own : h.source.cursor.proof = .wkL a p) :
    Single (locate hk h) (same (frameAt (locate hk h)) p) (wkL (frameAt (locate hk h))) := by
  have ok := h.source.checked
  rw [own] at ok
  have ha : a.wf h.source.cursor.ctx = true := by
    by_cases e : a.wf h.source.cursor.ctx = true
    · exact e
    · simp [infer,e] at ok
  obtain ⟨q,seen⟩ : ∃ q, infer h.source.cursor.ctx p = some q := by
    cases e : infer h.source.cursor.ctx p with
    | none => simp [infer,ha,e] at ok
    | some q => exact ⟨q,rfl⟩
  let v := weakenLWith h a p own q ha seen
  have law := weakenLWith_law h a p own q ha seen
  refine pull_eq hk (h:=h) v _ (by simp [move,moveWith,own,childCursor0]) law.childPath ?_ ?_
  · rw [shifted _ _ v law]
    rw [left_width]
    rfl
  · dsimp only [v]
    rw [← weakenL_ofInput h a p own q ha seen]
    rcases h with ⟨⟨path,⟨ctx,sp,tp,pf,sco⟩,orig,seq,checked⟩,height,frame,sorted⟩
    dsimp only at own
    cases own
    rfl

def wkR (S : Setting) := redirected (dropSlot (right0 S.1 S.2.2)) S.1

theorem wkR_eq (hk : 1 < k) {a : Fm} {p : Pf} (own : h.source.cursor.proof = .wkR a p) :
    Single (locate hk h) (same (frameAt (locate hk h)) p) (wkR (frameAt (locate hk h))) := by
  have ok := h.source.checked
  rw [own] at ok
  have ha : a.wf h.source.cursor.ctx = true := by
    by_cases e : a.wf h.source.cursor.ctx = true
    · exact e
    · simp [infer,e] at ok
  obtain ⟨q,seen⟩ : ∃ q, infer h.source.cursor.ctx p = some q := by
    cases e : infer h.source.cursor.ctx p with
    | none => simp [infer,ha,e] at ok
    | some q => exact ⟨q,rfl⟩
  let v := weakenRWith h a p own q ha seen
  have law := weakenRWith_law h a p own q ha seen
  refine pull_eq hk (h:=h) v _ (by simp [move,moveWith,own,childCursor0]) law.childPath ?_ ?_
  · rw [shifted _ _ v law]
    have shape : (⟨q.ant,a::q.suc⟩ : Seq) = h.source.header := by
      simpa [infer,ha,seen] using ok
    rw [show q.ant = h.source.header.ant by rw [← shape]]
    rw [right_width]
    rfl
  · dsimp only [v]
    rw [← weakenR_ofInput h a p own q ha seen]
    rcases h with ⟨⟨path,⟨ctx,sp,tp,pf,sco⟩,orig,seq,checked⟩,height,frame,sorted⟩
    dsimp only at own
    cases own
    rfl

def ctrL (S : Setting) := redirected (duplicateSlot (left0 S.1)) S.1

theorem ctrL_eq (hk : 1 < k) {p : Pf} (own : h.source.cursor.proof = .ctrL p) :
    Single (locate hk h) (same (frameAt (locate hk h)) p) (ctrL (frameAt (locate hk h))) := by
  let v := contractL h p own
  have law := ctrL_law (h:=h) own
  refine pull_eq hk (h:=h) v _ (by simp [move,moveWith,own,childCursor0]) law.childPath ?_ ?_
  · rw [shifted _ _ v law]
    rw [left_width]
    rfl
  · dsimp only [v]
    rcases h with ⟨⟨path,⟨ctx,sp,tp,pf,sco⟩,orig,seq,checked⟩,height,frame,sorted⟩
    dsimp only at own
    cases own
    rfl

def ctrR (S : Setting) := redirected (duplicateSlot (right0 S.1 S.2.2)) S.1

theorem ctrR_eq (hk : 1 < k) {p : Pf} (own : h.source.cursor.proof = .ctrR p) :
    Single (locate hk h) (same (frameAt (locate hk h)) p) (ctrR (frameAt (locate hk h))) := by
  let v := contractR h p own
  have law := ctrR_law (h:=h) own
  refine pull_eq hk (h:=h) v _ (by simp [move,moveWith,own,childCursor0]) law.childPath ?_ ?_
  · rw [shifted _ _ v law]
    rw [right_width]
    rfl
  · dsimp only [v]
    rcases h with ⟨⟨path,⟨ctx,sp,tp,pf,sco⟩,orig,seq,checked⟩,height,frame,sorted⟩
    dsimp only at own
    cases own
    rfl

def unfocusL (S : Setting) (j : Nat) := redirected (focusAfter (left0 S.1) j) S.1

theorem unfocusL_eq (hk : 1 < k) {j : Nat} {p : Pf} (own : h.source.cursor.proof = .unfocusL j p) :
    Single (locate hk h) (same (frameAt (locate hk h)) p) (unfocusL (frameAt (locate hk h)) j) := by
  let v := unfocusView h .left j p own
  have law := unfoldLaw h .left j p own
  refine pull_eq hk (h:=h) v _ (by simp [move,moveWith,own,childCursor0]) law.originalChild ?_ ?_
  · rw [exchanged _ _ v law]
    unfold focusPrefix
    simp only [StockLazyStructuralRun.Side.base,left_width]; rfl
  · dsimp only [v]
    rcases h with ⟨⟨path,⟨ctx,sp,tp,pf,sco⟩,orig,seq,checked⟩,height,frame,sorted⟩
    dsimp only at own
    cases own
    rfl

def unfocusR (S : Setting) (j : Nat) := redirected (focusAfter (right0 S.1 S.2.2) j) S.1

theorem unfocusR_eq (hk : 1 < k) {j : Nat} {p : Pf} (own : h.source.cursor.proof = .unfocusR j p) :
    Single (locate hk h) (same (frameAt (locate hk h)) p) (unfocusR (frameAt (locate hk h)) j) := by
  let v := unfocusView h .right j p own
  have law := unfoldLaw h .right j p own
  refine pull_eq hk (h:=h) v _ (by simp [move,moveWith,own,childCursor0]) law.originalChild ?_ ?_
  · rw [exchanged _ _ v law]
    unfold focusPrefix
    let z := focusInput (s:=.right) (i:=j) (p:=p) (own ▸ h.source.checked)
    have ids : z.other = h.source.header.ant :=
      congrArg Seq.ant z.root.symm
    change (List.range _).map (focusAfter (sideG h.source.cursor ++
      sideL h.source.cursor z.other).length j) = _
    rw [ids,right_width]
    rfl
  · dsimp only [v]
    rcases h with ⟨⟨path,⟨ctx,sp,tp,pf,sco⟩,orig,seq,checked⟩,height,frame,sorted⟩
    dsimp only at own
    cases own
    rfl


#print axioms wkL_eq
#print axioms wkR_eq
#print axioms ctrL_eq
#print axioms ctrR_eq
#print axioms unfocusL_eq
#print axioms unfocusR_eq
end Rules
end StockSponsor.Static
