import StockSponsorBilledShell
/-!
**Search terms** · splitFrame full shell | authored branching price |
two-premise numerical addresses | cut pivot and right conjunction

The split steps follow the two port proofs in StockIndexedLazyView.
Now preserve the complete payment and the original addresses across
the two equalities, using the actual shell writer in each case.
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


open StockLazyShellLocal (Shell CutInput AndInput revealCut revealAnd revealCutHeader
  revealAndHeader revealAuthCut revealAuthAnd childCursor)
open StockIndexedCutTree.Full.Graft.LazyView (castThin_mpr_index moveThin_cast andRoute)
open StockIndexedCutTree.Full.Graft.Deferred (branchSlot rotateSlot)
open StockIndexedSponsorForkQuotient (signedCut signedBoth exactCutWrite exactAndWrite
  shellPlan numerical)

namespace Rules

theorem cutBilled (hk : 1 < k) (u : Handle R k F) (a : Fm) (L K : Pf)
    (tag : u.source.cursor.proof = .cut a L K)
    (I : CutInput u.source.cursor.ctx a L K u.source.header) :
    Billed hk u.source L K (cut (current u.source)) (revealCutHeader u a L K tag I hk) := by
  rcases u with ⟨s,height,frame,sorted⟩
  unfold revealCutHeader
  dsimp only
  generalize splitFrame _ _ _ = w
  cases w with
  | mk G M join gEq mEq =>
    generalize splitFrame _ _ mEq = next
    cases next with
    | mk P D rest pEq dEq =>
      cases rest
      apply castBilled
      have z := join.trans (List.append_assoc G P D).symm
      let via : Handle R k (G++P++D) := ⟨s,height,z ▸ frame,z ▸ sorted⟩
      exact cutBody hk (G:=G) (P:=P) (D:=D) via a L K tag I
        (StockLazyShellLocal.edgeRole s.path (G++P++D) 0)
        (StockLazyShellLocal.edgeRole s.path (G++P++D) 1)
        (StockLazyShellLocal.nominalPivot s.cursor.binders hk height I.pivot) gEq pEq dEq

theorem andBilled (hk : 1 < k) (u : Handle R k F) (L K : Pf)
    (tag : u.source.cursor.proof = .andR L K)
    (I : AndInput u.source.cursor.ctx L K u.source.header) :
    Billed hk u.source L K (andR (current u.source)) (revealAndHeader u L K tag I) := by
  rcases u with ⟨s,height,frame,sorted⟩
  unfold revealAndHeader
  dsimp only
  generalize splitFrame _ _ _ = w
  cases w with
  | mk P M join pEq mEq =>
    cases M with
    | nil => simp [rows] at mEq
    | cons f D =>
      cases f with
      | mk role printed =>
        simp only [StockIndexedCutTree.ITree.bracket_cons,List.cons.injEq] at mEq
        cases mEq with
        | intro h dEq =>
          apply castBilled
          let a := form (nominal s.cursor.binders) I.lhs
          let b := form (nominal s.cursor.binders) I.rhs
          let f : Frame := P++⟨role,neg (.conj a b)⟩::D
          have z : F = f := join.trans (congrArg (fun v : Signed => P++⟨role,v⟩::D) h)
          let via : Handle R k f := ⟨s,height,z ▸ frame,z ▸ sorted⟩
          exact andBody hk (P:=P) (D:=D) (focus:=role) (a:=a) (b:=b) via L K tag I
            (StockLazyShellLocal.edgeRole s.path f 0)
            (StockLazyShellLocal.edgeRole s.path f 1) rfl rfl pEq dEq

theorem cut_eq (hk : 1 < k) {a : Fm} {l r : Pf} (own : h.source.cursor.proof = .cut a l r) :
    Double (locate hk h) (same (frameAt (locate hk h)) l) (same (frameAt (locate hk h)) r)
      (cut (frameAt (locate hk h))) := by
  obtain ⟨y,z,e,f,g⟩ := cutBilled hk h a l r own (StockLazyShellLocal.cutInput (own ▸ h.source.checked))
  exact ⟨y,z,e,f,(exactCutWrite hk h a l r own).1.trans g⟩

theorem andR_eq (hk : 1 < k) {l r : Pf} (own : h.source.cursor.proof = .andR l r) :
    Double (locate hk h) (same (frameAt (locate hk h)) l) (same (frameAt (locate hk h)) r)
      (andR (frameAt (locate hk h))) := by
  obtain ⟨y,z,e,f,g⟩ := andBilled hk h l r own (StockLazyShellLocal.andInput (own ▸ h.source.checked))
  exact ⟨y,z,e,f,(exactAndWrite hk h l r own).1.trans g⟩

#print axioms cut_eq
#print axioms andR_eq
end Rules
end StockSponsor.Static
