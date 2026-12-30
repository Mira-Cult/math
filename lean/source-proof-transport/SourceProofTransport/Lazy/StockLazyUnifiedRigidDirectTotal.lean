
import SourceProofTransport.Lazy.StockLazyUnifiedRigidRibbon
import SourceProofTransport.Lazy.StockLazyUnifiedRigidShell
import SourceProofTransport.Lazy.StockLazyUnifiedRigidStructural

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open Z3Source RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle View Shell)
open StockLazyUnifiedFront (originalHead revealHead thinView shellHead Head)
open StockIndexedCutTree.Full.Graft.LazyStructural (weakenL weakenR contractL contractR)

theorem usesThinHead {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    (x : SCode R k F) (i : Nat) (v : View R k F) (hd : revealHead hk x = .rule (thinView v))
    (body : Uses hk i (.authored v.h)) : Uses hk (i+1) x := by
  obtain ⟨y,e⟩ := Option.isSome_iff_exists.mp body
  simp [Uses,compileKnown hk _ _ _ hd,withHead,thinView,e,Option.bind_eq_bind]

theorem usesShellHead {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    {Good : ∀ {D : Frame}, Handle R k D → Prop}
    (x : SCode R k F) (i : Nat) (s : Shell R k F) (hd : revealHead hk x = .rule (shellHead s))
    (reads : ∀ {X Y : Frame} (L : View R k X) (K : View R k Y),
      shellKids s = (L.h.source.cursor.proof,K.h.source.cursor.proof) → Good L.h ∧ Good K.h)
    (kids : ∀ {D : Frame} (h : Handle R k D), Good h → Uses hk i (.authored h)) :
    Uses hk (i+2) x := by
  cases s with
  | cut a l r w L K =>
    obtain ⟨lp,kp⟩ := reads L K rfl
    obtain ⟨y,e⟩ := Option.isSome_iff_exists.mp (usesThinHead hk (.view L) i L rfl (kids _ lp))
    obtain ⟨z,f⟩ := Option.isSome_iff_exists.mp (usesThinHead hk (.view K) i K rfl (kids _ kp))
    change Uses hk ((i+1)+1) x
    simp [Uses,compileKnown hk _ _ _ hd,withHead,shellHead,e,f,Option.bind_eq_bind]
  | andF a b l r w L K =>
    obtain ⟨lp,kp⟩ := reads L K rfl
    obtain ⟨y,e⟩ := Option.isSome_iff_exists.mp (usesThinHead hk (.view L) i L rfl (kids _ lp))
    obtain ⟨z,f⟩ := Option.isSome_iff_exists.mp (usesThinHead hk (.view K) i K rfl (kids _ kp))
    change Uses hk ((i+1)+1) x
    simp [Uses,compileKnown hk _ _ _ hd,withHead,shellHead,e,f,Option.bind_eq_bind]

theorem usesTerminal {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    (h : Handle R k F) (i : Nat)
    (terminal : h.source.cursor.proof = .botL ∨ ∃ a, h.source.cursor.proof = .id a) :
    Uses hk (i+1) (.authored h) := by
  obtain ⟨t,got⟩ := StockLazyUnifiedFront.directTerminal h terminal
  let head : Head R k F := match t with
    | .bot _ p => .rule (.bot p)
    | .ident _ _ l r _ => .ident l r
  have eq : revealHead hk (.authored h) = head := by
    change originalHead hk h = _
    unfold originalHead
    split
    all_goals first
      | (simp only [got]; cases t <;> rfl)
      | (rename_i branch; rcases terminal with yes|⟨a,yes⟩ <;> rw [yes] at branch <;> contradiction)
  cases t <;> simp [Uses,compileKnown hk _ _ _ eq,withHead,head]


theorem source_wkL {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    (h : Handle R k F) (a : Fm) (p : Pf) (tag : h.source.cursor.proof = .wkL a p) :
    revealHead hk (.authored h) = .rule (thinView (weakenL h a p tag)) := by
  change originalHead hk h = _
  unfold originalHead
  split
  all_goals first
    | (rename_i branch; have e := branch.symm.trans tag; cases e <;> rfl)
    | (exfalso; solve_by_elim)

theorem source_wkR {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    (h : Handle R k F) (a : Fm) (p : Pf) (tag : h.source.cursor.proof = .wkR a p) :
    revealHead hk (.authored h) = .rule (thinView (weakenR h a p tag)) := by
  change originalHead hk h = _
  unfold originalHead
  split
  all_goals first
    | (rename_i branch; have e := branch.symm.trans tag; cases e <;> rfl)
    | (exfalso; solve_by_elim)

theorem source_ctrL {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    (h : Handle R k F) (p : Pf) (tag : h.source.cursor.proof = .ctrL p) :
    revealHead hk (.authored h) = .rule (thinView (contractL h p tag)) := by
  change originalHead hk h = _
  unfold originalHead
  split
  all_goals first
    | (rename_i branch; have e := branch.symm.trans tag; cases e <;> rfl)
    | (exfalso; solve_by_elim)

theorem source_ctrR {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    (h : Handle R k F) (p : Pf) (tag : h.source.cursor.proof = .ctrR p) :
    revealHead hk (.authored h) = .rule (thinView (contractR h p tag)) := by
  change originalHead hk h = _
  unfold originalHead
  split
  all_goals first
    | (rename_i branch; have e := branch.symm.trans tag; cases e <;> rfl)
    | (exfalso; solve_by_elim)

theorem source_unfocusL {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    (h : Handle R k F) (i : Nat) (p : Pf) (tag : h.source.cursor.proof = .unfocusL i p) :
    revealHead hk (.authored h) = .rule (thinView (StockLazyStructuralRun.unfocusView h .left i p tag)) := by
  change originalHead hk h = _
  unfold originalHead
  split
  all_goals first
    | (rename_i branch; have e := branch.symm.trans tag; cases e <;> rfl)
    | (exfalso; solve_by_elim)

theorem source_unfocusR {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    (h : Handle R k F) (i : Nat) (p : Pf) (tag : h.source.cursor.proof = .unfocusR i p) :
    revealHead hk (.authored h) = .rule (thinView (StockLazyStructuralRun.unfocusView h .right i p tag)) := by
  change originalHead hk h = _
  unfold originalHead
  split
  all_goals first
    | (rename_i branch; have e := branch.symm.trans tag; cases e <;> rfl)
    | (exfalso; solve_by_elim)

theorem source_cut {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    (h : Handle R k F) (a : Fm) (L K : Pf) (tag : h.source.cursor.proof = .cut a L K) :
    revealHead hk (.authored h) = .rule (shellHead (StockLazyShellLocal.revealCutHeader h a L K tag (StockLazyShellLocal.cutInput (tag ▸ h.source.checked)) hk)) := by
  change originalHead hk h = _
  unfold originalHead
  split
  all_goals first
    | (rename_i branch; have e := branch.symm.trans tag; cases e <;> rfl)
    | (exfalso; solve_by_elim)

theorem source_andR {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    (h : Handle R k F) (L K : Pf) (tag : h.source.cursor.proof = .andR L K) :
    revealHead hk (.authored h) = .rule (shellHead (StockLazyShellLocal.revealAndHeader h L K tag (StockLazyShellLocal.andInput (tag ▸ h.source.checked)))) := by
  change originalHead hk h = _
  unfold originalHead
  split
  all_goals first
    | (rename_i branch; have e := branch.symm.trans tag; cases e <;> rfl)
    | (exfalso; solve_by_elim)

#print axioms usesThinHead
#print axioms usesShellHead
#print axioms usesTerminal
end Aperture.Tier.RigidLazyCompiler
