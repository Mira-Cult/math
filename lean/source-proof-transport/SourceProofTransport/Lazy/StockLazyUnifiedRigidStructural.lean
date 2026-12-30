
import SourceProofTransport.Lazy.StockLazyUnifiedRigidCompile
import SourceProofTransport.Lazy.StockLazyUnifiedDirect
import SourceProofTransport.Lazy.StockLazyStructuralRun

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open Z3Source RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Cursor nominal moveWith)
open StockLazyShellLocal (Handle View)
open StockLazyUnifiedFront (revealHead originalHead thinView)
open StockIndexedCutTree.Full.Graft.LazyStructural

theorem shiftedChild {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (mode : Shift) (pre : RichGentzen.Br) (s : RichGentzen.Signed) (rest : RichGentzen.Br)
    (print : bracket F = pre++s::rest) (p : Pf) (q : Seq)
    (hop : moveWith (fun _ => some u.source.header) u.source.cursor 0 =
      some (childCursor0 u.source.cursor p))
    (inferred : infer u.source.cursor.ctx p = some q)
    (child : StockNominalShells.bracket (nominal u.source.cursor.binders) u.source.cursor.ctx q =
      childBracket mode pre s rest) :
    (shiftFrom u mode pre s rest print p q hop inferred child).h.source.cursor.proof = p := by
  unfold shiftFrom
  cases StockLazyShellLocal.splitFrame pre (s::rest) print with
  | mk front tail joined prior later =>
    cases tail with
    | nil => simp [bracket] at later
    | cons f rest => cases mode <;> rfl

theorem optionOwner {α : Type} {R : Root} {k : Nat} {F : Frame} {p : Pf}
    (o : Option α)
    (no : o = none → View R k F)
    (yes : ∀ q, o = some q → View R k F)
    (empty : ∀ he, (no he).h.source.cursor.proof = p)
    (kept : ∀ q he, (yes q he).h.source.cursor.proof = p) :
    (Option.rec (motive:=fun t => o = t → View R k F) no yes o rfl).h.source.cursor.proof = p := by
  cases o with
  | none => exact empty rfl
  | some q => exact kept q rfl

theorem transportOwner {α : Type} {R : Root} {k : Nat} {F : Frame} {p : Pf}
    {base before after : α} (e : before = after)
    (v : base = before → View R k F) (owner : ∀ h, (v h).h.source.cursor.proof = p)
    (w : base = after) :
    ((Eq.ndrec (motive:=fun t => base = t → View R k F) v e) w).h.source.cursor.proof = p := by
  cases e
  exact owner w

theorem weakenLChild {R : Root} {k : Nat} {F : Frame} (h : Handle R k F)
    (a : Fm) (p : Pf) (tag : h.source.cursor.proof = .wkL a p) :
    (weakenL h a p tag).h.source.cursor.proof = p := by
  have src := h.source.checked
  rw [tag] at src
  by_cases w : a.wf h.source.cursor.ctx = true
  · cases e : infer h.source.cursor.ctx p with
    | none => simp [infer,w,e] at src
    | some q =>
      unfold weakenL
      erw [dite_eq_left w]
      apply optionOwner
      · intro he
        rw [e] at he
        contradiction
      · intro actual he
        apply transportOwner
        intro hh
        exact shiftedChild ..
  · simp [infer,w] at src

theorem weakenRChild {R : Root} {k : Nat} {F : Frame} (h : Handle R k F)
    (a : Fm) (p : Pf) (tag : h.source.cursor.proof = .wkR a p) :
    (weakenR h a p tag).h.source.cursor.proof = p := by
  have src := h.source.checked
  rw [tag] at src
  by_cases w : a.wf h.source.cursor.ctx = true
  · cases e : infer h.source.cursor.ctx p with
    | none => simp [infer,w,e] at src
    | some q =>
      unfold weakenR
      erw [dite_eq_left w]
      apply optionOwner
      · intro he
        rw [e] at he
        contradiction
      · intro actual he
        apply transportOwner
        intro hh
        exact shiftedChild ..
  · simp [infer,w] at src

theorem contractLChild {R : Root} {k : Nat} {F : Frame} (h : Handle R k F)
    (p : Pf) (tag : h.source.cursor.proof = .ctrL p) :
    (contractL h p tag).h.source.cursor.proof = p := by
  have src := h.source.checked
  rw [tag] at src
  cases e : infer h.source.cursor.ctx p with
  | none => simp [infer,e] at src
  | some q =>
    unfold contractL
    apply optionOwner
    · intro wrong
      rw [e] at wrong
      contradiction
    · intro n eq
      have same : n = q := Option.some.inj (eq.symm.trans e)
      subst n
      apply transportOwner
      intro hg
      rcases q with ⟨ant,suc⟩
      cases ant with
      | nil => simp [infer,e] at src
      | cons a tail =>
        cases tail with
        | nil => simp [infer,e] at src
        | cons b rest =>
          by_cases same : a = b
          · subst b
            dsimp only
            erw [dite_eq_left (rfl : a = a)]
            exact shiftedChild ..
          · simp [infer,e,same] at src

theorem contractRChild {R : Root} {k : Nat} {F : Frame} (h : Handle R k F)
    (p : Pf) (tag : h.source.cursor.proof = .ctrR p) :
    (contractR h p tag).h.source.cursor.proof = p := by
  have src := h.source.checked
  rw [tag] at src
  cases e : infer h.source.cursor.ctx p with
  | none => simp [infer,e] at src
  | some q =>
    unfold contractR
    apply optionOwner
    · intro wrong
      rw [e] at wrong
      contradiction
    · intro n eq
      have same : n = q := Option.some.inj (eq.symm.trans e)
      subst n
      apply transportOwner
      intro hg
      rcases q with ⟨ant,suc⟩
      cases suc with
      | nil => simp [infer,e] at src
      | cons a tail =>
        cases tail with
        | nil => simp [infer,e] at src
        | cons b rest =>
          by_cases same : a = b
          · subst b
            dsimp only
            erw [dite_eq_left (rfl : a = a)]
            exact shiftedChild ..
          · simp [infer,e,same] at src


theorem unfocusChild {R : Root} {k : Nat} {F : Frame} (h : Handle R k F)
    (s : StockLazyStructuralRun.Side) (i : Nat) (p : Pf)
    (tag : h.source.cursor.proof = s.orig i p) :
    (StockLazyStructuralRun.unfocusView h s i p tag).h.source.cursor.proof = p := by
  unfold StockLazyStructuralRun.unfocusView StockLazyStructuralRun.unfocusViewWith
  dsimp only
  generalize StockLazyShellLocal.splitFrame _ _ _ = first
  cases first with
  | mk P M e good tail =>
    generalize StockLazyShellLocal.splitFrame _ _ tail = second
    cases second with
    | mk Q D f goodD tailD =>
      cases D with
      | nil => simp [bracket] at tailD
      | cons x ds => rfl

#print axioms unfocusChild
#print axioms contractLChild
#print axioms contractRChild
#print axioms shiftedChild
#print axioms weakenLChild
#print axioms weakenRChild
end Aperture.Tier.RigidLazyCompiler
