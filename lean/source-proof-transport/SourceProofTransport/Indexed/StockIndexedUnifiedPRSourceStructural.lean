import SourceProofTransport.Indexed.StockIndexedUnifiedPRSourceDepth
import SourceProofTransport.Indexed.StockIndexedWeakLWith
import SourceProofTransport.Indexed.StockIndexedWeakRWith

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRSourceStructural
open Z3Source RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root moveWith nominal)
open StockLazyShellLocal (Handle View splitFrame)
open StockIndexedCutTree.Full.Graft.LazyStructural
open StockLazyStructuralRun (unfocusViewWith unfocusView Side FocusInput focusInput)
open StockIndexedUnifiedPRSourceArena (Locator)
open StockIndexedUnifiedPRSourceDepth (Parent)

theorem shiftFromPath {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (mode : Shift) (P : Br) (m : Signed) (D : Br)
    (actual : bracket F = P++m::D)
    (p : Pf) (q : Seq)
    (hop : moveWith (fun _ => some u.source.header) u.source.cursor 0 =
      some (childCursor0 u.source.cursor p))
    (inferred : infer u.source.cursor.ctx p = some q)
    (child : StockNominalShells.bracket (nominal u.source.cursor.binders) u.source.cursor.ctx q =
      childBracket mode P m D) :
    (shiftFrom u mode P m D actual p q hop inferred child).h.source.path = u.source.path ++ [0] := by
  exact (shiftFrom_correct u mode P m D actual p q hop inferred child).childPath

theorem wkLPath {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (a : Fm) (p : Pf) (tag : u.source.cursor.proof = .wkL a p) :
    (weakenL u a p tag).h.source.path = u.source.path ++ [0] := by
  have old := u.source.checked
  rw [tag] at old
  by_cases wa : a.wf u.source.cursor.ctx = true
  · cases e : infer u.source.cursor.ctx p with
    | none => simp [infer,wa,e] at old
    | some q =>
      rw [weakenL_ofInput u a p tag q wa e]
      exact (weakenLWith_law u a p tag q wa e).childPath
  · simp [infer,wa] at old

theorem wkRPath {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (a : Fm) (p : Pf) (tag : u.source.cursor.proof = .wkR a p) :
    (weakenR u a p tag).h.source.path = u.source.path ++ [0] := by
  have old := u.source.checked
  rw [tag] at old
  by_cases wa : a.wf u.source.cursor.ctx = true
  · cases e : infer u.source.cursor.ctx p with
    | none => simp [infer,wa,e] at old
    | some q =>
      rw [weakenR_ofInput u a p tag q wa e]
      exact (weakenRWith_law u a p tag q wa e).childPath
  · simp [infer,wa] at old

theorem unfocusPath {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (s : Side) (i : Nat) (p : Pf) (tag : u.source.cursor.proof = s.orig i p) :
    (unfocusView u s i p tag).h.source.path = u.source.path ++ [0] := by
  let z := focusInput (tag ▸ u.source.checked)
  let B := s.base u.source.cursor z.other
  let P := s.body u.source.cursor z.pre
  let M := s.sign u.source.cursor z.formula
  let D := s.rest u.source.cursor z.tail z.other
  have fRoof : bracket F = B++(P++M::D) :=
    u.frame.trans ((congrArg (StockNominalShells.bracket (nominal u.source.cursor.binders) u.source.cursor.ctx)
      z.root).trans (by simpa only [List.append_assoc] using s.parentRoof u.source.cursor z.formula z.pre z.tail z.other))
  unfold unfocusView unfocusViewWith
  try dsimp only
  generalize splitFrame B (P++M::D) fRoof = left
  cases left with
  | mk Bf U bf bEq uEq =>
    generalize splitFrame P (M::D) uEq = right
    cases right with
    | mk Pf V pf pEq vEq =>
      cases V with
      | nil => simp [bracket] at vEq
      | cons x Df => rfl

private theorem optionAt {α β : Type} (m : Option α)
    (no : m = none → β) (yes : ∀ a, m = some a → β)
    {a : α} (e : m = some a) :
    (Option.rec (motive := fun t => m = t → β) no yes m rfl) = yes a e := by
  cases e
  rfl

private theorem applyAt {α β : Type} {m n : α} (f : m = n → β)
    (p : n = m) (h : m = m) :
    Eq.rec (motive := fun z _ => m = z → β) f p h = f p.symm := by
  cases p
  rfl

theorem ctrLPath {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (p : Pf) (tag : u.source.cursor.proof = .ctrL p) :
    (contractL u p tag).h.source.path = u.source.path ++ [0] := by
  have old := u.source.checked
  rw [tag] at old
  cases e : infer u.source.cursor.ctx p with
  | none => simp [infer,e] at old
  | some q =>
    rcases q with ⟨L,Rhs⟩
    cases L with
    | nil => simp [infer,e] at old
    | cons a tail =>
      cases tail with
      | nil => simp [infer,e] at old
      | cons b tail =>
        by_cases same : a=b
        · subst b
          simp only [contractL]
          rw [optionAt _ _ _ e,applyAt]
          dsimp only
          rw [dite_eq_left (show a = a from rfl)]
          exact shiftFromPath ..
        · simp [infer,e,same] at old

theorem ctrRPath {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (p : Pf) (tag : u.source.cursor.proof = .ctrR p) :
    (contractR u p tag).h.source.path = u.source.path ++ [0] := by
  have old := u.source.checked
  rw [tag] at old
  cases e : infer u.source.cursor.ctx p with
  | none => simp [infer,e] at old
  | some q =>
    rcases q with ⟨L,Rhs⟩
    cases Rhs with
    | nil => simp [infer,e] at old
    | cons a tail =>
      cases tail with
      | nil => simp [infer,e] at old
      | cons b tail =>
        by_cases same : a=b
        · subst b
          simp only [contractR]
          rw [optionAt _ _ _ e,applyAt]
          dsimp only
          rw [dite_eq_left (show a = a from rfl)]
          exact shiftFromPath ..
        · simp [infer,e,same] at old

#print axioms ctrLPath
#print axioms ctrRPath
#print axioms shiftFromPath
#print axioms wkLPath
#print axioms wkRPath
#print axioms unfocusPath
end StockIndexedUnifiedPRSourceStructural
