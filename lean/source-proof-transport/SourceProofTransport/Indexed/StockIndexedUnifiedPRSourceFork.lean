import SourceProofTransport.Indexed.StockIndexedUnifiedPRSourcePlan
import SourceProofTransport.Indexed.StockIndexedUnifiedPRSourceStructural

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRSourceFork
open Z3Source RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root nominal)
open StockLazyShellLocal (Handle Shell CutInput AndInput revealCutHeader revealAndHeader revealAuthCut revealAuthAnd
  revealCut revealAnd splitFrame sideG sideL sideR)
open StockLazyUnifiedFront (shellHead)
open StockIndexedUnifiedPRSourceArena (Locator)
open StockIndexedUnifiedPRSourceLoad (instrRefs codeRefs)
open StockIndexedUnifiedPRSourceDepth (Parent)

def pathOf {R : Root} {k : Nat} (x : Locator R k) : Site := x.2.source.path

def shellPaths {R : Root} {k : Nat} {F : Frame} (s : Shell R k F) : List Site :=
  (instrRefs (shellHead s)).map pathOf

theorem shellCast {R : Root} {k : Nat} {F D : Frame} (e : F = D) (s : Shell R k F) :
    shellPaths (e ▸ s) = shellPaths s := by cases e; rfl

theorem cutPaths {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (a : Fm) (l r : Pf) (tag : u.source.cursor.proof = .cut a l r)
    (I : CutInput u.source.cursor.ctx a l r u.source.header) (hk : 1 < k) :
    shellPaths (revealCutHeader u a l r tag I hk) =
      [u.source.path++[0],u.source.path++[1]] := by
  rcases u with ⟨s,height,frame,sorted⟩
  unfold revealCutHeader
  try dsimp only
  generalize e : splitFrame (F:=F) (sideG s.cursor) (sideL s.cursor I.ant ++ sideR s.cursor I.suc) _ = whole
  cases whole with
  | mk G M joined gEq mEq =>
    generalize f : splitFrame (F:=M) (sideL s.cursor I.ant) (sideR s.cursor I.suc) mEq = split
    cases split with
    | mk P D join pEq dEq =>
      cases join
      rw [shellCast]
      rfl

theorem andPaths {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (l r : Pf) (tag : u.source.cursor.proof = .andR l r)
    (I : AndInput u.source.cursor.ctx l r u.source.header) :
    shellPaths (revealAndHeader u l r tag I) =
      [u.source.path++[0],u.source.path++[1]] := by
  rcases u with ⟨s,height,frame,sorted⟩
  unfold revealAndHeader
  try dsimp only
  let A := form (nominal s.cursor.binders) I.lhs
  let B := form (nominal s.cursor.binders) I.rhs
  generalize e : splitFrame (F:=F) (sideG s.cursor ++ sideL s.cursor I.ant)
    (neg (E.conj A B) :: sideR s.cursor I.suc) _ = whole
  cases whole with
  | mk P M joined pEq mEq =>
    cases M with
    | nil => simp [bracket] at mEq
    | cons row D =>
      rcases row with ⟨role,print⟩
      rw [shellCast]
      rfl

theorem shellParents {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) (s : Shell R k F)
    (orig : shellPaths s = [u.source.path++[0],u.source.path++[1]])
    (x : Locator R k) (seen : x ∈ instrRefs (shellHead s)) : Parent (⟨F,u⟩ : Locator R k) x := by
  have h : pathOf x ∈ shellPaths s := List.mem_map.mpr ⟨x,seen,rfl⟩
  rw [orig] at h
  rcases List.mem_cons.mp h with h | h
  · exact ⟨0,h⟩
  · exact ⟨1,List.mem_singleton.mp h⟩

#print axioms cutPaths
#print axioms andPaths
end StockIndexedUnifiedPRSourceFork
