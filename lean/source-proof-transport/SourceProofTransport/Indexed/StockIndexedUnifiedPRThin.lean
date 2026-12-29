import SourceProofTransport.Indexed.StockIndexedUnifiedPRScaffold
import SourceProofTransport.Indexed.StockIndexedUnifiedDeterministic

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRThin
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell (Cell Env)
open StockLazyUnifiedFront (Code next revealHead)
open StockArithmeticTerminal (badRoof)
open StockIndexedUnifiedBadPrefix (Cursor)
open StockIndexedUnifiedPRScaffold (vec slots run4 pullPR pullSuffixExact)
open StockIndexedUnifiedDeterministic (tryStep)

def words {S : Frame → Type} {k : Nat}
    (pack : {C : Frame} → {m : Signed} → Cell S k C m → Nat)
    {C F : Frame} (g : Env S k C F) : List Nat :=
  match g with
  | .nil => []
  | .cons v tail => pack v :: words pack tail
termination_by structural g

theorem selectedWord {S : Frame → Type} {k : Nat}
    (pack : {C : Frame} → {m : Signed} → Cell S k C m → Nat)
    {C F : Frame} (g : Env S k C F) {r : Role} {m : Signed} (atPort : Read F r m) :
    (words pack g)[atPort.slot]? = some (pack (g.read atPort)) := by
  cases g with
  | nil => have bad := atPort.hit; simp at bad
  | @cons D row v tail =>
    rcases atPort with ⟨i,hit⟩
    cases i with
    | zero =>
      have e : row = ⟨r,m⟩ := Option.some.inj hit
      cases e
      rfl
    | succ i => exact selectedWord pack tail ⟨i,hit⟩
termination_by structural g

theorem orderedWords {S : Frame → Type} {k : Nat}
    (pack : {C : Frame} → {m : Signed} → Cell S k C m → Nat)
    {C F D : Frame} (g : Env S k C F) (map : ThinMap F D) :
    words pack (g.pull map) = (slots map).map (fun i => (words pack g)[i]?.getD 0) := by
  induction map with
  | nil => rfl
  | cons p q ih =>
    change pack (g.read p) :: words pack (g.pull q) =
      (words pack g)[p.slot]?.getD 0 :: (slots q).map (fun i => (words pack g)[i]?.getD 0)
    rw [selectedWord pack g p,ih]
    rfl

/-- Concrete PR projection of the actual destination capture, not just
its charge. The cell-code function is an explicit input of the coding
theorem; no global cell codec or provider recursion is inferred. -/
theorem actualProjectedEnv {S : Frame → Type} {k : Nat}
    (pack : {C : Frame} → {m : Signed} → Cell S k C m → Nat)
    {C F D : Frame} (g : Env S k C F) (map : ThinMap F D) :
    let is := slots map
    run4 pullPR is.length is.length (vec is) (vec (words pack g)) = vec (words pack (g.pull map)) := by
  dsimp only
  rw [pullSuffixExact _ _ _ (Nat.le_refl _),Nat.sub_self,List.drop_zero,orderedWords]

theorem actualThinStep {R : Root} {k : Nat} (hk : 1 < k) {C F D : Frame}
    (p : Code R k F) (g : Env (Code R k) k C F) (bad : badRoof (bracket C) = true)
    (lens : ThinMap F D) (body : Code R k D) (head : revealHead hk p = .rule (.thin lens body))
    (pack : {B : Frame} → {m : Signed} → Cell (Code R k) k B m → Nat) :
    let nextCursor : Cursor R k := ⟨C,.exec body (g.pull lens),bad⟩
    let is := slots lens
    (tryStep hk ⟨C,.exec p g,bad⟩).map Subtype.val = some nextCursor ∧
      run4 pullPR is.length is.length (vec is) (vec (words pack g)) = vec (words pack (g.pull lens)) := by
  have move : next hk (.exec p g) = .act (.go (.exec body (g.pull lens))) := by
    simp only [next,head,StockLazyUnifiedCommand.exec]
  refine ⟨?_,actualProjectedEnv pack g lens⟩
  unfold tryStep
  split
  · rename_i a actual
    have exactA := StockLazyUnifiedFront.Result.act.inj (actual.symm.trans move)
    cases exactA
    rfl
  all_goals
    rename_i actual
    rw [move] at actual
    contradiction

#print axioms actualProjectedEnv
#print axioms actualThinStep
end StockIndexedUnifiedPRThin
