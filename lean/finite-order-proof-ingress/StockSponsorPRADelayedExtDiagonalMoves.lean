import StockSponsorPRADelayedExtDiagonalDispatch

/-! Reachable historical MOVE descriptor words from q24. All terms and
frames remain model values. The finite constructor tag is the only host
meta-level index; it is not used as an assumed target tree. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.ExtDiagonalMoves
open Aperture.PRA
open StockSponsor.PRA.RelateCodeModel (rawMove)
open StockSponsor.PRA.RelateCodeModel.ReadRank (desc)
open StockSponsor.Static.Relate (readCase selfCase termCase linkCase diagCase flipCase chainCase)
open StockModelStaticDispatch (chosen_entry label either_entry)
open ReadDispatch (historical walks kind_model desc_model selected_right)
variable {M : Type} [Ops M] [Model M]

def flipWord (d : M) := node1M 5 d
def bothWord (d : M) := node2M 6 (flipWord d) d

theorem diag_tag (x y : M) : Aperture.PRA.head (node2M 4 x y) = lit 4 := by
  rw [node2M,headCons]
theorem read_tag (x y : M) : Aperture.PRA.head (desc x y) = lit 0 := by
  rw [desc,node2M,headCons]
theorem flip_tag (d : M) : Aperture.PRA.head (flipWord d) = lit 5 := by
  rw [flipWord,node1M,headCons]
theorem both_tag (d : M) : Aperture.PRA.head (bothWord d) = lit 6 := by
  rw [bothWord,node2M,headCons]

def caseTable := [readCase.box,selfCase.box,termCase.box,linkCase.box,diagCase.box,flipCase.box,chainCase.box]

theorem selected {Pre : M → Prop} {Post : M → M → Prop} {Out : M → Prop}
    (s d l v : M) {i : Nat} {b : StockSponsor.Static.Branch}
    (h : Aperture.PRA.head d = lit i) (pick : caseTable[i]? = some b)
    (own : BranchAllM b (rawMove d s l v) Pre Post Out) :
    BranchAllM historical (rawMove d s l v) Pre Post Out := by
  unfold historical
  apply selected_right (by rw [kind_model,rawMove,fstPair]; exact oneNeZero)
  unfold walks
  apply dispatch_hit_all_M (i := i) ?_ pick own
  rw [desc_model,rawMove,sndPair,fstPair,h]

theorem diagMove (s x y l v : M) {Pre : M → Prop} {Post : M → M → Prop} {Out : M → Prop}
    (own : BranchAllM diagCase.box (rawMove (node2M 4 x y) s l v) Pre Post Out) :
    BranchAllM historical (rawMove (node2M 4 x y) s l v) Pre Post Out :=
  selected (i := 4) s _ l v (diag_tag x y) rfl own

theorem flipMove (s d l v : M) {Pre : M → Prop} {Post : M → M → Prop} {Out : M → Prop}
    (own : BranchAllM flipCase.box (rawMove (flipWord d) s l v) Pre Post Out) :
    BranchAllM historical (rawMove (flipWord d) s l v) Pre Post Out :=
  selected (i := 5) s _ l v (flip_tag d) rfl own

theorem bothMove (s d l v : M) {Pre : M → Prop} {Post : M → M → Prop} {Out : M → Prop}
    (own : BranchAllM chainCase.box (rawMove (bothWord d) s l v) Pre Post Out) :
    BranchAllM historical (rawMove (bothWord d) s l v) Pre Post Out :=
  selected (i := 6) s _ l v (both_tag d) rfl own

#print axioms diagMove
#print axioms flipMove
#print axioms bothMove
end StockSponsor.PRA.Delayed.ExtDiagonalMoves
