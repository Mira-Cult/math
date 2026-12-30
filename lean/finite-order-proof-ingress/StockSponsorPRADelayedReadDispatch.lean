import StockSponsorPRAReadRank
import StockModelStaticDispatch

/-! Hereditary READ uses exactly the old three dispatch locations. This
is only original executable branch selection, with no assumptions or
claims about the selected material. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.PRA.Delayed.ReadDispatch
open Aperture.PRA
open Aperture.Bridge (PR)
open Aperture.Code (left right)
open StockSponsor.Static (Branch dispatch readTag)
open StockSponsor.Static.Relate (clauses natCase setCase readCase selfCase termCase
  linkCase diagCase flipCase chainCase)
open StockSponsor.PRA.RelateCodeModel (rawAsk rawMove)
open StockSponsor.PRA.RelateCodeModel.ReadRank (askJob moveJob desc)
open StockModelStaticDispatch (either_entry)
variable {M : Type} [Ops M] [Model M]

def kindFlag : PR 1 := left (.proj 0)
def sortFlag : PR 1 := left (right (.proj 0))
def descriptorFlag : PR 1 := readTag sortFlag
def requests : Branch := Branch.either sortFlag natCase.box setCase.box
def walks : Branch := dispatch descriptorFlag
  [readCase.box,selfCase.box,termCase.box,linkCase.box,diagCase.box,flipCase.box,chainCase.box]
def historical : Branch := Branch.either kindFlag requests walks

theorem entry_eq : clauses.entry = historical.entry := rfl
theorem turn_eq : clauses.turn = historical.turn := rfl
theorem bound_eq : clauses.bound = historical.bound := rfl

theorem selected_left {flag : PR 1} {l r : Branch} {x : M} {P : M → Prop}
    {Q : M → M → Prop} {R : M → Prop} (z : at1 flag x = Z)
    (h : BranchAllM l x P Q R) : BranchAllM (Branch.either flag l r) x P Q R := by
  unfold BranchAllM at h ⊢
  rw [either_entry,z,condZ]
  exact (branch_left_all_M h).weaken (fun _ h' => h') (fun _ _ h' => h')
    (fun _ h' => h') (Nat.le_max_left _ _)

theorem selected_right {flag : PR 1} {l r : Branch} {x : M} {P : M → Prop}
    {Q : M → M → Prop} {R : M → Prop} (z : at1 flag x ≠ Z)
    (h : BranchAllM r x P Q R) : BranchAllM (Branch.either flag l r) x P Q R := by
  unfold BranchAllM at h ⊢
  rw [either_entry,condNZ z]
  exact (branch_right_all_M h).weaken (fun _ h' => h') (fun _ _ h' => h')
    (fun _ h' => h') (Nat.le_max_right _ _)

theorem kind_model (w : M) : at1 kindFlag w = F w := by
  unfold at1 kindFlag
  rw [leftE,Equations.proj] <;> rfl

theorem sort_model (w : M) : at1 sortFlag w = F (G w) := by
  unfold at1 sortFlag
  rw [leftE,rightE,Equations.proj] <;> rfl

theorem desc_model (w : M) : at1 descriptorFlag w = Aperture.PRA.head (F (G w)) := by
  unfold at1 descriptorFlag readTag sortFlag
  rw [headE,leftE,rightE,Equations.proj] <;> rfl

theorem nat_ask {Pre : M → Prop} {Post : M → M → Prop} {Out : M → Prop}
    (x y C : M) (own : BranchAllM natCase.box (askJob Z x y C) Pre Post Out) :
    BranchAllM historical (askJob Z x y C) Pre Post Out := by
  unfold historical requests
  apply selected_left (by rw [kind_model,askJob,rawAsk,fstPair])
  exact selected_left (by rw [sort_model,askJob,rawAsk,sndPair,fstPair]) own

theorem set_ask {Pre : M → Prop} {Post : M → M → Prop} {Out : M → Prop}
    (s x y C : M) (own : BranchAllM setCase.box (askJob (S s) x y C) Pre Post Out) :
    BranchAllM historical (askJob (S s) x y C) Pre Post Out := by
  unfold historical requests
  apply selected_left (by rw [kind_model,askJob,rawAsk,fstPair])
  exact selected_right
    (by rw [sort_model,askJob,rawAsk,sndPair,fstPair]; exact Equations.nz _) own

theorem move {Pre : M → Prop} {Post : M → M → Prop} {Out : M → Prop}
    (s x y a b dir C : M) (own : BranchAllM readCase.box (moveJob s x y a b dir C) Pre Post Out) :
    BranchAllM historical (moveJob s x y a b dir C) Pre Post Out := by
  unfold historical
  apply selected_right (by rw [kind_model,moveJob,rawMove,fstPair]; exact oneNeZero)
  unfold walks
  apply dispatch_hit_all_M (i:=0) ?_ rfl own
  rw [desc_model,moveJob,rawMove,sndPair,fstPair,desc,node2M,headCons]

#print axioms entry_eq
#print axioms turn_eq
#print axioms bound_eq
#print axioms nat_ask
#print axioms set_ask
#print axioms move
end StockSponsor.PRA.Delayed.ReadDispatch
