import StockSponsorPRADelayedExtDiagonalMoves
import SourceProofTransport.Sponsor.StockSponsorDescRec

/-! Shared literal scheduler equation for the existing DRec. Applies to
the actual clock budget and every arbitrary-model descriptor word, not
a representability transfer from host natural numbers. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.DRecWire
open Aperture.Bridge (PR)
open Aperture.Code (left)
open Aperture.PRA
open StockSponsor.Static (Rep Pack Branch Task readTag)
open StockSponsor.Static.Relate (D)
variable {M : Type} [Ops M] [Model M]

def tagPR : PR 1 := readTag (left (.proj 0))
def rankPR (J : Type) [Pack J] : PR 1 := (Rep.ofInput (id : D × J → D × J)).first.out.pr

def caseList {J B : Type} [Pack J] [Pack B] {f : D → J → B} (op : Static.DRec.Rules f) : List Branch :=
  [(Static.DRec.readCase op).box,(Static.DRec.selfCase op).box,(Static.DRec.termCase op).box,
    (Static.DRec.linkCase op).box,(Static.DRec.diagCase op).box,(Static.DRec.flipCase op).box,
    (Static.DRec.chainCase op).box]

def menu {J B : Type} [Pack J] [Pack B] {f : D → J → B} (op : Static.DRec.Rules f) : Branch :=
  Static.dispatch tagPR (caseList op)

theorem tagAt (w : M) : at1 tagPR w = Aperture.PRA.head (F w) := by
  unfold at1 tagPR readTag
  rw [headE,leftE,Equations.proj]
  rfl

theorem rankAt (J : Type) [Pack J] (w : M) : at1 (rankPR J) w = F w := by
  unfold rankPR
  rw [Rep_first_M,Rep_ofInput_M]

theorem runAt {J B : Type} [Pack J] [Pack B] {f : D → J → B} (op : Static.DRec.Rules f)
    (w : M) :
    at1 (Static.DRec.run op).out.pr w =
      closeVal (menu op).entry (menu op).turn (menu op).bound (rankPR J) w := by
  unfold menu tagPR caseList rankPR Static.DRec.run Static.combine
  exact close_eval _ _ _

theorem noCalls {J B : Type} [Pack J] [Pack B] {f : D → J → B} (op : Static.DRec.Rules f)
    (w y : M) {i : Nat} {b : Branch}
    (tag : Aperture.PRA.head (F w) = lit i) (sel : (caseList op)[i]? = some b)
    (loc : BranchAllM b w (fun _ => False) (fun _ _ => True) (fun z => z = y)) :
    at1 (Static.DRec.run op).out.pr w = y := by
  rw [runAt]
  have all : BranchAllM (menu op) w (fun _ => False) (fun _ _ => True) (fun z => z = y) := by
    unfold menu
    exact dispatch_hit_all_M (i := i) ((tagAt w).trans tag) sel loc
  obtain ⟨_,rfl,h⟩ := all.toLocalM id (fun _ _ => trivial)
  exact (clause_unfold_M (Nat.le_refl _) (h.weaken
    (fun _ _ hh => False.elim hh.1) (Nat.le_refl _))).2

#print axioms runAt
#print axioms noCalls
end StockSponsor.PRA.Delayed.DRecWire
