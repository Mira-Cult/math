import StockSponsorPRAFromTree
import StockSponsorGuardQuote

/-! Numerical two-step peel of the *actual* Stock variable quotation.
Only the two historical constructor arms are used. Neither arm recursively
runs a child; the removed proof term remains the exact fourth field. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace StockSponsor.PRA.Delayed.PortPeel
open Aperture.PRA
open Aperture.Bridge (PR)
open Aperture.Code (left)
open StockSponsor.Static (Rep Branch combine readTag dispatch)
open StockSponsor.Static.Port (peelRules)
open RichGentzen (Tree E)
variable {M : Type} [Ops M] [Model M]

def choices : List Branch :=
  [(Static.TreeRec.botCase peelRules).box, (Static.TreeRec.clashCase peelRules).box,
   (Static.TreeRec.clashECase peelRules).box, (Static.TreeRec.impossibleCase peelRules).box,
   (Static.TreeRec.notTCase peelRules).box, (Static.TreeRec.notFCase peelRules).box,
   (Static.TreeRec.andTCase peelRules).box, (Static.TreeRec.andFCase peelRules).box,
   (Static.TreeRec.allTCase peelRules).box, (Static.TreeRec.freshCase peelRules).box,
   (Static.TreeRec.betaTCase peelRules).box, (Static.TreeRec.betaFCase peelRules).box]

def branch : Branch := dispatch (readTag (left (.proj 0))) choices
def rank : PR 1 := (Rep.ofInput (id : Tree × Nat → Tree × Nat)).first.out.pr
def code : PR 1 := (Static.TreeRec.run peelRules).out.pr
def peel (a : M) : M := at1 code (pairN a Z)

theorem eval_code (x : M) :
    at1 code x = closeVal branch.entry branch.turn branch.bound rank x := by
  unfold code branch choices rank Static.TreeRec.run combine
  exact close_eval _ _ x

theorem tag (a j : M) :
    at1 (readTag (left (.proj 0))) (pairN a j) = Aperture.PRA.head a := by
  unfold at1 readTag
  have hp0 : push (pairN a j) Fin.elim0 0 = pairN a j := rfl
  rw [headE,leftE,Equations.proj,hp0,fstPair]

theorem pure_finish (t r : M)
    (h : BranchAllM branch (pairN t Z) (fun _ => False) (fun _ _ => True) (fun q => q = r)) :
    peel t = r := by
  unfold peel
  rw [eval_code]
  obtain ⟨out,rfl,hM⟩ := h.toLocalM (fun _ => Z) (fun _ h => False.elim h)
  exact (clause_unfold_M (Nat.le_refl _)
    (hM.weaken (fun _ _ h => False.elim h.1) (Nat.le_refl _))).2

theorem fresh (s a n p : M) :
    peel (trFreshM s a n p) = pairN p (plugM (ePM s n) Z a) := by
  apply pure_finish
  unfold branch choices
  refine dispatch_hit_all_M (i:=9) ((tag _ _).trans (by rw [trFreshM,node4M,headCons])) rfl ?_
  refine pure_all_M ?_
  dsimp only [Static.Task.box, Static.Clause.box, Rep.finish, Rep.into, Static.Calc.pure,
    id_eq, Static.TreeRec.freshCase, peelRules]
  rw [Rep_pair_M, Rep_E_plug_M, Rep_E_p_M, Rep_K_M, lit_zero]
  simp only [Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair, trFreshM,
    fieldM_node4_1, fieldM_node4_2, fieldM_node4_3, fieldM_node4_4]

theorem allT (s a u p : M) :
    peel (trAllTM s a u p) = pairN p eBotM := by
  apply pure_finish
  unfold branch choices
  refine dispatch_hit_all_M (i:=8) ((tag _ _).trans (by rw [trAllTM,node4M,headCons])) rfl ?_
  refine pure_all_M ?_
  dsimp only [Static.Task.box, Static.Clause.box, Rep.finish, Rep.into, Static.Calc.pure,
    id_eq, Static.TreeRec.allTCase, peelRules]
  rw [Rep_pair_M, Rep_E_bot_M]
  simp only [Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair, trAllTM, fieldM_node4_4]

theorem from_rep {X : Type} {u : X → Nat} {p : X → Tree} (h : Rep u p) (x : M) :
    at1 (h.Port_peel).out.pr x = peel (at1 h.out.pr x) := by
  unfold Rep.Port_peel Static.TreeRec.applyAt peel code
  rw [Rep_ofCode_M, Rep_pair_M, Rep_K_M, lit_zero]

theorem two (s a n w p : M) :
    let t := trFreshM s a n (trAllTM s a w p)
    Aperture.PRA.F (peel (Aperture.PRA.F (peel t))) = p ∧
      G (peel t) = plugM (ePM s n) Z a := by
  dsimp only
  simp only [fresh, fstPair, allT, sndPair, and_self]

#print axioms fresh
#print axioms allT
#print axioms from_rep
#print axioms two
end StockSponsor.PRA.Delayed.PortPeel
