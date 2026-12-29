import OperationalCommon.WOFrame.StockSponsorLiveWOFrame
import OperationalCommon.WOZipper.StockSponsorLiveWOZipper


/-!
**Search terms** · simultaneous visible and full execution graph, exact raw
instructions, committed terminal on arrival, tree uniqueness. Repeated
identical private successors enumerate a single deterministic move.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source
open Aperture.Graded
open Aperture.Graded.Realize (Shows)
open Aperture.KB (Word)
open StockSponsor.Graph (follow Legal)
open StockSponsor.Graph.Numeric (yes)
open Aperture.Graded.Wide (literal literalOrder)

namespace Machine

variable {k g d K : Nat} {i : Target.Input k} {b : Graded.Raw.Body g d}

variable {x y : Frame g d} {t u : Tree Nat}

def quiet (b : Graded.Raw.Body g d) (v : Graded.Raw.Value g d)
    (l : List (Graded.Raw.Instr g d)) (op : Graded.Raw.Instr g d)
    (c : Cursor) (w : Word) : Frame g d :=
  ⟨Graded.step (Graded.Raw.rules b) v l 0 op,c,w ++ [Graded.Raw.privateDigit b op]⟩

def child (b : Graded.Raw.Body g d) (v : Graded.Raw.Value g d)
    (l : List (Graded.Raw.Instr g d)) (f : Graded.Raw.Value g d)
    (c : Cursor) (w : Word) (n : Nat) : Frame g d :=
  ⟨Graded.step (Graded.Raw.rules b) v l n (.ask f),c.read n,w ++ [n]⟩

inductive Driven (i : Target.Input k) (b : Graded.Raw.Body g d) :
    Frame g d → Tree Nat → Tree Nat → Prop where
  | done {v w n a z} : Closing i n a z →
      Driven i b ⟨.run v [],.edge n a z,w⟩ .leaf .leaf
  | privateStep {v l op c w a z} : Graded.Raw.visible op = false →
      Driven i b (quiet b v l op c w) a z →
      Driven i b ⟨.run v (op::l),c,w⟩ a (.node (fun _ => z))
  | ask {v l f c w a z} : Cursor.Issue i c →
      (∀ n, Driven i b (child b v l f c w n) (a n) (z n)) →
      Driven i b ⟨.run v (.ask f::l),c,w⟩ (.node a) (.node z)

theorem Driven.edits (h : Driven i b x t u) : Edits i x.cursor t := by
  induction h with
  | done a => exact .retire a
  | privateStep _ _ ih => exact ih
  | ask a _ ih => exact .renew a ih

theorem Driven.less (h : Driven i b x t u) : t ≼ u := by
  induction h with
  | done => trivial
  | @privateStep _ _ _ _ _ _ z _ _ ih => exact Tree.trans ih (Tree.child (fun _ : Nat => z) 0)
  | ask _ _ ih => exact fun n => ⟨n,ih n⟩

theorem sync {s : Graded.Raw.Config g d} {c : Cursor} (w : Word)
    (h : Shows b s t) (e : Edits i c t)
    (a : Acc (Graded.Edge (Graded.Raw.rules b)) s) :
    Driven i b ⟨s,c,w⟩ t (Graded.branch (fun _ => true) s a) := by
  induction h generalizing c w with
  | done =>
    cases a
    obtain ⟨n,x,y,rfl,bad⟩ := e.done
    exact .done bad
  | @privateStep v l op t p _ ih =>
    rw [Graded.unfoldBranch]
    let z := Graded.branch (fun _ => true) _ (a.inv (.move v l op 0))
    have same (n : Nat) :
        Graded.branch (fun _ => true) _ (a.inv (.move v l op n)) = z := by
      generalize (a.inv (.move v l op n)) = q
      revert q
      rw [Graded.Realize.silentStep v op l n p]
      exact fun _ => rfl
    change Driven i b _ _ (.node (fun n => Graded.branch _ _ (a.inv (.move v l op n))))
    rw [funext same]
    exact .privateStep p (ih _ e _)
  | @ask v l f a _ ih =>
    rw [Graded.unfoldBranch]
    exact .ask e.split.1 fun n => ih n _ (e.split.2 n) _

theorem driven (h : 2 ≤ k) (i : Target.Input k) :
    Driven i (body i) (initial (grade i) (width i)) (Target.tree i false) (Target.tree i true) :=
  sync [] (exposes i) (actual h i)
    (Graded.accessible (Graded.Raw.rawStops (Target.program i) (Target.fits i)))

/-- An independent definition of all physical successors of the
installed driver, using exactly the external transition function. -/
inductive Full (b : Graded.Raw.Body g d) : Frame g d → Tree Nat → Prop where
  | halt {a} : (∀ n, tick b a n = none) → Full b a .leaf
  | next {a f} (z : Nat → Frame g d) : (∀ n, tick b a n = some (z n)) →
      (∀ n, Full b (z n) (f n)) → Full b a (.node f)

theorem Driven.full (h : Driven i b x t u) : Full b x u := by
  induction h with
  | done _ => exact .halt (fun _ => rfl)
  | @privateStep v l op c w _ _ p _ ih =>
    exact .next (fun _ => quiet b v l op c w)
      (fun _ => by simp only [tick,p,Bool.false_eq_true,↓reduceIte,quiet]) (fun _ => ih)
  | @ask v l f c w _ _ _ _ ih => exact .next (child b v l f c w) (fun _ => rfl) ih

theorem Full.unique (h : Full b x t) (q : Full b x u) : t = u := by
  induction h generalizing u with
  | halt a =>
    cases q with
    | halt => rfl
    | next _ v _ => cases (a 0).symm.trans (v 0)
  | next z a _ ih =>
    cases q with
    | halt stop => cases (stop 0).symm.trans (a 0)
    | next y v r =>
      congr 1
      funext n
      have j := Option.some.inj ((a n).symm.trans (v n))
      exact ih n (j.symm ▸ r n)

end Machine

end StockSponsor.Live.WOEditor
