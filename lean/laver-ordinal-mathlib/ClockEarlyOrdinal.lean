import GradedClocks.Internal.ClockLocalStage
import ClockFiniteLower
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace NativeQuery.ClockEarlyOrdinal
open Aperture.Graded Aperture.Graded.RoleContext Aperture.Graded.RoleContext.PrivateFrames
open Aperture.Tree NativeQuery.TreeOrdinalInterpretation Ordinal
noncomputable section
abbrev S := State Nat Nat

inductive EEdge : S → S → Prop where
 | move (x : V) (k : List I) (o : I) (a : Nat) :
    EEdge (Early.step (clock 0 4) x k a o) (.run x (o::k))

theorem accessible {s : S} (h : Early.Stops (clock 0 4) s) : Acc EEdge s := by
 induction h with
 | next _ ih => constructor; intro _ e; cases e with | move _ _ _ a => exact ih a
 | _ => constructor; intro _ e; cases e

def eTree (s : S) (h : Acc EEdge s) : Aperture.Tree Nat :=
 Acc.rec (motive := fun _ _ => Aperture.Tree Nat) (fun s _ recs=> match s with
 | .blocked | .run _ [] => .leaf
 | .run x (o::k) => .node fun a=>recs _ (.move x k o a)) h

theorem eTreeNext (x : V) (k : List I) (o : I) (h : Acc EEdge (.run x (o::k))) :
 eTree _ h=.node (fun a=>eTree _ (h.inv (.move x k o a))) := by
 cases h
 rfl

open Classical in
def eRank (s : S) : Ordinal.{0} :=
 if h : Early.Stops (clock 0 4) s then rank (eTree s (accessible h)) else 0

def gateRank (f : V) : Ordinal.{0} := eRank (FiniteHeight.askScene f)

theorem eRankBlocked : eRank .blocked=0 := by
 unfold eRank
 rw [dite_eq_left Early.Stops.blocked]
 generalize accessible (Early.Stops.blocked (R:=clock 0 4))=h
 cases h
 rfl

theorem eRankDone (x : V) : eRank (.run x [])=0 := by
 unfold eRank
 rw [dite_eq_left (Early.Stops.done x)]
 generalize accessible (Early.Stops.done (R:=clock 0 4) x)=h
 cases h
 rfl

theorem stopNext {x : V} {k : List I} {o : I} (h : Early.Stops (clock 0 4) (.run x (o::k))) (a : Nat) :
 Early.Stops (clock 0 4) (Early.step (clock 0 4) x k a o) := by
 cases h with
 | next hs => exact hs a

theorem eRankNext {x : V} {k : List I} {o : I} (h : Early.Stops (clock 0 4) (.run x (o::k))) :
 eRank (.run x (o::k))=⨆ a : Nat, eRank (Early.step (clock 0 4) x k a o)+1 := by
 unfold eRank
 rw [dite_eq_left h,eTreeNext]
 change (⨆ a : Nat, rank (eTree _ ((accessible h).inv (.move x k o a)))+1) = _
 congr 1
 funext a
 rw [dite_eq_left (stopNext h a)]

theorem askRankEq (x f : V) (h : Early.Stops (clock 0 4) (.run x [.ask f])) :
 eRank (.run x [.ask f])=gateRank f := by
 have hs : Early.Stops (clock 0 4) (FiniteHeight.askScene f) := .next fun a=>stopNext h a
 unfold gateRank FiniteHeight.askScene at *
 rw [eRankNext h,eRankNext hs]
 rfl

theorem observeRank {x : V} {b : Ordinal.{0}}
 (hx : Stock (fun f=>gateRank f≤b) x)
 (h : Early.Stops (clock 0 4) (.run x [.observe])) :
 eRank (.run x [.observe])≤b+1 := by
 rw [eRankNext h]
 apply Ordinal.iSup_le
 intro a
 have hs:=stopNext h a
 simp only [Early.step,step,clock] at hs ⊢
 split
 · rw [eRankDone]; exact add_le_add zero_le le_rfl
 · rename_i f e
   have hstock := stockAtom (show Stock (fun f=>gateRank f≤b) (wrap 4 x) from hx) e
   rw [e] at hs
   rw [askRankEq x f hs]
   exact add_le_add hstock.1 le_rfl
 · rw [eRankBlocked]; exact add_le_add zero_le le_rfl

#print axioms eRankNext
#print axioms observeRank
end
end NativeQuery.ClockEarlyOrdinal
