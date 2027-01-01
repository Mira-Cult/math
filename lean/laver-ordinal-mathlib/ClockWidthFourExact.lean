import ClockGateRankBound
import ClockWideLower
set_option autoImplicit false
namespace NativeQuery.ClockEarlyOrdinal
open Aperture.Graded Aperture.Graded.RoleContext Aperture.Graded.RoleContext.PrivateFrames
open Aperture.Tree Ordinal NativeQuery.TreeOrdinalInterpretation NativeQuery.ClockFiniteLower
noncomputable section

theorem originalStepHasEarly (x : V) (k : List I) (o : I) (a : Nat) :
 ∃ b, step (clock 0 4) x k a o=Early.step (clock 0 4) x k b o := by
 cases o with
 | call f =>
   cases f <;> try exact ⟨a,rfl⟩
   exact ⟨0,rfl⟩
 | _ => exact ⟨a,rfl⟩

theorem originalFullLeEarly {s : S} (h : Acc (Edge (clock 0 4)) s)
 (hs : Early.Stops (clock 0 4) s) :
 stateRank 0 4 true s h≤eRank s := by
 induction h with
 | intro s h ih =>
   cases s with
   | blocked =>
     rw [eRankBlocked]
     rfl
   | run x k =>
     cases k with
     | nil =>
       rw [eRankDone]
       rfl
     | cons o k =>
       let h' : Acc (Edge (clock 0 4)) (.run x (o::k)) := .intro _ h
       change stateRank 0 4 true (.run x (o::k)) h'≤eRank (.run x (o::k))
       unfold stateRank
       rw [unfoldBranch]
       simp only [Bool.true_or,ite_true]
       change (⨆ a : Nat, stateRank 0 4 true (step (clock 0 4) x k a o) (h'.inv (.move x k o a))+1)≤eRank (.run x (o::k))
       rw [eRankNext hs]
       apply Ordinal.iSup_le
       intro a
       obtain ⟨b,e⟩:=originalStepHasEarly x k o a
       have hn:=stopNext hs b
       rw [←e] at hn
       have hi:=ih _ (.move x k o a) hn
       calc
         stateRank 0 4 true (step (clock 0 4) x k a o) (h'.inv (.move x k o a))+1 ≤ eRank (step (clock 0 4) x k a o)+1 :=
           add_le_add hi le_rfl
         _ = eRank (Early.step (clock 0 4) x k b o)+1 := by rw [e]
         _ ≤ ⨆ b : Nat, eRank (Early.step (clock 0 4) x k b o)+1 := Ordinal.le_iSup _ b

theorem widthFourFullUpper : rank (cap 0 4 true)≤omega0^omega0 :=
 (originalFullLeEarly (Aperture.Graded.accessible (clockStops 0 4)) (Early.clockStops 0 4)).trans earlyRootBound

theorem gradeZeroWidthFourExact (full : Bool) :
 rank (cap 0 4 full)=omega0^omega0 := by
 apply le_antisymm
 · cases full
   · exact (NativeQuery.ClockGatePaths.promptLeFull 0 4 start (Aperture.Graded.accessible (clockStops 0 4))).trans widthFourFullUpper
   · exact widthFourFullUpper
 · exact NativeQuery.ClockGatePaths.omegaPowOmega_le_cap 0 4 (by decide) full

#print axioms originalFullLeEarly
#print axioms widthFourFullUpper
#print axioms gradeZeroWidthFourExact
end
end NativeQuery.ClockEarlyOrdinal
