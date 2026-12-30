import StockSponsorPRADelayedNumberGroundLocal

/-! Actual old Number RunZero. The final saved context is projected
from the same retained request, never reconstructed from the callback. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace StockSponsor.PRA.Delayed.NumberLocal
open Aperture.PRA
open StockSponsor.Static (Rep Task Clause code)
open StockSponsor.Static.Numerals (runZeroCase runZeroIn lower Gauge Job Term rel make)
open RichGentzen (Br)
variable {M : Type} [Ops M] [Model M]

private def rzData : Rep (fun x : Gauge × Br => code (runZeroIn x))
    (fun x => (Term.zero,x.1,x.2)) :=
  Rep.answer (fun _ => 2) _

private def zeroCore : Task (fun x : Gauge × Br => code (runZeroIn x))
    (fun x => rel (runZeroIn x)) (fun x => make (Job.start x.1 x.2)) :=
  lower runZeroIn _ (rzData.second.first.Job_start rzData.second.second)
    (by intro x; simp only [runZeroIn,Static.Numerals.weight,Static.Numerals.size]; omega)

theorem zero_box : runZeroCase.box = zeroCore.box := by
  unfold runZeroCase zeroCore rzData
  dsimp only
  exact box_cast rfl rfl (by funext x; simp only [runZeroIn,make]) _ _

theorem run_zero (p C : M) (Pre : M → Prop) (Post : M → M → Prop) (Out : M → Prop)
    (demand : Pre (start p C))
    (resume : ∀ a, Post (start p C) a → Out a) :
    BranchAllM runZeroCase.box (run zeroTerm p C) Pre Post Out := by
  have rz : at1 rzData.second.out.pr (run zeroTerm p C) = pairN p C := by
    rw [Rep_second_M,rzData,Rep_answer_M,run,sndPair,sndPair]
  have rzEnd : at1 rzData.second.second.out.pr (run zeroTerm p C) = C := by
    rw [Rep_second_M,rz,sndPair]
  rw [zero_box]
  dsimp only [zeroCore,BranchAllM,Task.box,Clause.box,lower,Task.call,Rep.here]
  refine invoke_all_M ?_ ?_
  · simpa only [Rep.Job_start,Calc_zip_M,Rep_pair_M,Calc_K_M,lit_zero,
      Rep_first_M,rzEnd,rz,start,sndPair,fstPair] using demand
  · intro a ha
    apply resume
    simpa only [Rep.Job_start,Calc_zip_M,Rep_pair_M,Calc_K_M,lit_zero,
      Rep_first_M,rzEnd,rz,start,sndPair,fstPair] using ha

#print axioms zero_box
#print axioms run_zero
end StockSponsor.PRA.Delayed.NumberLocal
