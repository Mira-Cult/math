import Stair28.UnaryBattleTermination
import Stair28.SeededUnaryEntry

namespace Stair28.UnaryBattleTotal
open TMLib.Generic
open Stair28.UnaryBattleReturn Stair28.UnaryBattleRestart Stair28.UnaryBattleCut
open Stair28.UnaryBattleTermination

deriving instance DecidableEq for TMLib.Generic.Arm

abbrev Actual := SeededUnaryEntry.guard

theorem exact_chart : target = Actual := by
  have h : ∀ q r, trans6 q r = SeededUnaryEntry.guardTrans q r := by decide
  change target = SeededUnaryEntry.guard
  unfold target SeededUnaryEntry.guard
  rw [show trans6 = SeededUnaryEntry.guardTrans from funext (fun q => funext (h q))]

private theorem prepared_encoding (n : Nat) :
    SeededUnaryEntry.prepared n = encoding6 0 [n] := by
  change atR 0 0 [] (G::run X n++[P,P]) = _
  simp [encoding6,blocks,run_zero]

/-- Same literal ready seam from the encoded input in the changed chart.
Every tick in this prefix is a real unmarked nonhalting move. -/
private theorem positive_prepared (n : Nat) :
    Path6 (SeededUnaryEntry.prepared (n+1)) (off (n+4)) (SeededUnaryEntry.seamSucc n) := by
  have strip := strip6 0 0 n [P] []
  have back : Path6 (atR 5 (0+0+(n:Int)+3) (P::run O n++[E,B]) [P]) [false]
      (SeededUnaryEntry.seamSucc n) := by
    apply Path6.then_L (q:=5) (q':=0) (x:=P) (w:=P) rfl
    simp only [List.cons_append,atLR,show (0:Int)+0+n+3-1=(n:Int)+2 by omega]
    exact .done _
  have h := strip.append back
  have eq : off (0+n+3) ++ [false] = off (n+4) := by
    rw [show [false] = off 1 from rfl,off_sum]
    simp
  rw [eq] at h
  change Path6 (atR 0 0 [] (G::run X (n+1)++[P,P])) (off (n+4)) (SeededUnaryEntry.seamSucc n)
  simpa only [run_succ,run_zero,List.nil_append,List.cons_append] using h

/-- Every actual unary input reaches the sole moving H in the 6-state table. -/
theorem halts_on_every_unary_input (n : Nat) :
    ∃ t, (Actual.step (Actual.advance t (SeededUnaryEntry.inputAtGuard n))).2 =
      .executed false true := by
  cases n with
  | zero => exact ⟨1, SeededUnaryEntry.empty_moving_halt.1⟩
  | succ n =>
    obtain ⟨t, ht⟩ := halts_from_every_prepared_word 0 [n+1]
    rw [← prepared_encoding] at ht
    have hp := (positive_prepared n).exec
    have bound : n+4 ≤ t := by
      by_cases hb : n+4 ≤ t
      · exact hb
      · exfalso
        have lt0 : t < (off (n+4)).length := by rw [off_len]; omega
        have p := hp.2 t lt0
        rw [off_get _ _ lt0,ht] at p
        cases p
    have eqt : t = (n+4)+(t-(n+4)) := by omega
    have seam := hp.1
    rw [off_len] at seam
    rw [eqt,UnaryBattleTermination.advance_add,seam] at ht
    refine ⟨(n+4)+(t-(n+4)),?_⟩
    rw [←exact_chart,UnaryBattleTermination.advance_add,exact_chart,(SeededUnaryEntry.positive_guard n).exact.1]
    simpa only [exact_chart] using ht

theorem wrapper_halts_on_every_unary_input (n : Nat) :
    ∃ t, (SeededUnaryEntry.wrapper.step
      (SeededUnaryEntry.wrapper.advance t (SeededUnaryEntry.wrapperInput n))).2 =
      .executed false true := by
  obtain ⟨t,h⟩ := halts_on_every_unary_input n
  exact ⟨t+1,by rw [SeededUnaryEntry.wrapper_after_entry,SeededUnaryEntry.wrapper_guard_step,h]⟩

#print axioms Stair28.UnaryBattleTotal.halts_on_every_unary_input
#print axioms Stair28.UnaryBattleTotal.wrapper_halts_on_every_unary_input
end Stair28.UnaryBattleTotal
