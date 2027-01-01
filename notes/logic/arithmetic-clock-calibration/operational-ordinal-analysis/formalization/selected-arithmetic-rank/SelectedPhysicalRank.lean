import ArithmeticBounds
import FanDilate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace SelectedArithmetic
open Aperture Aperture.Tree Ground.Rank NativeQuery.TreeOrdinalInterpretation Ordinal
open scoped Ordinal

theorem waitRank (n:Nat)(t:Tree):rank (wait n t)=rank t+(n:Ordinal.{0}):=by
 induction n with
 | zero=>simp [wait]
 | succ n ih=>
   simp only [wait,rank,ih,Nat.cast_succ,add_assoc]
   exact le_antisymm (Ordinal.iSup_le (fun _=>le_rfl)) (Ordinal.le_iSup _ 0)

theorem dilationBound (t:Tree):rank (dilate t)≤ω*rank t:=by
 induction t with
 | leaf=>simp [dilate,rank]
 | node f ih=>
   change (⨆ n,rank (wait (Ground.high n) (dilate (f (Ground.low n))))+1)≤ω*(⨆ n,rank (f n)+1)
   apply Ordinal.iSup_le
   intro n
   rw [waitRank]
   calc
     rank (dilate (f (Ground.low n)))+(Ground.high n:Ordinal.{0})+1
       ≤ (ω*rank (f (Ground.low n)))+((Ground.high n:Ordinal.{0})+1) := by rw [←add_assoc]; gcongr; exact ih _
     _ ≤ (ω*rank (f (Ground.low n)))+ω := by gcongr; exact (natCast_lt_omega0 (Ground.high n+1)).le
     _ = ω*(rank (f (Ground.low n))+1) := by rw [mul_add,mul_one]
     _ ≤ ω*(⨆ n,rank (f n)+1) := by gcongr; exact Ordinal.le_iSup _ _

theorem epsilonMul : IsPrincipal (·*·) (ε₀:Ordinal.{0}):=by
 have eq:ω^ω^(ε₀:Ordinal.{0})=ε₀:=by rw [omega0_opow_epsilon,omega0_opow_epsilon]
 exact eq ▸ isPrincipal_mul_omega0_opow_opow ε₀

theorem selectedRankBound {Q P:Tree}(h:rank Q<ε₀)(le:Q≼P)(paid:∃ j,P≼wait j (dilate Q)):
 rank Q≤rank P ∧ rank P<ε₀:=by
 refine ⟨mono le,?_⟩
 obtain ⟨j,hj⟩:=paid
 apply (mono hj).trans_lt
 rw [waitRank]
 apply epsilonLimit.add
 · exact (dilationBound Q).trans_lt (epsilonMul (omega0_lt_epsilon 0) h)
 · exact (natCast_lt_omega0 _).trans (omega0_lt_epsilon 0)

#print axioms selectedRankBound
end SelectedArithmetic
