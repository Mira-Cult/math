import ClockGateAccumulate
import Mathlib.SetTheory.Ordinal.Exponential
set_option autoImplicit false
namespace NativeQuery.ClockGatePaths
open Aperture.Graded Aperture.Tree Ordinal
open NativeQuery.ClockFiniteLower NativeQuery.TreeOrdinalInterpretation
noncomputable section

theorem gateObsStep (g t p : Nat) (l : List V) :
    step (clock g (t+4)) (gateBox (t+4) p l) [] 0 .observe =
      .run (gateBox (t+4) p l) [.ask (gateF (t+4) p l)] := by
  rw [obsStep,atomGate]
  rfl

theorem gateReplyBound (g t p n : Nat) (l : List V) (y : V)
    (h : ObsAcc g (t+4) (gateBox (t+4) p l))
    (path : Path g (t+4) (step (clock g (t+4)) (gateBox (t+4) p l) [] n
        (.ask (gateF (t+4) p l))) (.run y [.observe])) :
    ∃ hy : ObsAcc g (t+4) y,
      ObsRank g (t+4) y hy + 1 ≤ ObsRank g (t+4) (gateBox (t+4) p l) h := by
  let x := gateBox (t+4) p l
  let f := gateF (t+4) p l
  let ha : Acc (Edge (clock g (t+4))) (.run x [.ask f]) :=
    gateObsStep g t p l ▸ h.inv (.move x [] .observe 0)
  let hc := ha.inv (.move x [] (.ask f) n)
  let hy := path.accessible hc
  refine ⟨hy, ?_⟩
  have h₁ := path.rank_le hc false
  have h₂ := promptStep g (t+4) false x [] (.ask f) n ha rfl
  have h₃ : stateRank g (t+4) false (.run x [.ask f]) ha = ObsRank g (t+4) x h := by
    unfold ObsRank stateRank
    rw [unfoldBranch _ _ _ _ h]
    change stateRank g (t+4) false _ ha =
      stateRank g (t+4) false _ (h.inv (.move x [] .observe 0))
    exact stateRankCongr g (t+4) false _ _ (gateObsStep g t p l).symm _ _
  exact (add_le_add h₁ (le_refl _)).trans (h₂.trans_eq h₃)

theorem gateBase (g t p : Nat) (a : V) (l : List V)
    (h : ObsAcc g (t+4) (gateBox (t+4) p (a::l))) :
    ∃ ha : ObsAcc g (t+4) a,
     ObsRank g (t+4) a ha + 1 ≤ ObsRank g (t+4) (gateBox (t+4) p (a::l)) h := by
  have path := (gateEnterTail g t p 0 (a::l) (gateBox (t+4) p (a::l)) []).trans
    (gateBasePick g t p 0 _ a l [.observe])
  obtain ⟨hy,hr⟩ := gateReplyBound g t p 0 (a::l) (gateReturns t a) h path
  let ha := obsAccEq g (t+4) _ _ (gateReturnsAtom t a) hy
  refine ⟨ha,?_⟩
  rw [←obsRankEq g (t+4) _ _ (gateReturnsAtom t a) hy ha]
  exact hr

theorem accumStepAcc (g t p n : Nat) (l : List V) (y : V)
    (h : ObsAcc g (t+4) (accumStep t p n l y)) : ObsAcc g (t+4) y := by
  let hG := obsAccEq g (t+4) _ _ (atomAccum t p n l y) h
  obtain ⟨ha,_⟩ := gateBase g t p (args (stepGuardList t) y) (replyBox t n::l) hG
  exact obsAccEq g (t+4) _ _ (atomArgs _ _) ha

theorem accumAcc (g t p n m : Nat) (l : List V) (y : V)
    (h : ObsAcc g (t+4) (accumulate t p n l m y)) : ObsAcc g (t+4) y := by
  induction m generalizing y with
  | zero => exact h
  | succ m ih =>
    exact accumStepAcc g t p n l y (ih _ h)

theorem accumLower (g t p n m : Nat) (l : List V) (y : V) (β : Ordinal.{0})
    (stepBound : ∀ z (hz : ObsAcc g (t+4) z) (hs : ObsAcc g (t+4) (accumStep t p n l z)),
      ObsRank g (t+4) z hz + β ≤ ObsRank g (t+4) (accumStep t p n l z) hs)
    (hy : ObsAcc g (t+4) y)
    (hm : ObsAcc g (t+4) (accumulate t p n l m y)) :
      ObsRank g (t+4) y hy + β * (m : Ordinal.{0}) ≤
      ObsRank g (t+4) (accumulate t p n l m y) hm := by
  induction m generalizing y with
  | zero => simp [accumulate]
  | succ m ih =>
    have hs := accumAcc g t p n m l (accumStep t p n l y) hm
    have h₁ := stepBound y hy hs
    have h₂ := ih _ hs hm
    have he : ((m+1 : Nat) : Ordinal.{0}) = 1 + (m : Ordinal.{0}) := by
      exact_mod_cast Nat.add_comm m 1
    rw [he,mul_add,mul_one,←add_assoc]
    exact (add_le_add h₁ (le_refl _)).trans h₂

-- The literal body with allowance p+5 runs exactly n accumulator steps.
def loopResult (t p n : Nat) (a : V) (l : List V) : V :=
  gateReturns t (afterReturns (iterGuardList t)
    (accumulate t p n (a::l) n (args (iterGuardList t) a)))

theorem loopResultAtom (t p n : Nat) (a : V) (l : List V) :
    atom (loopResult t p n a l) =
      atom (accumulate t p n (a::l) n (args (iterGuardList t) a)) := by
  unfold loopResult
  rw [gateReturnsAtom,atomAfterReturns]

theorem gateLoopPath (g t p n : Nat) (a : V) (l : List V)
    (b : Nat) (hb : (a::l)[b]? = some (basal (t+4))) :
    Path g (t+4) (step (clock g (t+4)) (gateBox (t+4) (p+5) (a::l)) [] n
       (.ask (gateF (t+4) (p+5) (a::l)))) (.run (loopResult t p n a l) [.observe]) := by
  refine (gateEnterTail g t (p+5) n (a::l) _ []).trans ?_
  refine (loopSetup g t p n _ a l _).trans ?_
  refine (loopRun g t p n n (a::l) _ _ b hb).trans ?_
  refine (guardReturn g (t+4) (iterGuardList t) _ _).trans ?_
  exact finishGate g t _ [.observe]

theorem gateLower (g t j p : Nat) (a : V) (l : List V)
    (b : Nat) (hb : (a::l)[b]? = some (basal (t+4))) (hp : 5*j≤p)
    (ha : ObsAcc g (t+4) a) (h : ObsAcc g (t+4) (gateBox (t+4) p (a::l))) :
    ObsRank g (t+4) a ha + Ordinal.omega0 ^ (j : Ordinal.{0}) ≤
      ObsRank g (t+4) (gateBox (t+4) p (a::l)) h := by
  induction j generalizing p a l b with
  | zero =>
    obtain ⟨_,hr⟩ := gateBase g t p a l h
    simpa using hr
  | succ j ih =>
    have h5 : 5≤p := by omega
    obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le h5
    rw [Nat.add_comm] at hq
    subst p
    have hq' : 5*j≤q := by omega
    rw [Nat.cast_succ,Ordinal.opow_add_one,←Ordinal.iSup_mul_natCast,Ordinal.add_iSup]
    apply Ordinal.iSup_le
    intro n
    let y := args (iterGuardList t) a
    let L := a::l
    let z := accumulate t q n L n y
    obtain ⟨hz,hr⟩ := gateReplyBound g t (q+5) n L (loopResult t q n a l) h
      (gateLoopPath g t q n a l b hb)
    let hZ : ObsAcc g (t+4) z := obsAccEq g (t+4) _ _ (loopResultAtom t q n a l) hz
    let hY : ObsAcc g (t+4) y := obsAccEq g (t+4) _ _ (atomArgs _ _).symm ha
    have hstep : ∀ w (hw : ObsAcc g (t+4) w) (hs : ObsAcc g (t+4) (accumStep t q n L w)),
        ObsRank g (t+4) w hw + Ordinal.omega0 ^ (j : Ordinal.{0}) ≤
        ObsRank g (t+4) (accumStep t q n L w) hs := by
      intro w hw hs
      let w' := args (stepGuardList t) w
      let L' := replyBox t n::L
      let hW : ObsAcc g (t+4) w' := obsAccEq g (t+4) _ _ (atomArgs _ _).symm hw
      let hG : ObsAcc g (t+4) (gateBox (t+4) q (w'::L')) :=
        obsAccEq g (t+4) _ _ (atomAccum t q n L w) hs
      have hget : (w'::L')[b+2]? = some (basal (t+4)) := hb
      have h₁ := ih q w' L' (b+2) hget hq' hW hG
      rw [obsRankEq g (t+4) _ _ (atomArgs _ _) hW hw,
        ←obsRankEq g (t+4) _ _ (atomAccum t q n L w) hs hG] at h₁
      exact h₁
    have hA := accumLower g t q n n L y (Ordinal.omega0 ^ (j : Ordinal.{0})) hstep hY hZ
    rw [obsRankEq g (t+4) _ _ (atomArgs _ _) hY ha,
      ←obsRankEq g (t+4) _ _ (loopResultAtom t q n a l) hz hZ] at hA
    exact hA.trans (le_self_add.trans hr)

#print axioms gateReplyBound
#print axioms accumLower
#print axioms gateLoopPath
#print axioms gateLower
end
end NativeQuery.ClockGatePaths
