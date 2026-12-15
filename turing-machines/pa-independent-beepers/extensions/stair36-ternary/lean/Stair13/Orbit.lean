import Stair13.Scope
import TMLib.Generic.Observers

namespace Stair13
open TMLib.Generic
open Geometry (LR)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 0

def rightWord (t : Int → Fin 6) (h : Int) : Tri := ⟨t (h+1),t (h+2),t (h+3)⟩

abbrev SplitConfig := Config 7 6 Int

def Covered (c : SplitConfig) : Prop :=
  (∃ q, c.state = some q ∧
    rightWord c.tape c.head ∈ words q (c.tape c.head) (c.tape (c.head-1))) ∧
  ∀ j : Nat, rightWord c.tape (c.head + (j:Int) + 1) ∈ rightFactors

theorem coveredInitial : Covered split.initial := by
  constructor
  · exact ⟨0,rfl,windowBlank⟩
  · intro j
    exact factorBlank

private theorem leftTape {c : SplitConfig} {a : Arm 7 6 LR}
    (h : Int) (e : h = c.head) :
    rightWord (c.write a.write) (h-1) =
      ⟨a.write,(rightWord c.tape h).a,(rightWord c.tape h).b⟩ := by
  subst h
  simp [rightWord,Config.write,
    show c.head - 1 + 1 = c.head by omega,
    show c.head - 1 + 2 = c.head + 1 by omega,
    show c.head - 1 + 3 = c.head + 2 by omega,
    show c.head + 1 ≠ c.head by omega,
    show c.head + 2 ≠ c.head by omega]

private theorem rightTape {c : SplitConfig} {a : Arm 7 6 LR} {n : Int}
    (high : c.head ≤ n) :
    rightWord (c.write a.write) n = rightWord c.tape n := by
  simp only [rightWord, Config.write]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem coveredSourceStep (c : SplitConfig) (hc : Covered c) :
    Covered (split.step c).1 ∧
      (Stair28.TwoProtectorReturn.target.step (project c)) =
        (project (split.step c).1,(split.step c).2) := by
  obtain ⟨⟨q,hq,frame⟩,far⟩ := hc
  let h := c.head
  let r := rightWord c.tape h
  let l := c.tape (h-1)
  let b := c.tape h
  have f : r ∈ words q b l := frame
  obtain ⟨a,s,ea,es,ep,eok⟩ := splitAdmitted f
  have step : split.step c =
      (⟨some s, Geometry.line.move a.move h, c.write a.write⟩,.executed a.marked false) := by
    simp [split,Machine.step,hq,show splitTable q (c.tape c.head) = some a from ea,es,h]
  have proj := projectedArmExact ep
  constructor
  · rw [step]
    have spec := Bool.and_eq_true_iff.mp eok
    cases em : a.move with
    | left =>
      have L : (decide (r ∈ rightFactors) &&
          (List.finRange 6).all (fun f => decide (⟨a.write,r.a,r.b⟩ ∈ words s l f))) = true := by
        simpa only [shiftsOK,em,Bool.and_eq_true] using spec.2
      have dict : r ∈ rightFactors := of_decide_eq_true ((Bool.and_eq_true_iff.mp L).1)
      have nex (f : Fin 6) : ⟨a.write,r.a,r.b⟩ ∈ words s l f :=
        of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp L).2 f (List.mem_finRange f))
      change Covered (⟨some s,h-1,c.write a.write⟩ : SplitConfig)
      constructor
      · refine ⟨s,rfl,?_⟩
        show rightWord (c.write a.write) (h-1) ∈
          words s (c.write a.write (h-1)) (c.write a.write (h-1-1))
        rw [leftTape h rfl]
        have p : c.write a.write (h-1) = l := by
          simp [Config.write,l,show h-1 ≠ c.head by dsimp [h]; omega]
        have u : c.write a.write (h-1-1) = c.tape (h-1-1) := by
          simp [Config.write,show h-1-1 ≠ c.head by dsimp [h]; omega]
        rw [p,u]
        exact nex _
      · intro j
        show rightWord (c.write a.write) (h-1+(j:Int)+1) ∈ rightFactors
        rw [rightTape (show c.head ≤ h-1+(j:Int)+1 by dsimp [h]; omega)]
        cases j with
        | zero => simpa [r,h] using dict
        | succ k =>
          have t : h-1+((k+1:Nat):Int)+1 = c.head+(k:Int)+1 := by dsimp [h]; omega
          change rightWord c.tape (h-1+((k+1:Nat):Int)+1) ∈ rightFactors
          rw [t]; exact far k
    | right =>
      have R : rightFactors.all (fun w =>
          if w.a = r.b ∧ w.b = r.c then decide (w ∈ words s r.a a.write) else true) = true := by
        simpa only [shiftsOK,em,Bool.and_eq_true] using spec.2
      have here : rightWord c.tape (h+1) ∈ rightFactors := by simpa [h] using far 0
      have write : rightWord (c.write a.write) (h+1) = rightWord c.tape (h+1) :=
        rightTape (by dsimp [h]; omega)
      have b1 : (rightWord c.tape (h+1)).a = r.b := by
        simp [rightWord,r,show h+1+1=h+2 by omega]
      have b2 : (rightWord c.tape (h+1)).b = r.c := by
        simp [rightWord,r,show h+1+2=h+3 by omega]
      have near := List.all_eq_true.mp R _ here
      simp only [b1,b2,true_and] at near
      have ok : rightWord c.tape (h+1) ∈ words s r.a a.write := by
        apply of_decide_eq_true
        simpa [b1,b2] using near
      change Covered (⟨some s,h+1,c.write a.write⟩ : SplitConfig)
      constructor
      · refine ⟨s,rfl,?_⟩
        show rightWord (c.write a.write) (h+1) ∈
          words s (c.write a.write (h+1)) (c.write a.write (h+1-1))
        have p : c.write a.write (h+1) = r.a := by
          simp [Config.write,r,rightWord,show h+1 ≠ c.head by dsimp [h]; omega]
        have v : c.write a.write (h+1-1) = a.write := by
          simp [Config.write,show h+1-1=c.head by dsimp [h]; omega]
        rw [write,p,v]
        exact ok
      · intro j
        show rightWord (c.write a.write) (h+1+(j:Int)+1) ∈ rightFactors
        rw [rightTape (show c.head ≤ h+1+(j:Int)+1 by dsimp [h]; omega)]
        have a0 : h+1+(j:Int)+1 = c.head+((j+1:Nat):Int)+1 := by dsimp [h]; omega
        rw [a0];exact far (j+1)
  · rw [step]
    have ec : project c = ⟨some (projectRole q),c.head,c.tape⟩ := by simp [project,hq]
    rw [ec]
    have proj' : Stair28.TwoProtectorReturn.trans6 (projectRole q) (c.tape c.head) =
        some (projectArm a) := proj
    simp [Stair28.TwoProtectorReturn.target,Machine.step,proj',projectArm,es,project,h]
    rfl

theorem splitRunNext (n : Nat) :
    split.run (n+1) = (split.step (split.run n)).1 :=
  split.advance_succ_end n split.initial

theorem splitCovered (n : Nat) : Covered (split.run n) := by
  induction n with
  | zero => exact coveredInitial
  | succ n ih => rw [splitRunNext]; exact (coveredSourceStep _ ih).1

theorem stockRunNext (n : Nat) :
    Stair28.TwoProtectorReturn.target.run (n+1) =
      (Stair28.TwoProtectorReturn.target.step (Stair28.TwoProtectorReturn.target.run n)).1 :=
  Stair28.TwoProtectorReturn.target.advance_succ_end n Stair28.TwoProtectorReturn.target.initial

theorem splitRunExact (n : Nat) :
    project (split.run n) = Stair28.TwoProtectorReturn.target.run n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [splitRunNext,stockRunNext]
    have eq := (coveredSourceStep _ (splitCovered n)).2
    rw [ih] at eq
    exact (congrArg Prod.fst eq).symm

theorem splitTickExact (n : Nat) :
    (split.step (split.run n)).2 =
      (Stair28.TwoProtectorReturn.target.step (Stair28.TwoProtectorReturn.target.run n)).2 := by
  have eq := (coveredSourceStep _ (splitCovered n)).2
  rw [splitRunExact n] at eq
  exact (congrArg Prod.snd eq).symm

end Stair13
