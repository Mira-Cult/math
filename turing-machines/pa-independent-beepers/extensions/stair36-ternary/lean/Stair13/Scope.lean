import Stair13.ScopeData

namespace Stair13
open TMLib.Generic
open Geometry (LR)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 0

def armKey {n : Nat} (a : Arm n 6 LR) : Fin 6 × LR × Option (Fin n) × Bool :=
  (a.write,a.move,a.next,a.marked)

def projectedArmOK (q : Fin 7) (b : Fin 6) (a : Arm 7 6 LR) : Bool :=
  decide ((Stair28.TwoProtectorReturn.trans6 (projectRole q) b).map armKey =
    some (armKey (projectArm a)))

def shiftsOK (a : Arm 7 6 LR) (s : Fin 7) (l : Fin 6) (r : Tri) : Bool :=
  (decide (leftBookSide s = decide (a.move = .left))) &&
  match a.move with
  | .left =>
    decide (r ∈ rightFactors) &&
    (List.finRange 6).all fun f => decide (⟨a.write,r.a,r.b⟩ ∈ words s l f)
  | .right =>
    rightFactors.all fun w =>
      if w.a = r.b ∧ w.b = r.c then decide (w ∈ words s r.a a.write) else true

def checkWindow (q : Fin 7) (b l : Fin 6) (r : Tri) : Bool :=
  match splitTable q b with
  | none => false
  | some a =>
    match a.next with
    | none => false
    | some s => projectedArmOK q b a && shiftsOK a s l r

def checkRole (q : Fin 7) : Bool :=
  (List.finRange 6).all fun b => (List.finRange 6).all fun l =>
    (words q b l).all fun r => checkWindow q b l r

theorem roleChecks : ∀ q : Fin 7, checkRole q = true := by decide

theorem factorBlank : blankTri ∈ rightFactors := by decide
theorem windowBlank : blankTri ∈ words 0 0 0 := by decide

theorem windowOK {q : Fin 7} {b l : Fin 6} {r : Tri} (hr : r ∈ words q b l) :
    checkWindow q b l r = true := by
  have a := List.all_eq_true.mp (roleChecks q) b (List.mem_finRange b)
  have z := List.all_eq_true.mp a l (List.mem_finRange l)
  exact List.all_eq_true.mp z r hr

theorem splitAdmitted {q : Fin 7} {b l : Fin 6} {r : Tri} (hr : r ∈ words q b l) :
    ∃ a s, splitTable q b = some a ∧ a.next = some s ∧
    projectedArmOK q b a = true ∧ shiftsOK a s l r = true := by
  have w := windowOK hr
  cases e : splitTable q b with
  | none => simp [checkWindow,e] at w
  | some a =>
    cases f : a.next with
    | none => simp [checkWindow,e,f] at w
    | some s =>
      simp only [checkWindow,e,f,Bool.and_eq_true] at w
      exact ⟨a,s,rfl,f,w.1,w.2⟩

theorem projectedArmExact {q : Fin 7} {b : Fin 6} {a : Arm 7 6 LR}
    (ok : projectedArmOK q b a = true) :
    Stair28.TwoProtectorReturn.trans6 (projectRole q) b = some (projectArm a) := by
  have h := of_decide_eq_true ok
  cases e : Stair28.TwoProtectorReturn.trans6 (projectRole q) b with
  | none => rw [e] at h; contradiction
  | some g =>
    rw [e] at h
    change some (armKey g) = some (armKey (projectArm a)) at h
    have c := Option.some.inj h
    congr 1
    cases g
    cases a
    simpa [armKey,projectArm] using c

end Stair13
