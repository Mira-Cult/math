import Stair28.TwoProtectorReturn
namespace Stair13
open TMLib.Generic
open Geometry (LR)
set_option autoImplicit false

/-! Literal blank machine, textual SHA-256
c9df397656c6d039e845a7dc8735679b048ab2da8c00f017cbef7785e59aa224. -/
def nativeTable (q : Fin 13) (b : Fin 3) : Option (Arm 13 3 LR) :=
  match q.val, b.val with
  | 0, 0 => some ⟨0, .left, some 8, false⟩
  | 0, 1 => some ⟨1, .left, some 9, false⟩
  | 1, 0 => some ⟨2, .left, some 6, true⟩
  | 1, 1 => some ⟨2, .right, some 3, false⟩
  | 1, 2 => some ⟨2, .right, some 7, false⟩
  | 2, 0 => some ⟨0, .right, some 5, false⟩
  | 2, 1 => some ⟨1, .right, some 11, false⟩
  | 2, 2 => some ⟨1, .right, some 2, false⟩
  | 3, 0 => some ⟨2, .left, some 9, false⟩
  | 3, 1 => some ⟨2, .left, some 3, false⟩
  | 3, 2 => some ⟨1, .right, some 5, false⟩
  | 4, 0 => some ⟨2, .left, some 12, false⟩
  | 4, 1 => some ⟨2, .left, some 8, false⟩
  | 4, 2 => some ⟨2, .left, some 8, false⟩
  | 5, 0 => some ⟨0, .left, some 7, false⟩
  | 5, 1 => some ⟨1, .right, some 6, false⟩
  | 5, 2 => some ⟨1, .right, some 5, false⟩
  | 6, 0 => some ⟨1, .right, some 5, false⟩
  | 6, 1 => some ⟨0, .left, some 10, false⟩
  | 6, 2 => some ⟨0, .right, some 5, false⟩
  | 7, 0 => some ⟨1, .right, some 1, false⟩
  | 7, 1 => some ⟨2, .left, some 0, false⟩
  | 8, 0 => some ⟨2, .right, some 7, false⟩
  | 8, 1 => some ⟨2, .left, some 4, false⟩
  | 8, 2 => some ⟨1, .right, some 6, false⟩
  | 9, 0 => some ⟨1, .right, some 6, false⟩
  | 9, 1 => some ⟨1, .left, some 3, false⟩
  | 9, 2 => some ⟨2, .right, some 11, false⟩
  | 10, 1 => some ⟨1, .left, some 0, false⟩
  | 10, 2 => some ⟨2, .left, some 3, false⟩
  | 11, 0 => some ⟨2, .right, some 2, false⟩
  | 11, 1 => some ⟨1, .right, some 2, false⟩
  | 11, 2 => some ⟨0, .right, some 2, false⟩
  | 12, 0 => some ⟨0, .right, some 6, false⟩
  | 12, 1 => some ⟨1, .left, some 4, false⟩
  | 12, 2 => some ⟨1, .right, some 6, false⟩
  | _, _ => none

def native : Machine 13 3 Int LR := ⟨Geometry.line, nativeTable, 0, 0, 0⟩

def splitTable (q : Fin 7) (b : Fin 6) : Option (Arm 7 6 LR) :=
  match q.val, b.val with
  | 0, 0 => some ⟨5, .right, some 1, false⟩
  | 0, 1 => some ⟨5, .left, some 3, false⟩
  | 0, 4 => some ⟨4, .left, some 4, false⟩
  | 1, 0 => some ⟨4, .left, some 6, true⟩
  | 1, 1 => some ⟨2, .right, some 2, false⟩
  | 1, 4 => some ⟨5, .right, some 1, false⟩
  | 2, 1 => some ⟨3, .right, some 2, false⟩
  | 2, 2 => some ⟨4, .right, some 2, false⟩
  | 2, 3 => some ⟨1, .right, some 2, false⟩
  | 2, 4 => some ⟨4, .right, some 5, false⟩
  | 2, 5 => some ⟨1, .right, some 2, false⟩
  | 3, 0 => some ⟨4, .right, some 5, false⟩
  | 3, 1 => some ⟨3, .left, some 3, false⟩
  | 3, 2 => some ⟨2, .right, some 2, false⟩
  | 3, 3 => some ⟨1, .right, some 5, false⟩
  | 3, 4 => some ⟨2, .left, some 3, false⟩
  | 3, 5 => some ⟨1, .right, some 5, false⟩
  | 4, 0 => some ⟨0, .right, some 5, false⟩
  | 4, 1 => some ⟨3, .left, some 4, false⟩
  | 4, 2 => some ⟨4, .right, some 5, false⟩
  | 4, 3 => some ⟨3, .left, some 4, false⟩
  | 4, 4 => some ⟨2, .left, some 4, false⟩
  | 4, 5 => some ⟨4, .right, some 5, false⟩
  | 5, 1 => some ⟨1, .right, some 5, false⟩
  | 5, 2 => some ⟨4, .right, some 5, false⟩
  | 5, 3 => some ⟨1, .right, some 5, false⟩
  | 5, 4 => some ⟨4, .left, some 0, false⟩
  | 5, 5 => some ⟨1, .left, some 0, false⟩
  | 6, 5 => some ⟨4, .left, some 3, false⟩
  | _, _ => none
def split : Machine 7 6 Int LR := ⟨Geometry.line, splitTable, 0, 0, 0⟩

def projectRole (q : Fin 7) : Fin 6 := if q.val = 6 then 1 else Fin.ofNat 6 q.val

def projectArm (a : Arm 7 6 LR) : Arm 6 6 LR :=
  ⟨a.write,a.move,a.next.map projectRole,a.marked⟩

def project (c : Config 7 6 Int) : Config 6 6 Int :=
  ⟨c.state.map projectRole,c.head,c.tape⟩

theorem literal_beep_unique :
    ∀ q : Fin 13, ∀ b : Fin 3,
      (nativeTable q b).any (fun a => a.marked) = true ↔ q = 1 ∧ b = 0 := by decide

theorem literal_defines_arm_count :
    ((List.finRange 13).flatMap fun q => (List.finRange 3).map fun b =>
      (nativeTable q b).isSome).count true = 36 := by decide

theorem literal_beep_arm : nativeTable 1 0 = some ⟨2,.left,some 6,true⟩ := rfl
theorem literal_boot : native.initial = ⟨some 0, 0, fun _ => 0⟩ := rfl

end Stair13
