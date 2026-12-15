import Z2TwoCells
import Z2Entry81Final

namespace Z2Pair38x4_148
open TMLib.Sparse TMLib.Stream Z2TwoCells

def code : Nat → Bits
  | 0 => (0,0)
  | 1 => (3,3)
  | 2 => (0,1)
  | 3 => (0,3)
  | 4 => (2,1)
  | 5 => (3,1)
  | 6 => (3,2)
  | 7 => (0,2)
  | 8 => (2,2)
  | 9 => (3,0)
  | _ => (0,0)

def left : Nat → Bool
  | 0 | 4 | 5 | 6 | 8 | 9 => true
  | _ => false

def layout : Layout := ⟨4,code,left⟩

def rows : List Entry := [
  ⟨0,0,⟨0,.right,.work 10,none⟩⟩,
  ⟨0,1,⟨0,.left,.work 35,none⟩⟩,
  ⟨0,2,⟨3,.right,.work 32,none⟩⟩,
  ⟨0,3,⟨0,.right,.work 36,none⟩⟩,
  ⟨1,0,⟨0,.left,.work 1,none⟩⟩,
  ⟨1,1,⟨1,.left,.work 11,none⟩⟩,
  ⟨1,2,⟨1,.left,.work 14,none⟩⟩,
  ⟨1,3,⟨0,.left,.work 1,none⟩⟩,
  ⟨2,0,⟨3,.left,.work 15,none⟩⟩,
  ⟨2,1,⟨1,.left,.work 18,none⟩⟩,
  ⟨2,2,⟨0,.left,.work 14,none⟩⟩,
  ⟨2,3,⟨3,.left,.work 17,none⟩⟩,
  ⟨3,0,⟨1,.left,.work 21,none⟩⟩,
  ⟨3,1,⟨1,.left,.work 24,none⟩⟩,
  ⟨3,2,⟨2,.left,.work 26,none⟩⟩,
  ⟨3,3,⟨2,.left,.work 23,none⟩⟩,
  ⟨4,0,⟨0,.right,.work 27,none⟩⟩,
  ⟨4,1,⟨1,.right,.work 12,none⟩⟩,
  ⟨4,2,⟨0,.right,.work 26,none⟩⟩,
  ⟨4,3,⟨3,.right,.work 15,none⟩⟩,
  ⟨5,0,⟨3,.right,.work 31,none⟩⟩,
  ⟨5,1,⟨1,.right,.work 5,none⟩⟩,
  ⟨5,2,⟨0,.right,.work 5,none⟩⟩,
  ⟨5,3,⟨3,.right,.work 29,none⟩⟩,
  ⟨6,0,⟨0,.right,.work 33,none⟩⟩,
  ⟨6,1,⟨2,.right,.work 20,none⟩⟩,
  ⟨6,2,⟨0,.right,.work 21,none⟩⟩,
  ⟨6,3,⟨3,.right,.work 34,none⟩⟩,
  ⟨7,0,⟨2,.left,.work 22,none⟩⟩,
  ⟨7,1,⟨2,.left,.work 0,none⟩⟩,
  ⟨7,2,⟨3,.left,.work 14,none⟩⟩,
  ⟨7,3,⟨2,.left,.work 7,none⟩⟩,
  ⟨8,0,⟨0,.right,.work 37,none⟩⟩,
  ⟨8,1,⟨3,.right,.work 20,none⟩⟩,
  ⟨8,2,⟨1,.right,.work 7,none⟩⟩,
  ⟨8,3,⟨0,.right,.work 36,none⟩⟩,
  ⟨9,0,⟨0,.right,.work 25,none⟩⟩,
  ⟨9,1,⟨1,.right,.work 9,none⟩⟩,
  ⟨9,2,⟨0,.right,.work 9,none⟩⟩,
  ⟨9,3,⟨3,.right,.work 23,none⟩⟩,
  ⟨10,0,⟨3,.right,.work 8,none⟩⟩,
  ⟨10,2,⟨3,.left,.work 36,none⟩⟩,
  ⟨10,3,⟨3,.left,.work 28,none⟩⟩,
  ⟨11,0,⟨0,.left,.work 2,none⟩⟩,
  ⟨11,1,⟨0,.right,.work 4,none⟩⟩,
  ⟨11,2,⟨0,.right,.work 4,none⟩⟩,
  ⟨11,3,⟨0,.right,.work 13,none⟩⟩,
  ⟨12,0,⟨0,.right,.work 1,none⟩⟩,
  ⟨12,1,⟨1,.right,.work 1,none⟩⟩,
  ⟨12,2,⟨2,.right,.work 1,none⟩⟩,
  ⟨12,3,⟨3,.right,.work 1,none⟩⟩,
  ⟨13,0,⟨1,.right,.work 20,none⟩⟩,
  ⟨13,1,⟨3,.right,.work 12,none⟩⟩,
  ⟨13,2,⟨2,.right,.work 20,none⟩⟩,
  ⟨13,3,⟨1,.right,.work 16,none⟩⟩,
  ⟨14,0,⟨2,.right,.work 13,none⟩⟩,
  ⟨14,1,⟨3,.right,.work 37,none⟩⟩,
  ⟨14,2,⟨3,.right,.work 13,none⟩⟩,
  ⟨14,3,⟨0,.right,.work 13,none⟩⟩,
  ⟨15,0,⟨3,.right,.work 13,none⟩⟩,
  ⟨15,1,⟨0,.right,.work 30,none⟩⟩,
  ⟨15,2,⟨3,.right,.work 4,none⟩⟩,
  ⟨15,3,⟨2,.left,.work 10,none⟩⟩,
  ⟨16,0,⟨0,.right,.work 7,none⟩⟩,
  ⟨16,1,⟨1,.right,.work 7,none⟩⟩,
  ⟨16,2,⟨2,.right,.work 7,none⟩⟩,
  ⟨16,3,⟨3,.right,.work 7,none⟩⟩,
  ⟨17,0,⟨0,.left,.work 19,none⟩⟩,
  ⟨17,1,⟨2,.left,.work 22,none⟩⟩,
  ⟨17,2,⟨2,.right,.work 16,none⟩⟩,
  ⟨17,3,⟨3,.left,.work 2,none⟩⟩,
  ⟨18,0,⟨2,.left,.work 2,none⟩⟩,
  ⟨18,1,⟨1,.right,.work 4,none⟩⟩,
  ⟨18,2,⟨3,.right,.work 8,none⟩⟩,
  ⟨18,3,⟨3,.right,.work 6,none⟩⟩,
  ⟨19,0,⟨0,.left,.work 6,none⟩⟩,
  ⟨19,1,⟨1,.left,.work 6,none⟩⟩,
  ⟨19,2,⟨2,.left,.work 6,none⟩⟩,
  ⟨19,3,⟨3,.left,.work 6,none⟩⟩,
  ⟨20,0,⟨0,.right,.work 2,none⟩⟩,
  ⟨20,1,⟨1,.right,.work 2,none⟩⟩,
  ⟨20,2,⟨2,.right,.work 2,none⟩⟩,
  ⟨20,3,⟨3,.right,.work 2,none⟩⟩,
  ⟨21,0,⟨2,.right,.work 17,none⟩⟩,
  ⟨21,1,⟨2,.left,.work 21,none⟩⟩,
  ⟨21,2,⟨3,.right,.work 12,none⟩⟩,
  ⟨21,3,⟨3,.left,.work 3,none⟩⟩,
  ⟨22,0,⟨2,.left,.work 35,none⟩⟩,
  ⟨22,2,⟨2,.left,.work 3,none⟩⟩,
  ⟨22,3,⟨0,.right,.work 17,none⟩⟩,
  ⟨23,0,⟨0,.right,.work 5,none⟩⟩,
  ⟨23,1,⟨0,.right,.work 9,none⟩⟩,
  ⟨23,2,⟨3,.right,.work 9,none⟩⟩,
  ⟨23,3,⟨3,.left,.work 3,none⟩⟩,
  ⟨24,0,⟨2,.left,.work 3,none⟩⟩,
  ⟨24,2,⟨0,.right,.work 11,none⟩⟩,
  ⟨24,3,⟨0,.right,.work 25,none⟩⟩,
  ⟨25,0,⟨1,.left,.work 24,none⟩⟩,
  ⟨25,1,⟨1,.right,.work 6,none⟩⟩,
  ⟨25,2,⟨2,.right,.work 9,none⟩⟩,
  ⟨25,3,⟨3,.right,.work 5,none⟩⟩,
  ⟨26,0,⟨0,.left,.work 3,none⟩⟩,
  ⟨26,1,⟨2,.right,.work 5,none⟩⟩,
  ⟨26,2,⟨0,.right,.work 5,none⟩⟩,
  ⟨26,3,⟨0,.right,.work 18,none⟩⟩,
  ⟨27,0,⟨2,.left,.work 29,none⟩⟩,
  ⟨27,1,⟨1,.left,.work 29,none⟩⟩,
  ⟨27,2,⟨2,.right,.work 4,none⟩⟩,
  ⟨27,3,⟨3,.right,.work 4,none⟩⟩,
  ⟨28,0,⟨0,.left,.work 4,none⟩⟩,
  ⟨28,1,⟨1,.left,.work 4,none⟩⟩,
  ⟨28,2,⟨2,.left,.work 4,none⟩⟩,
  ⟨28,3,⟨3,.left,.work 4,none⟩⟩,
  ⟨29,0,⟨2,.left,.work 28,none⟩⟩,
  ⟨29,1,⟨0,.right,.work 30,none⟩⟩,
  ⟨29,2,⟨3,.right,.work 5,none⟩⟩,
  ⟨29,3,⟨2,.left,.work 21,none⟩⟩,
  ⟨30,0,⟨0,.right,.work 3,none⟩⟩,
  ⟨30,1,⟨1,.right,.work 3,none⟩⟩,
  ⟨30,2,⟨2,.right,.work 3,none⟩⟩,
  ⟨30,3,⟨3,.right,.work 3,none⟩⟩,
  ⟨31,0,⟨0,.right,.work 30,none⟩⟩,
  ⟨31,1,⟨0,.left,.work 32,none⟩⟩,
  ⟨31,2,⟨1,.left,.work 26,none⟩⟩,
  ⟨31,3,⟨1,.left,.work 7,none⟩⟩,
  ⟨32,0,⟨3,.left,.work 35,none⟩⟩,
  ⟨32,2,⟨3,.right,.work 16,none⟩⟩,
  ⟨32,3,⟨0,.left,.work 7,none⟩⟩,
  ⟨33,0,⟨1,.right,.work 20,none⟩⟩,
  ⟨33,1,⟨1,.right,.work 9,none⟩⟩,
  ⟨33,2,⟨2,.left,.work 14,none⟩⟩,
  ⟨33,3,⟨3,.right,.work 8,some 0⟩⟩,
  ⟨34,0,⟨1,.left,.work 24,none⟩⟩,
  ⟨34,1,⟨2,.right,.work 30,none⟩⟩,
  ⟨34,2,⟨1,.right,.work 9,none⟩⟩,
  ⟨34,3,⟨3,.right,.work 9,none⟩⟩,
  ⟨35,0,⟨0,.left,.work 8,none⟩⟩,
  ⟨35,1,⟨1,.left,.work 8,none⟩⟩,
  ⟨35,2,⟨2,.left,.work 8,none⟩⟩,
  ⟨35,3,⟨3,.left,.work 8,none⟩⟩,
  ⟨36,0,⟨0,.left,.work 28,none⟩⟩,
  ⟨36,1,⟨2,.left,.work 22,none⟩⟩,
  ⟨36,2,⟨0,.right,.work 16,none⟩⟩,
  ⟨36,3,⟨1,.left,.work 22,none⟩⟩,
  ⟨37,0,⟨1,.left,.work 32,none⟩⟩,
  ⟨37,1,⟨2,.left,.work 32,none⟩⟩,
  ⟨37,2,⟨0,.left,.work 32,none⟩⟩,
  ⟨37,3,⟨3,.right,.work 6,none⟩⟩,
]
abbrev raw := ofEntries rows
abbrev V := system raw 0

def localDest : Destination → Bool
  | .work q => q < 38
  | .halt => false

set_option maxRecDepth 16000
set_option maxHeartbeats 32000000

theorem chart : UniqueKeys rows ∧ rows.length = 148 ∧
    (rows.flatMap fun e=>[e.read,e.arm.write]).eraseDups.length = 4 ∧
    (rows.map Entry.state).eraseDups.length = 38 ∧
    ((rows.filter (fun e=>e.arm.pre.isSome)).map (fun e=>(e.state,e.read,e.arm))) =
      [(33,3,⟨3,.right,.work 8,some 0⟩)] ∧
    (∀ e ∈ rows, e.state < 38 ∧ e.read < 4 ∧ e.arm.write < 4 ∧ localDest e.arm.next = true) := by
  unfold UniqueKeys
  decide

theorem coding : Well layout := by
  refine ⟨rfl,rfl,?_⟩
  intro x
  have small : ∀ i ∈ List.range 10,
      (layout.code i).1 < layout.count ∧ (layout.code i).2 < layout.count := by decide
  by_cases lim : x < 10
  · exact small x (List.mem_range.mpr lim)
  · obtain ⟨j,rfl⟩ : ∃ j, x = j + 10 := ⟨x-10,by omega⟩
    exact ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩

/-- Every issued logical arm has a bounded path, on all surrounding tape. -/
theorem tiled : Checks Z2Entry81Bridge.targetRows raw layout := by decide

theorem aligned (n : Nat) : ∃ t, 2*n ≤ t ∧ t ≤ 5*n ∧
    Aligned layout (Z2Entry81Final.V.run n) (V.run t) ∧
    V.emittedPrefix t = Z2Entry81Final.V.emittedPrefix n :=
  simulation coding tiled Z2Entry81Final.recurrenceAndPaid.2 n

theorem recurrenceAndPaid : PRE0Recurs V ∧ ∀ n, Paid raw (V.run n) :=
  recurrence coding tiled Z2Entry81Final.recurrenceAndPaid

end Z2Pair38x4_148
#print axioms Z2Pair38x4_148.chart
#print axioms Z2Pair38x4_148.tiled
#print axioms Z2Pair38x4_148.aligned
#print axioms Z2Pair38x4_148.recurrenceAndPaid
