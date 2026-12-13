import Z2TwoCells
import Z2NineInk83Final

namespace Z2Pair51x3_152
open TMLib.Sparse TMLib.Stream Z2TwoCells

def code : Nat → Bits
  | 0 => (0,0)
  | 1 => (1,1)
  | 2 => (0,1)
  | 3 => (2,1)
  | 4 => (2,0)
  | 5 => (0,2)
  | 6 => (1,2)
  | 7 => (2,2)
  | 8 => (1,0)
  | _ => (0,0)

def left : Nat → Bool
  | 0 | 3 | 5 | 9 => true
  | _ => false

def layout : Layout := ⟨3,code,left⟩

def rows : List Entry := [
  ⟨0,0,⟨1,.right,.work 10,none⟩⟩,
  ⟨0,1,⟨1,.right,.work 12,none⟩⟩,
  ⟨0,2,⟨2,.right,.work 17,none⟩⟩,
  ⟨1,0,⟨1,.left,.work 20,none⟩⟩,
  ⟨1,1,⟨0,.left,.work 21,none⟩⟩,
  ⟨1,2,⟨1,.left,.work 23,none⟩⟩,
  ⟨2,0,⟨2,.left,.work 15,none⟩⟩,
  ⟨2,1,⟨0,.left,.work 24,none⟩⟩,
  ⟨2,2,⟨1,.left,.work 28,none⟩⟩,
  ⟨3,0,⟨2,.right,.work 29,none⟩⟩,
  ⟨3,1,⟨0,.right,.work 31,none⟩⟩,
  ⟨3,2,⟨2,.right,.work 32,none⟩⟩,
  ⟨4,0,⟨0,.left,.work 33,none⟩⟩,
  ⟨4,1,⟨1,.left,.work 34,none⟩⟩,
  ⟨4,2,⟨0,.left,.work 36,none⟩⟩,
  ⟨5,0,⟨2,.right,.work 39,none⟩⟩,
  ⟨5,1,⟨0,.right,.work 42,none⟩⟩,
  ⟨5,2,⟨2,.right,.work 26,none⟩⟩,
  ⟨6,0,⟨1,.left,.work 44,none⟩⟩,
  ⟨6,1,⟨1,.left,.work 45,none⟩⟩,
  ⟨6,2,⟨2,.left,.work 38,none⟩⟩,
  ⟨7,0,⟨0,.left,.work 35,none⟩⟩,
  ⟨7,1,⟨1,.left,.work 22,none⟩⟩,
  ⟨7,2,⟨2,.left,.work 43,none⟩⟩,
  ⟨8,0,⟨1,.left,.work 41,none⟩⟩,
  ⟨8,1,⟨0,.left,.work 41,none⟩⟩,
  ⟨8,2,⟨2,.left,.work 30,none⟩⟩,
  ⟨9,0,⟨2,.right,.work 37,none⟩⟩,
  ⟨9,1,⟨0,.right,.work 42,none⟩⟩,
  ⟨9,2,⟨2,.right,.work 50,none⟩⟩,
  ⟨10,0,⟨2,.right,.work 11,none⟩⟩,
  ⟨10,1,⟨0,.right,.work 16,none⟩⟩,
  ⟨10,2,⟨0,.right,.work 3,none⟩⟩,
  ⟨11,0,⟨0,.right,.work 8,none⟩⟩,
  ⟨11,1,⟨1,.right,.work 8,none⟩⟩,
  ⟨11,2,⟨2,.right,.work 8,none⟩⟩,
  ⟨12,0,⟨0,.right,.work 19,none⟩⟩,
  ⟨12,1,⟨0,.left,.work 15,none⟩⟩,
  ⟨12,2,⟨1,.right,.work 18,none⟩⟩,
  ⟨13,0,⟨0,.right,.work 7,none⟩⟩,
  ⟨13,1,⟨1,.right,.work 7,none⟩⟩,
  ⟨13,2,⟨2,.right,.work 7,none⟩⟩,
  ⟨14,0,⟨0,.right,.work 13,none⟩⟩,
  ⟨14,1,⟨1,.right,.work 16,none⟩⟩,
  ⟨14,2,⟨2,.right,.work 0,none⟩⟩,
  ⟨15,0,⟨1,.left,.work 2,none⟩⟩,
  ⟨15,1,⟨2,.right,.work 14,none⟩⟩,
  ⟨15,2,⟨2,.right,.work 27,none⟩⟩,
  ⟨16,0,⟨0,.right,.work 1,none⟩⟩,
  ⟨16,1,⟨1,.right,.work 1,none⟩⟩,
  ⟨16,2,⟨2,.right,.work 1,none⟩⟩,
  ⟨17,0,⟨1,.right,.work 0,none⟩⟩,
  ⟨17,2,⟨0,.right,.work 13,none⟩⟩,
  ⟨18,0,⟨0,.right,.work 6,none⟩⟩,
  ⟨18,1,⟨1,.right,.work 6,none⟩⟩,
  ⟨18,2,⟨2,.right,.work 6,none⟩⟩,
  ⟨19,0,⟨0,.right,.work 4,none⟩⟩,
  ⟨19,1,⟨1,.right,.work 4,none⟩⟩,
  ⟨19,2,⟨2,.right,.work 4,none⟩⟩,
  ⟨20,0,⟨1,.left,.work 2,none⟩⟩,
  ⟨20,1,⟨1,.right,.work 14,none⟩⟩,
  ⟨20,2,⟨0,.right,.work 14,none⟩⟩,
  ⟨21,0,⟨2,.right,.work 22,none⟩⟩,
  ⟨21,1,⟨0,.right,.work 22,none⟩⟩,
  ⟨21,2,⟨2,.left,.work 6,none⟩⟩,
  ⟨22,0,⟨2,.right,.work 16,none⟩⟩,
  ⟨22,1,⟨2,.right,.work 25,none⟩⟩,
  ⟨22,2,⟨0,.left,.work 7,none⟩⟩,
  ⟨23,0,⟨2,.right,.work 14,none⟩⟩,
  ⟨23,1,⟨0,.right,.work 10,none⟩⟩,
  ⟨23,2,⟨1,.left,.work 1,none⟩⟩,
  ⟨24,0,⟨2,.left,.work 2,none⟩⟩,
  ⟨24,1,⟨1,.left,.work 2,none⟩⟩,
  ⟨24,2,⟨0,.right,.work 26,none⟩⟩,
  ⟨25,0,⟨0,.left,.work 2,none⟩⟩,
  ⟨25,1,⟨2,.right,.work 13,none⟩⟩,
  ⟨25,2,⟨0,.left,.work 1,none⟩⟩,
  ⟨26,0,⟨2,.left,.work 25,none⟩⟩,
  ⟨26,1,⟨0,.left,.work 25,none⟩⟩,
  ⟨26,2,⟨2,.left,.work 30,none⟩⟩,
  ⟨27,0,⟨0,.left,.work 8,none⟩⟩,
  ⟨27,1,⟨0,.right,.work 9,none⟩⟩,
  ⟨27,2,⟨0,.right,.work 0,none⟩⟩,
  ⟨28,0,⟨1,.left,.work 2,none⟩⟩,
  ⟨28,1,⟨0,.right,.work 10,none⟩⟩,
  ⟨28,2,⟨0,.left,.work 2,none⟩⟩,
  ⟨29,0,⟨2,.left,.work 30,none⟩⟩,
  ⟨29,1,⟨1,.right,.work 3,none⟩⟩,
  ⟨29,2,⟨2,.right,.work 3,none⟩⟩,
  ⟨30,0,⟨1,.left,.work 8,none⟩⟩,
  ⟨30,1,⟨1,.left,.work 49,none⟩⟩,
  ⟨30,2,⟨0,.left,.work 8,none⟩⟩,
  ⟨31,0,⟨1,.right,.work 3,none⟩⟩,
  ⟨31,1,⟨0,.right,.work 3,none⟩⟩,
  ⟨31,2,⟨2,.right,.work 3,none⟩⟩,
  ⟨32,0,⟨0,.right,.work 5,none⟩⟩,
  ⟨32,1,⟨1,.right,.work 9,none⟩⟩,
  ⟨32,2,⟨1,.right,.work 13,none⟩⟩,
  ⟨33,0,⟨0,.right,.work 22,none⟩⟩,
  ⟨33,1,⟨1,.right,.work 37,none⟩⟩,
  ⟨33,2,⟨0,.left,.work 4,none⟩⟩,
  ⟨34,0,⟨2,.right,.work 35,none⟩⟩,
  ⟨34,1,⟨0,.right,.work 35,none⟩⟩,
  ⟨34,2,⟨2,.left,.work 7,none⟩⟩,
  ⟨35,0,⟨0,.left,.work 4,none⟩⟩,
  ⟨35,1,⟨2,.right,.work 19,none⟩⟩,
  ⟨35,2,⟨2,.left,.work 46,none⟩⟩,
  ⟨36,0,⟨2,.right,.work 37,none⟩⟩,
  ⟨36,1,⟨1,.right,.work 38,none⟩⟩,
  ⟨36,2,⟨0,.left,.work 4,none⟩⟩,
  ⟨37,0,⟨1,.right,.work 19,none⟩⟩,
  ⟨37,1,⟨1,.left,.work 48,none⟩⟩,
  ⟨37,2,⟨2,.right,.work 9,none⟩⟩,
  ⟨38,0,⟨2,.right,.work 19,none⟩⟩,
  ⟨38,1,⟨1,.right,.work 29,none⟩⟩,
  ⟨38,2,⟨0,.left,.work 6,none⟩⟩,
  ⟨39,0,⟨2,.left,.work 41,none⟩⟩,
  ⟨39,1,⟨1,.right,.work 5,none⟩⟩,
  ⟨39,2,⟨2,.right,.work 5,none⟩⟩,
  ⟨40,0,⟨1,.left,.work 27,none⟩⟩,
  ⟨40,1,⟨0,.right,.work 5,none⟩⟩,
  ⟨40,2,⟨2,.right,.work 11,none⟩⟩,
  ⟨41,0,⟨1,.left,.work 8,none⟩⟩,
  ⟨41,1,⟨2,.right,.work 48,none⟩⟩,
  ⟨41,2,⟨0,.right,.work 40,none⟩⟩,
  ⟨42,0,⟨1,.left,.work 43,none⟩⟩,
  ⟨42,1,⟨0,.right,.work 5,none⟩⟩,
  ⟨42,2,⟨2,.right,.work 18,none⟩⟩,
  ⟨43,0,⟨2,.right,.work 32,none⟩⟩,
  ⟨43,1,⟨2,.right,.work 17,none⟩⟩,
  ⟨43,2,⟨2,.left,.work 7,none⟩⟩,
  ⟨44,0,⟨1,.left,.work 6,none⟩⟩,
  ⟨44,1,⟨0,.right,.work 39,none⟩⟩,
  ⟨44,2,⟨2,.right,.work 27,none⟩⟩,
  ⟨45,0,⟨0,.right,.work 32,none⟩⟩,
  ⟨45,1,⟨0,.right,.work 40,none⟩⟩,
  ⟨45,2,⟨0,.left,.work 6,none⟩⟩,
  ⟨46,0,⟨0,.left,.work 9,none⟩⟩,
  ⟨46,1,⟨1,.left,.work 9,none⟩⟩,
  ⟨46,2,⟨2,.left,.work 9,none⟩⟩,
  ⟨47,0,⟨0,.right,.work 2,none⟩⟩,
  ⟨47,1,⟨1,.right,.work 2,none⟩⟩,
  ⟨47,2,⟨2,.right,.work 2,none⟩⟩,
  ⟨48,0,⟨0,.right,.work 47,none⟩⟩,
  ⟨48,1,⟨1,.right,.work 0,none⟩⟩,
  ⟨48,2,⟨0,.right,.work 39,none⟩⟩,
  ⟨49,0,⟨0,.left,.work 0,none⟩⟩,
  ⟨49,1,⟨1,.left,.work 0,none⟩⟩,
  ⟨49,2,⟨2,.left,.work 0,none⟩⟩,
  ⟨50,0,⟨0,.right,.work 18,some 0⟩⟩,
  ⟨50,1,⟨1,.right,.work 3,none⟩⟩,
  ⟨50,2,⟨2,.right,.work 3,none⟩⟩,
]
abbrev raw := ofEntries rows
abbrev V := system raw 0

def localDest : Destination → Bool
  | .work q => q < 51
  | .halt => false

set_option maxRecDepth 16000
set_option maxHeartbeats 32000000

theorem chart : UniqueKeys rows ∧ rows.length = 152 ∧
    (rows.flatMap fun e=>[e.read,e.arm.write]).eraseDups.length = 3 ∧
    (rows.map Entry.state).eraseDups.length = 51 ∧
    ((rows.filter (fun e=>e.arm.pre.isSome)).map (fun e=>(e.state,e.read,e.arm))) =
      [(50,0,⟨0,.right,.work 18,some 0⟩)] ∧
    (∀ e ∈ rows, e.state < 51 ∧ e.read < 3 ∧ e.arm.write < 3 ∧ localDest e.arm.next = true) := by
  unfold UniqueKeys
  decide

theorem coding : Well layout := by
  refine ⟨rfl,rfl,?_⟩
  intro x
  have small : ∀ i ∈ List.range 9,
      (layout.code i).1 < layout.count ∧ (layout.code i).2 < layout.count := by decide
  by_cases lim : x < 9
  · exact small x (List.mem_range.mpr lim)
  · obtain ⟨j,rfl⟩ : ∃ j, x = j + 9 := ⟨x-9,by omega⟩
    exact ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩

/-- Every issued logical arm has a bounded path, on all surrounding tape. -/
theorem tiled : Checks Z2NineInk83Bridge.targetRows raw layout := by decide

theorem aligned (n : Nat) : ∃ t, 2*n ≤ t ∧ t ≤ 5*n ∧
    Aligned layout (Z2NineInk83Final.V.run n) (V.run t) ∧
    V.emittedPrefix t = Z2NineInk83Final.V.emittedPrefix n :=
  simulation coding tiled Z2NineInk83Final.recurrenceAndPaid.2 n

theorem recurrenceAndPaid : PRE0Recurs V ∧ ∀ n, Paid raw (V.run n) :=
  recurrence coding tiled Z2NineInk83Final.recurrenceAndPaid

end Z2Pair51x3_152
#print axioms Z2Pair51x3_152.chart
#print axioms Z2Pair51x3_152.tiled
#print axioms Z2Pair51x3_152.aligned
#print axioms Z2Pair51x3_152.recurrenceAndPaid
