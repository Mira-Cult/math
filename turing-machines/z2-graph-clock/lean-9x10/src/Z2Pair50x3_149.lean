import Z2TwoCells
import Z2NineInk83Final

namespace Z2Pair50x3_149
open TMLib.Sparse TMLib.Stream Z2TwoCells

def code : Nat → Bits
  | 0 => (0,0)
  | 1 => (1,2)
  | 2 => (0,1)
  | 3 => (2,2)
  | 4 => (2,1)
  | 5 => (0,2)
  | 6 => (1,1)
  | 7 => (2,0)
  | 8 => (1,0)
  | _ => (0,0)

def left : Nat → Bool
  | 0 | 1 | 2 | 3 | 5 | 7 | 9 => true
  | _ => false

def layout : Layout := ⟨3,code,left⟩

def rows : List Entry := [
  ⟨0,0,⟨1,.right,.work 10,none⟩⟩,
  ⟨0,1,⟨1,.right,.work 12,none⟩⟩,
  ⟨0,2,⟨0,.right,.work 14,none⟩⟩,
  ⟨1,0,⟨2,.right,.work 18,none⟩⟩,
  ⟨1,1,⟨0,.right,.work 18,none⟩⟩,
  ⟨1,2,⟨0,.right,.work 21,none⟩⟩,
  ⟨2,0,⟨2,.right,.work 23,none⟩⟩,
  ⟨2,1,⟨2,.right,.work 24,none⟩⟩,
  ⟨2,2,⟨1,.right,.work 23,none⟩⟩,
  ⟨3,0,⟨0,.right,.work 29,none⟩⟩,
  ⟨3,1,⟨0,.right,.work 31,none⟩⟩,
  ⟨3,2,⟨2,.right,.work 27,none⟩⟩,
  ⟨4,0,⟨0,.left,.work 34,none⟩⟩,
  ⟨4,1,⟨0,.left,.work 37,none⟩⟩,
  ⟨4,2,⟨0,.left,.work 35,none⟩⟩,
  ⟨5,0,⟨2,.right,.work 40,none⟩⟩,
  ⟨5,1,⟨0,.right,.work 39,none⟩⟩,
  ⟨5,2,⟨1,.right,.work 29,none⟩⟩,
  ⟨6,0,⟨2,.left,.work 41,none⟩⟩,
  ⟨6,1,⟨0,.left,.work 43,none⟩⟩,
  ⟨6,2,⟨1,.left,.work 41,none⟩⟩,
  ⟨7,0,⟨2,.right,.work 44,none⟩⟩,
  ⟨7,1,⟨2,.right,.work 13,none⟩⟩,
  ⟨7,2,⟨2,.right,.work 45,none⟩⟩,
  ⟨8,0,⟨2,.left,.work 47,none⟩⟩,
  ⟨8,1,⟨1,.left,.work 48,none⟩⟩,
  ⟨8,2,⟨1,.left,.work 47,none⟩⟩,
  ⟨9,0,⟨2,.right,.work 36,none⟩⟩,
  ⟨9,1,⟨0,.right,.work 39,none⟩⟩,
  ⟨9,2,⟨2,.right,.work 32,none⟩⟩,
  ⟨10,0,⟨1,.right,.work 11,none⟩⟩,
  ⟨10,1,⟨0,.right,.work 1,none⟩⟩,
  ⟨10,2,⟨0,.right,.work 3,none⟩⟩,
  ⟨11,0,⟨0,.right,.work 8,none⟩⟩,
  ⟨11,1,⟨1,.right,.work 8,none⟩⟩,
  ⟨11,2,⟨2,.right,.work 8,none⟩⟩,
  ⟨12,0,⟨0,.right,.work 17,none⟩⟩,
  ⟨12,1,⟨2,.right,.work 16,none⟩⟩,
  ⟨12,2,⟨1,.left,.work 7,none⟩⟩,
  ⟨13,0,⟨2,.right,.work 15,none⟩⟩,
  ⟨13,1,⟨1,.right,.work 7,none⟩⟩,
  ⟨13,2,⟨0,.right,.work 7,none⟩⟩,
  ⟨14,0,⟨2,.left,.work 6,none⟩⟩,
  ⟨14,1,⟨2,.left,.work 13,none⟩⟩,
  ⟨14,2,⟨2,.right,.work 11,none⟩⟩,
  ⟨15,0,⟨1,.left,.work 22,none⟩⟩,
  ⟨15,1,⟨1,.right,.work 2,none⟩⟩,
  ⟨15,2,⟨2,.right,.work 0,none⟩⟩,
  ⟨16,0,⟨0,.right,.work 6,none⟩⟩,
  ⟨16,1,⟨1,.right,.work 6,none⟩⟩,
  ⟨16,2,⟨2,.right,.work 6,none⟩⟩,
  ⟨17,0,⟨0,.right,.work 4,none⟩⟩,
  ⟨17,1,⟨1,.right,.work 4,none⟩⟩,
  ⟨17,2,⟨2,.right,.work 4,none⟩⟩,
  ⟨18,0,⟨2,.left,.work 20,none⟩⟩,
  ⟨18,1,⟨0,.right,.work 1,none⟩⟩,
  ⟨18,2,⟨2,.right,.work 1,none⟩⟩,
  ⟨19,0,⟨0,.left,.work 2,none⟩⟩,
  ⟨19,1,⟨1,.left,.work 2,none⟩⟩,
  ⟨19,2,⟨2,.left,.work 2,none⟩⟩,
  ⟨20,0,⟨1,.right,.work 18,none⟩⟩,
  ⟨20,1,⟨0,.left,.work 19,none⟩⟩,
  ⟨20,2,⟨1,.left,.work 19,none⟩⟩,
  ⟨21,0,⟨2,.left,.work 15,none⟩⟩,
  ⟨21,1,⟨1,.right,.work 1,none⟩⟩,
  ⟨21,2,⟨1,.left,.work 14,none⟩⟩,
  ⟨22,0,⟨0,.left,.work 1,none⟩⟩,
  ⟨22,1,⟨1,.left,.work 1,none⟩⟩,
  ⟨22,2,⟨2,.left,.work 1,none⟩⟩,
  ⟨23,0,⟨1,.left,.work 20,none⟩⟩,
  ⟨23,1,⟨1,.left,.work 25,none⟩⟩,
  ⟨23,2,⟨2,.left,.work 20,none⟩⟩,
  ⟨24,0,⟨0,.right,.work 0,none⟩⟩,
  ⟨24,1,⟨0,.left,.work 28,none⟩⟩,
  ⟨24,2,⟨0,.left,.work 20,none⟩⟩,
  ⟨25,0,⟨2,.right,.work 1,none⟩⟩,
  ⟨25,1,⟨2,.right,.work 26,none⟩⟩,
  ⟨25,2,⟨2,.left,.work 19,none⟩⟩,
  ⟨26,0,⟨2,.right,.work 27,none⟩⟩,
  ⟨26,1,⟨1,.right,.work 0,none⟩⟩,
  ⟨26,2,⟨2,.left,.work 38,none⟩⟩,
  ⟨27,0,⟨0,.right,.work 1,none⟩⟩,
  ⟨27,1,⟨1,.right,.work 5,none⟩⟩,
  ⟨27,2,⟨2,.right,.work 9,none⟩⟩,
  ⟨28,0,⟨1,.right,.work 17,none⟩⟩,
  ⟨28,1,⟨1,.left,.work 8,none⟩⟩,
  ⟨28,2,⟨0,.right,.work 27,none⟩⟩,
  ⟨29,0,⟨2,.left,.work 30,none⟩⟩,
  ⟨29,1,⟨2,.left,.work 33,none⟩⟩,
  ⟨29,2,⟨0,.left,.work 33,none⟩⟩,
  ⟨30,0,⟨0,.left,.work 8,none⟩⟩,
  ⟨30,1,⟨0,.left,.work 8,none⟩⟩,
  ⟨30,2,⟨0,.left,.work 38,none⟩⟩,
  ⟨31,0,⟨1,.right,.work 3,none⟩⟩,
  ⟨31,1,⟨2,.right,.work 3,none⟩⟩,
  ⟨31,2,⟨0,.right,.work 3,none⟩⟩,
  ⟨32,0,⟨0,.right,.work 3,none⟩⟩,
  ⟨32,1,⟨1,.right,.work 16,some 0⟩⟩,
  ⟨32,2,⟨2,.right,.work 3,none⟩⟩,
  ⟨33,0,⟨2,.right,.work 32,none⟩⟩,
  ⟨33,1,⟨0,.left,.work 22,none⟩⟩,
  ⟨33,2,⟨2,.left,.work 46,none⟩⟩,
  ⟨34,0,⟨0,.right,.work 25,none⟩⟩,
  ⟨34,1,⟨1,.right,.work 36,none⟩⟩,
  ⟨34,2,⟨0,.left,.work 4,none⟩⟩,
  ⟨35,0,⟨2,.right,.work 36,none⟩⟩,
  ⟨35,1,⟨0,.right,.work 36,none⟩⟩,
  ⟨35,2,⟨2,.right,.work 39,none⟩⟩,
  ⟨36,0,⟨2,.right,.work 17,none⟩⟩,
  ⟨36,1,⟨1,.left,.work 28,none⟩⟩,
  ⟨36,2,⟨0,.right,.work 9,none⟩⟩,
  ⟨37,0,⟨2,.right,.work 12,none⟩⟩,
  ⟨37,1,⟨1,.right,.work 28,none⟩⟩,
  ⟨37,2,⟨0,.left,.work 4,none⟩⟩,
  ⟨38,0,⟨0,.left,.work 7,none⟩⟩,
  ⟨38,1,⟨1,.left,.work 7,none⟩⟩,
  ⟨38,2,⟨2,.left,.work 7,none⟩⟩,
  ⟨39,0,⟨2,.left,.work 26,none⟩⟩,
  ⟨39,1,⟨2,.right,.work 16,none⟩⟩,
  ⟨39,2,⟨0,.right,.work 5,none⟩⟩,
  ⟨40,0,⟨2,.left,.work 0,none⟩⟩,
  ⟨40,1,⟨2,.right,.work 5,none⟩⟩,
  ⟨40,2,⟨0,.right,.work 5,none⟩⟩,
  ⟨41,0,⟨1,.left,.work 6,none⟩⟩,
  ⟨41,1,⟨0,.right,.work 42,none⟩⟩,
  ⟨41,2,⟨0,.left,.work 6,none⟩⟩,
  ⟨42,0,⟨1,.right,.work 9,none⟩⟩,
  ⟨42,1,⟨0,.right,.work 5,none⟩⟩,
  ⟨42,2,⟨1,.right,.work 5,none⟩⟩,
  ⟨43,0,⟨0,.right,.work 42,none⟩⟩,
  ⟨43,1,⟨1,.right,.work 31,none⟩⟩,
  ⟨43,2,⟨2,.right,.work 42,none⟩⟩,
  ⟨44,0,⟨0,.left,.work 34,none⟩⟩,
  ⟨44,2,⟨2,.right,.work 7,none⟩⟩,
  ⟨45,0,⟨0,.left,.work 26,none⟩⟩,
  ⟨45,1,⟨1,.left,.work 33,none⟩⟩,
  ⟨45,2,⟨1,.left,.work 30,none⟩⟩,
  ⟨46,0,⟨0,.left,.work 9,none⟩⟩,
  ⟨46,1,⟨1,.left,.work 9,none⟩⟩,
  ⟨46,2,⟨2,.left,.work 9,none⟩⟩,
  ⟨47,0,⟨1,.left,.work 8,none⟩⟩,
  ⟨47,1,⟨2,.right,.work 15,none⟩⟩,
  ⟨47,2,⟨0,.left,.work 8,none⟩⟩,
  ⟨48,0,⟨1,.right,.work 24,none⟩⟩,
  ⟨48,1,⟨1,.left,.work 49,none⟩⟩,
  ⟨48,2,⟨0,.right,.work 42,none⟩⟩,
  ⟨49,0,⟨0,.left,.work 0,none⟩⟩,
  ⟨49,1,⟨1,.left,.work 0,none⟩⟩,
  ⟨49,2,⟨2,.left,.work 0,none⟩⟩,
]
abbrev raw := ofEntries rows
abbrev V := system raw 0

def localDest : Destination → Bool
  | .work q => q < 50
  | .halt => false

set_option maxRecDepth 16000
set_option maxHeartbeats 32000000

theorem chart : UniqueKeys rows ∧ rows.length = 149 ∧
    (rows.flatMap fun e=>[e.read,e.arm.write]).eraseDups.length = 3 ∧
    (rows.map Entry.state).eraseDups.length = 50 ∧
    ((rows.filter (fun e=>e.arm.pre.isSome)).map (fun e=>(e.state,e.read,e.arm))) =
      [(32,1,⟨1,.right,.work 16,some 0⟩)] ∧
    (∀ e ∈ rows, e.state < 50 ∧ e.read < 3 ∧ e.arm.write < 3 ∧ localDest e.arm.next = true) := by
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

end Z2Pair50x3_149
#print axioms Z2Pair50x3_149.chart
#print axioms Z2Pair50x3_149.tiled
#print axioms Z2Pair50x3_149.aligned
#print axioms Z2Pair50x3_149.recurrenceAndPaid
