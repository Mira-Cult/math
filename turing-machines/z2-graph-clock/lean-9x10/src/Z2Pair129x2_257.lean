import Z2TwoCells
import Z2Pair51x3_150

namespace Z2Pair129x2_257
open TMLib.Sparse TMLib.Stream Z2TwoCells

def code : Nat → Bits
  | 0 => (0,0)
  | 1 => (1,1)
  | 2 => (0,1)
  | _ => (0,0)

def left : Nat → Bool
  | 0 | 3 | 5 | 9 | 10 | 11 | 12 | 13 | 14 | 16 | 17 | 19 | 20 | 26 | 27 | 29 | 31 | 32 | 34 | 37 | 39 | 40 | 41 | 48 | 50 => true
  | _ => false

def layout : Layout := ⟨2,code,left⟩

def rows : List Entry := [
  ⟨0,0,⟨1,.right,.work 51,none⟩⟩,
  ⟨0,1,⟨1,.right,.work 52,none⟩⟩,
  ⟨1,0,⟨1,.left,.work 54,none⟩⟩,
  ⟨1,1,⟨0,.left,.work 55,none⟩⟩,
  ⟨2,0,⟨1,.left,.work 57,none⟩⟩,
  ⟨2,1,⟨0,.left,.work 58,none⟩⟩,
  ⟨3,0,⟨0,.right,.work 59,none⟩⟩,
  ⟨3,1,⟨0,.right,.work 5,none⟩⟩,
  ⟨4,0,⟨0,.left,.work 52,none⟩⟩,
  ⟨4,1,⟨0,.left,.work 60,none⟩⟩,
  ⟨5,0,⟨0,.right,.work 62,none⟩⟩,
  ⟨5,1,⟨0,.right,.work 31,none⟩⟩,
  ⟨6,0,⟨1,.left,.work 8,none⟩⟩,
  ⟨6,1,⟨1,.left,.work 63,none⟩⟩,
  ⟨7,0,⟨0,.left,.work 64,none⟩⟩,
  ⟨7,1,⟨1,.left,.work 65,none⟩⟩,
  ⟨8,0,⟨1,.left,.work 44,none⟩⟩,
  ⟨8,1,⟨0,.left,.work 66,none⟩⟩,
  ⟨9,0,⟨0,.right,.work 69,none⟩⟩,
  ⟨9,1,⟨0,.right,.work 31,none⟩⟩,
  ⟨10,0,⟨0,.right,.work 70,none⟩⟩,
  ⟨10,1,⟨0,.right,.work 64,none⟩⟩,
  ⟨11,0,⟨0,.right,.work 72,none⟩⟩,
  ⟨11,1,⟨0,.right,.work 73,none⟩⟩,
  ⟨12,0,⟨0,.right,.work 74,none⟩⟩,
  ⟨12,1,⟨0,.right,.work 75,none⟩⟩,
  ⟨13,0,⟨0,.right,.work 78,none⟩⟩,
  ⟨13,1,⟨1,.right,.work 78,none⟩⟩,
  ⟨14,0,⟨0,.right,.work 80,none⟩⟩,
  ⟨14,1,⟨1,.right,.work 81,none⟩⟩,
  ⟨15,0,⟨1,.left,.work 56,none⟩⟩,
  ⟨15,1,⟨0,.left,.work 82,none⟩⟩,
  ⟨16,0,⟨0,.right,.work 85,none⟩⟩,
  ⟨16,1,⟨1,.right,.work 85,none⟩⟩,
  ⟨17,0,⟨0,.right,.work 87,none⟩⟩,
  ⟨17,1,⟨1,.right,.work 80,none⟩⟩,
  ⟨18,0,⟨1,.left,.work 6,none⟩⟩,
  ⟨18,1,⟨0,.left,.work 88,none⟩⟩,
  ⟨19,0,⟨0,.right,.work 89,none⟩⟩,
  ⟨19,1,⟨1,.right,.work 89,none⟩⟩,
  ⟨20,0,⟨0,.right,.work 91,none⟩⟩,
  ⟨20,1,⟨1,.right,.work 91,none⟩⟩,
  ⟨21,0,⟨1,.left,.work 56,none⟩⟩,
  ⟨21,1,⟨0,.left,.work 93,none⟩⟩,
  ⟨22,0,⟨1,.left,.work 93,none⟩⟩,
  ⟨22,1,⟨1,.left,.work 96,none⟩⟩,
  ⟨23,0,⟨1,.left,.work 97,none⟩⟩,
  ⟨23,1,⟨0,.left,.work 98,none⟩⟩,
  ⟨24,0,⟨0,.left,.work 99,none⟩⟩,
  ⟨24,1,⟨0,.left,.work 77,none⟩⟩,
  ⟨25,0,⟨1,.left,.work 102,none⟩⟩,
  ⟨25,1,⟨1,.left,.work 99,none⟩⟩,
  ⟨26,0,⟨1,.right,.work 45,none⟩⟩,
  ⟨26,1,⟨0,.right,.work 67,none⟩⟩,
  ⟨27,0,⟨0,.right,.work 103,none⟩⟩,
  ⟨27,1,⟨1,.right,.work 103,none⟩⟩,
  ⟨28,0,⟨1,.left,.work 56,none⟩⟩,
  ⟨28,1,⟨0,.left,.work 102,none⟩⟩,
  ⟨29,0,⟨0,.right,.work 68,none⟩⟩,
  ⟨29,1,⟨1,.right,.work 68,none⟩⟩,
  ⟨30,0,⟨1,.left,.work 6,none⟩⟩,
  ⟨30,1,⟨0,.left,.work 106,none⟩⟩,
  ⟨31,0,⟨1,.right,.work 75,none⟩⟩,
  ⟨31,1,⟨0,.right,.work 37,none⟩⟩,
  ⟨32,0,⟨1,.right,.work 107,none⟩⟩,
  ⟨32,1,⟨1,.right,.work 100,none⟩⟩,
  ⟨33,0,⟨1,.left,.work 88,none⟩⟩,
  ⟨33,1,⟨0,.left,.work 108,none⟩⟩,
  ⟨34,0,⟨0,.right,.work 109,none⟩⟩,
  ⟨34,1,⟨0,.right,.work 111,none⟩⟩,
  ⟨35,0,⟨0,.left,.work 111,none⟩⟩,
  ⟨35,1,⟨0,.left,.work 113,none⟩⟩,
  ⟨36,0,⟨1,.left,.work 3,none⟩⟩,
  ⟨36,1,⟨1,.left,.work 113,none⟩⟩,
  ⟨37,0,⟨0,.right,.work 76,none⟩⟩,
  ⟨37,1,⟨0,.right,.work 3,none⟩⟩,
  ⟨38,0,⟨0,.left,.work 9,none⟩⟩,
  ⟨38,1,⟨0,.left,.work 117,none⟩⟩,
  ⟨39,0,⟨1,.right,.work 112,none⟩⟩,
  ⟨39,1,⟨0,.right,.work 118,none⟩⟩,
  ⟨40,0,⟨0,.right,.work 120,none⟩⟩,
  ⟨40,1,⟨0,.right,.work 3,none⟩⟩,
  ⟨41,0,⟨1,.right,.work 118,none⟩⟩,
  ⟨41,1,⟨1,.right,.work 119,none⟩⟩,
  ⟨42,0,⟨0,.left,.work 121,none⟩⟩,
  ⟨42,1,⟨0,.left,.work 14,none⟩⟩,
  ⟨43,0,⟨0,.left,.work 106,none⟩⟩,
  ⟨43,1,⟨0,.left,.work 42,none⟩⟩,
  ⟨44,0,⟨1,.left,.work 18,none⟩⟩,
  ⟨44,1,⟨1,.left,.work 82,none⟩⟩,
  ⟨45,0,⟨0,.left,.work 97,none⟩⟩,
  ⟨45,1,⟨0,.left,.work 96,none⟩⟩,
  ⟨46,0,⟨0,.left,.work 108,none⟩⟩,
  ⟨46,1,⟨1,.left,.work 122,none⟩⟩,
  ⟨47,0,⟨0,.left,.work 123,none⟩⟩,
  ⟨47,1,⟨1,.left,.work 123,none⟩⟩,
  ⟨48,0,⟨0,.right,.work 125,none⟩⟩,
  ⟨48,1,⟨1,.right,.work 125,none⟩⟩,
  ⟨49,0,⟨0,.left,.work 127,none⟩⟩,
  ⟨49,1,⟨1,.left,.work 127,none⟩⟩,
  ⟨50,0,⟨0,.right,.work 128,none⟩⟩,
  ⟨50,1,⟨1,.right,.work 128,none⟩⟩,
  ⟨51,0,⟨1,.right,.work 10,none⟩⟩,
  ⟨51,1,⟨1,.right,.work 53,none⟩⟩,
  ⟨52,0,⟨0,.left,.work 33,none⟩⟩,
  ⟨52,1,⟨1,.right,.work 12,none⟩⟩,
  ⟨53,0,⟨0,.right,.work 8,none⟩⟩,
  ⟨53,1,⟨1,.right,.work 8,none⟩⟩,
  ⟨54,0,⟨1,.left,.work 21,none⟩⟩,
  ⟨54,1,⟨1,.left,.work 28,none⟩⟩,
  ⟨55,0,⟨1,.right,.work 21,none⟩⟩,
  ⟨55,1,⟨0,.left,.work 22,none⟩⟩,
  ⟨56,0,⟨1,.left,.work 2,none⟩⟩,
  ⟨56,1,⟨1,.left,.work 24,none⟩⟩,
  ⟨57,0,⟨0,.left,.work 15,none⟩⟩,
  ⟨57,1,⟨0,.right,.work 75,none⟩⟩,
  ⟨58,0,⟨1,.right,.work 1,none⟩⟩,
  ⟨58,1,⟨0,.left,.work 25,none⟩⟩,
  ⟨59,0,⟨1,.right,.work 29,none⟩⟩,
  ⟨59,1,⟨1,.right,.work 32,none⟩⟩,
  ⟨60,0,⟨0,.left,.work 38,none⟩⟩,
  ⟨60,1,⟨0,.left,.work 61,none⟩⟩,
  ⟨61,0,⟨0,.left,.work 34,none⟩⟩,
  ⟨61,1,⟨1,.left,.work 34,none⟩⟩,
  ⟨62,0,⟨1,.right,.work 27,none⟩⟩,
  ⟨62,1,⟨0,.right,.work 41,none⟩⟩,
  ⟨63,0,⟨0,.left,.work 23,none⟩⟩,
  ⟨63,1,⟨1,.left,.work 45,none⟩⟩,
  ⟨64,0,⟨0,.left,.work 46,none⟩⟩,
  ⟨64,1,⟨0,.right,.work 16,none⟩⟩,
  ⟨65,0,⟨0,.left,.work 36,none⟩⟩,
  ⟨65,1,⟨1,.left,.work 35,none⟩⟩,
  ⟨66,0,⟨0,.right,.work 68,none⟩⟩,
  ⟨66,1,⟨0,.left,.work 18,none⟩⟩,
  ⟨67,0,⟨0,.left,.work 30,none⟩⟩,
  ⟨67,1,⟨0,.right,.work 9,none⟩⟩,
  ⟨68,0,⟨1,.left,.work 67,none⟩⟩,
  ⟨68,1,⟨1,.right,.work 3,none⟩⟩,
  ⟨69,0,⟨1,.right,.work 39,none⟩⟩,
  ⟨69,1,⟨1,.right,.work 50,none⟩⟩,
  ⟨70,0,⟨1,.right,.work 11,none⟩⟩,
  ⟨70,1,⟨1,.left,.work 71,none⟩⟩,
  ⟨71,0,⟨0,.right,.work 40,none⟩⟩,
  ⟨71,1,⟨0,.right,.work 95,none⟩⟩,
  ⟨72,0,⟨0,.right,.work 53,none⟩⟩,
  ⟨72,1,⟨1,.right,.work 53,none⟩⟩,
  ⟨73,0,⟨0,.left,.work 0,none⟩⟩,
  ⟨73,1,⟨1,.left,.work 0,none⟩⟩,
  ⟨74,0,⟨0,.right,.work 20,none⟩⟩,
  ⟨74,1,⟨1,.left,.work 77,none⟩⟩,
  ⟨75,0,⟨1,.right,.work 3,none⟩⟩,
  ⟨75,1,⟨0,.left,.work 57,none⟩⟩,
  ⟨76,0,⟨1,.left,.work 101,none⟩⟩,
  ⟨76,1,⟨1,.right,.work 19,none⟩⟩,
  ⟨77,0,⟨1,.right,.work 76,none⟩⟩,
  ⟨77,1,⟨0,.right,.work 100,none⟩⟩,
  ⟨78,0,⟨0,.right,.work 79,none⟩⟩,
  ⟨78,1,⟨1,.right,.work 79,none⟩⟩,
  ⟨79,0,⟨0,.right,.work 7,none⟩⟩,
  ⟨79,1,⟨1,.right,.work 7,none⟩⟩,
  ⟨80,0,⟨0,.right,.work 13,none⟩⟩,
  ⟨80,1,⟨1,.right,.work 0,none⟩⟩,
  ⟨81,0,⟨0,.right,.work 32,none⟩⟩,
  ⟨81,1,⟨1,.right,.work 16,none⟩⟩,
  ⟨82,0,⟨0,.right,.work 84,none⟩⟩,
  ⟨82,1,⟨0,.right,.work 83,none⟩⟩,
  ⟨83,0,⟨1,.right,.work 14,none⟩⟩,
  ⟨83,1,⟨0,.right,.work 27,none⟩⟩,
  ⟨84,0,⟨1,.right,.work 17,none⟩⟩,
  ⟨84,1,⟨1,.right,.work 26,none⟩⟩,
  ⟨85,0,⟨0,.right,.work 86,none⟩⟩,
  ⟨85,1,⟨1,.right,.work 86,none⟩⟩,
  ⟨86,0,⟨0,.right,.work 1,none⟩⟩,
  ⟨86,1,⟨1,.right,.work 1,none⟩⟩,
  ⟨87,0,⟨0,.right,.work 48,none⟩⟩,
  ⟨87,1,⟨0,.right,.work 0,none⟩⟩,
  ⟨88,0,⟨0,.right,.work 71,none⟩⟩,
  ⟨88,1,⟨0,.right,.work 84,none⟩⟩,
  ⟨89,0,⟨0,.right,.work 90,none⟩⟩,
  ⟨89,1,⟨1,.right,.work 90,none⟩⟩,
  ⟨90,0,⟨0,.right,.work 6,none⟩⟩,
  ⟨90,1,⟨1,.right,.work 6,none⟩⟩,
  ⟨91,0,⟨0,.right,.work 92,none⟩⟩,
  ⟨91,1,⟨1,.right,.work 92,none⟩⟩,
  ⟨92,0,⟨0,.right,.work 4,none⟩⟩,
  ⟨92,1,⟨1,.right,.work 4,none⟩⟩,
  ⟨93,0,⟨0,.right,.work 94,none⟩⟩,
  ⟨93,1,⟨1,.right,.work 83,none⟩⟩,
  ⟨94,0,⟨0,.right,.work 14,none⟩⟩,
  ⟨94,1,⟨1,.right,.work 95,none⟩⟩,
  ⟨95,0,⟨0,.right,.work 23,none⟩⟩,
  ⟨95,1,⟨1,.right,.work 23,none⟩⟩,
  ⟨96,0,⟨0,.left,.work 6,none⟩⟩,
  ⟨96,1,⟨0,.right,.work 71,none⟩⟩,
  ⟨97,0,⟨0,.right,.work 81,none⟩⟩,
  ⟨97,1,⟨0,.left,.work 2,none⟩⟩,
  ⟨98,0,⟨0,.left,.work 6,none⟩⟩,
  ⟨98,1,⟨1,.right,.work 59,none⟩⟩,
  ⟨99,0,⟨0,.right,.work 83,none⟩⟩,
  ⟨99,1,⟨1,.left,.work 2,none⟩⟩,
  ⟨100,0,⟨0,.right,.work 10,none⟩⟩,
  ⟨100,1,⟨1,.right,.work 9,none⟩⟩,
  ⟨101,0,⟨1,.left,.work 36,none⟩⟩,
  ⟨101,1,⟨1,.left,.work 1,none⟩⟩,
  ⟨102,0,⟨0,.left,.work 2,none⟩⟩,
  ⟨102,1,⟨0,.right,.work 100,none⟩⟩,
  ⟨103,0,⟨1,.left,.work 105,none⟩⟩,
  ⟨103,1,⟨1,.right,.work 5,none⟩⟩,
  ⟨104,0,⟨0,.left,.work 26,none⟩⟩,
  ⟨104,1,⟨1,.left,.work 26,none⟩⟩,
  ⟨105,0,⟨0,.left,.work 104,none⟩⟩,
  ⟨105,1,⟨1,.left,.work 49,none⟩⟩,
  ⟨106,0,⟨0,.left,.work 8,none⟩⟩,
  ⟨106,1,⟨1,.right,.work 103,none⟩⟩,
  ⟨107,0,⟨1,.left,.work 40,none⟩⟩,
  ⟨107,1,⟨1,.right,.work 13,none⟩⟩,
  ⟨108,0,⟨0,.left,.work 4,none⟩⟩,
  ⟨108,1,⟨1,.right,.work 69,none⟩⟩,
  ⟨109,0,⟨1,.right,.work 110,none⟩⟩,
  ⟨109,1,⟨1,.right,.work 37,none⟩⟩,
  ⟨110,0,⟨0,.right,.work 35,none⟩⟩,
  ⟨110,1,⟨1,.right,.work 35,none⟩⟩,
  ⟨111,0,⟨0,.right,.work 112,none⟩⟩,
  ⟨111,1,⟨0,.right,.work 110,none⟩⟩,
  ⟨112,0,⟨1,.right,.work 20,none⟩⟩,
  ⟨112,1,⟨1,.left,.work 102,none⟩⟩,
  ⟨113,0,⟨0,.left,.work 7,none⟩⟩,
  ⟨113,1,⟨0,.right,.work 115,none⟩⟩,
  ⟨114,0,⟨0,.right,.work 46,none⟩⟩,
  ⟨114,1,⟨1,.right,.work 46,none⟩⟩,
  ⟨115,0,⟨1,.right,.work 114,none⟩⟩,
  ⟨115,1,⟨1,.right,.work 116,none⟩⟩,
  ⟨116,0,⟨0,.right,.work 42,none⟩⟩,
  ⟨116,1,⟨1,.right,.work 42,none⟩⟩,
  ⟨117,0,⟨0,.right,.work 46,none⟩⟩,
  ⟨117,1,⟨1,.right,.work 109,none⟩⟩,
  ⟨118,0,⟨1,.left,.work 43,none⟩⟩,
  ⟨118,1,⟨1,.left,.work 119,none⟩⟩,
  ⟨119,0,⟨1,.left,.work 25,none⟩⟩,
  ⟨119,1,⟨0,.left,.work 43,none⟩⟩,
  ⟨120,0,⟨1,.left,.work 118,none⟩⟩,
  ⟨120,1,⟨1,.right,.work 11,none⟩⟩,
  ⟨121,0,⟨0,.left,.work 1,none⟩⟩,
  ⟨122,0,⟨0,.left,.work 47,none⟩⟩,
  ⟨122,1,⟨0,.right,.work 107,none⟩⟩,
  ⟨123,0,⟨0,.left,.work 124,none⟩⟩,
  ⟨123,1,⟨1,.left,.work 124,none⟩⟩,
  ⟨124,0,⟨0,.left,.work 9,none⟩⟩,
  ⟨124,1,⟨1,.left,.work 9,none⟩⟩,
  ⟨125,0,⟨0,.right,.work 126,none⟩⟩,
  ⟨125,1,⟨1,.right,.work 126,none⟩⟩,
  ⟨126,0,⟨0,.right,.work 2,none⟩⟩,
  ⟨126,1,⟨1,.right,.work 2,none⟩⟩,
  ⟨127,0,⟨0,.left,.work 73,none⟩⟩,
  ⟨127,1,⟨1,.left,.work 73,none⟩⟩,
  ⟨128,0,⟨0,.right,.work 19,some 0⟩⟩,
  ⟨128,1,⟨1,.right,.work 3,none⟩⟩,
]
abbrev raw := ofEntries rows
abbrev V := system raw 0

def localDest : Destination → Bool
  | .work q => q < 129
  | .halt => false

set_option maxRecDepth 16000
set_option maxHeartbeats 32000000

theorem chart : UniqueKeys rows ∧ rows.length = 257 ∧
    (rows.flatMap fun e=>[e.read,e.arm.write]).eraseDups.length = 2 ∧
    (rows.map Entry.state).eraseDups.length = 129 ∧
    ((rows.filter (fun e=>e.arm.pre.isSome)).map (fun e=>(e.state,e.read,e.arm))) =
      [(128,0,⟨0,.right,.work 19,some 0⟩)] ∧
    (∀ e ∈ rows, e.state < 129 ∧ e.read < 2 ∧ e.arm.write < 2 ∧ localDest e.arm.next = true) := by
  unfold UniqueKeys
  decide

theorem coding : Well layout := by
  refine ⟨rfl,rfl,?_⟩
  intro x
  have small : ∀ i ∈ List.range 3,
      (layout.code i).1 < layout.count ∧ (layout.code i).2 < layout.count := by decide
  by_cases lim : x < 3
  · exact small x (List.mem_range.mpr lim)
  · obtain ⟨j,rfl⟩ : ∃ j, x = j + 3 := ⟨x-3,by omega⟩
    exact ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩

/-- Every issued logical arm has a bounded path, on all surrounding tape. -/
theorem tiled : Checks Z2Pair51x3_150.rows raw layout := by decide

theorem aligned (n : Nat) : ∃ t, 2*n ≤ t ∧ t ≤ 5*n ∧
    Aligned layout (Z2Pair51x3_150.V.run n) (V.run t) ∧
    V.emittedPrefix t = Z2Pair51x3_150.V.emittedPrefix n :=
  simulation coding tiled Z2Pair51x3_150.recurrenceAndPaid.2 n

/-- Composing the two independently certified block layers. -/
theorem chained (n : Nat) : ∃ u t, 4*n ≤ t ∧ t ≤ 25*n ∧
    Aligned Z2Pair51x3_150.layout (Z2NineInk83Final.V.run n) (Z2Pair51x3_150.V.run u) ∧
    Aligned layout (Z2Pair51x3_150.V.run u) (V.run t) ∧
    V.emittedPrefix t = Z2NineInk83Final.V.emittedPrefix n := by
  obtain ⟨u,h,i,r,x⟩ := Z2Pair51x3_150.aligned n
  obtain ⟨t,a,b,s,y⟩ := aligned u
  exact ⟨u,t,by omega,by omega,r,s,y.trans x⟩

theorem recurrenceAndPaid : PRE0Recurs V ∧ ∀ n, Paid raw (V.run n) :=
  recurrence coding tiled Z2Pair51x3_150.recurrenceAndPaid

end Z2Pair129x2_257
#print axioms Z2Pair129x2_257.chart
#print axioms Z2Pair129x2_257.tiled
#print axioms Z2Pair129x2_257.aligned
#print axioms Z2Pair129x2_257.recurrenceAndPaid
#print axioms Z2Pair129x2_257.chained
