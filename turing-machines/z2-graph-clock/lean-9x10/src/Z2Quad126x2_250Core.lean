import Z2ClearCross


namespace Z2Quad126x2_250
open TMLib.Sparse TMLib.Stream Z2ClearCross

def code : Nat → Int → Nat
  | 0 => fun _ => 0
  | 1 => fun j => if j=0 then 1 else if j=1 then 1 else if j=2 then 1 else 1
  | 2 => fun j => if j=0 then 0 else if j=1 then 0 else if j=2 then 1 else 1
  | 3 => fun j => if j=0 then 0 else if j=1 then 1 else if j=2 then 1 else 1
  | 4 => fun j => if j=0 then 0 else if j=1 then 1 else if j=2 then 0 else 0
  | 5 => fun j => if j=0 then 0 else if j=1 then 0 else if j=2 then 0 else 1
  | 6 => fun j => if j=0 then 1 else if j=1 then 1 else if j=2 then 0 else 1
  | 7 => fun j => if j=0 then 0 else if j=1 then 1 else if j=2 then 0 else 1
  | 8 => fun j => if j=0 then 1 else if j=1 then 1 else if j=2 then 0 else 0
  | _ => fun _ => 0

def offset : Nat → Int
  | 1 | 2 | 4 | 6 | 7 | 8 => 3
  | _ => 0

def duration (q x : Nat) : Nat :=
  match 9*q+x with
  | 0 => 7
  | 1 => 13
  | 2 => 7
  | 4 => 10
  | 5 => 6
  | 6 => 9
  | 8 => 7
  | 9 => 4
  | 10 => 12
  | 11 => 12
  | 12 => 4
  | 13 => 10
  | 14 => 12
  | 15 => 12
  | 16 => 8
  | 17 => 10
  | 18 => 4
  | 19 => 4
  | 20 => 4
  | 21 => 12
  | 22 => 7
  | 23 => 6
  | 24 => 12
  | 25 => 8
  | 26 => 7
  | 27 => 7
  | 28 => 4
  | 29 => 4
  | 30 => 4
  | 31 => 6
  | 32 => 6
  | 33 => 6
  | 35 => 4
  | 36 => 12
  | 37 => 10
  | 38 => 10
  | 39 => 10
  | 40 => 4
  | 41 => 10
  | 42 => 10
  | 43 => 4
  | 44 => 10
  | 45 => 15
  | 46 => 4
  | 47 => 4
  | 48 => 7
  | 49 => 7
  | 50 => 4
  | 51 => 7
  | 52 => 7
  | 53 => 10
  | 54 => 4
  | 55 => 7
  | 56 => 7
  | 57 => 4
  | 58 => 7
  | 60 => 9
  | 61 => 4
  | 62 => 7
  | 63 => 4
  | 64 => 12
  | 66 => 6
  | 67 => 7
  | 68 => 10
  | 69 => 12
  | 70 => 4
  | 72 => 4
  | 73 => 10
  | 74 => 4
  | 75 => 10
  | 76 => 7
  | 77 => 6
  | 78 => 11
  | 79 => 6
  | 80 => 7
  | 81 => 7
  | 82 => 4
  | 83 => 10
  | 84 => 4
  | 85 => 7
  | 86 => 6
  | 87 => 7
  | 88 => 4
  | _ => 0

def layout : Layout := ⟨code,offset,duration⟩

def parent : List Entry := [
  ⟨0,0,⟨6,.right,.work 8,none⟩⟩,
  ⟨0,1,⟨4,.right,.work 7,none⟩⟩,
  ⟨0,2,⟨8,.right,.work 1,none⟩⟩,
  ⟨0,4,⟨3,.right,.work 0,none⟩⟩,
  ⟨0,5,⟨8,.right,.work 3,none⟩⟩,
  ⟨0,6,⟨1,.right,.work 6,none⟩⟩,
  ⟨0,8,⟨8,.right,.work 4,none⟩⟩,
  ⟨1,0,⟨1,.left,.work 2,none⟩⟩,
  ⟨1,1,⟨5,.right,.work 1,none⟩⟩,
  ⟨1,2,⟨7,.right,.work 1,none⟩⟩,
  ⟨1,3,⟨4,.left,.work 6,none⟩⟩,
  ⟨1,4,⟨2,.right,.work 1,none⟩⟩,
  ⟨1,5,⟨3,.right,.work 1,none⟩⟩,
  ⟨1,6,⟨0,.right,.work 1,none⟩⟩,
  ⟨1,7,⟨1,.left,.work 1,none⟩⟩,
  ⟨1,8,⟨1,.right,.work 1,none⟩⟩,
  ⟨2,0,⟨6,.left,.work 2,none⟩⟩,
  ⟨2,1,⟨8,.left,.work 2,none⟩⟩,
  ⟨2,2,⟨4,.left,.work 2,none⟩⟩,
  ⟨2,3,⟨5,.left,.work 2,none⟩⟩,
  ⟨2,4,⟨4,.right,.work 0,none⟩⟩,
  ⟨2,5,⟨1,.left,.work 2,none⟩⟩,
  ⟨2,6,⟨0,.right,.work 1,none⟩⟩,
  ⟨2,7,⟨2,.left,.work 2,none⟩⟩,
  ⟨2,8,⟨7,.right,.work 0,none⟩⟩,
  ⟨3,0,⟨5,.left,.work 8,none⟩⟩,
  ⟨3,1,⟨0,.right,.work 3,none⟩⟩,
  ⟨3,2,⟨3,.right,.work 3,none⟩⟩,
  ⟨3,3,⟨3,.right,.work 9,none⟩⟩,
  ⟨3,4,⟨4,.right,.work 5,none⟩⟩,
  ⟨3,5,⟨7,.right,.work 3,none⟩⟩,
  ⟨3,6,⟨5,.right,.work 3,none⟩⟩,
  ⟨3,8,⟨2,.right,.work 3,none⟩⟩,
  ⟨4,0,⟨5,.right,.work 1,none⟩⟩,
  ⟨4,1,⟨5,.right,.work 4,none⟩⟩,
  ⟨4,2,⟨7,.right,.work 4,none⟩⟩,
  ⟨4,3,⟨3,.left,.work 7,none⟩⟩,
  ⟨4,4,⟨0,.left,.work 4,none⟩⟩,
  ⟨4,5,⟨3,.right,.work 4,none⟩⟩,
  ⟨4,6,⟨6,.right,.work 4,none⟩⟩,
  ⟨4,7,⟨0,.left,.work 4,none⟩⟩,
  ⟨4,8,⟨1,.right,.work 4,none⟩⟩,
  ⟨5,0,⟨5,.right,.work 8,none⟩⟩,
  ⟨5,1,⟨0,.right,.work 5,none⟩⟩,
  ⟨5,2,⟨3,.right,.work 5,none⟩⟩,
  ⟨5,3,⟨0,.left,.work 1,none⟩⟩,
  ⟨5,4,⟨5,.left,.work 1,none⟩⟩,
  ⟨5,5,⟨7,.right,.work 5,none⟩⟩,
  ⟨5,6,⟨5,.right,.work 6,none⟩⟩,
  ⟨5,7,⟨5,.left,.work 8,none⟩⟩,
  ⟨5,8,⟨3,.right,.work 9,none⟩⟩,
  ⟨6,0,⟨1,.left,.work 6,none⟩⟩,
  ⟨6,1,⟨0,.right,.work 5,none⟩⟩,
  ⟨6,2,⟨2,.right,.work 9,none⟩⟩,
  ⟨6,3,⟨2,.left,.work 6,none⟩⟩,
  ⟨6,4,⟨4,.right,.work 9,none⟩⟩,
  ⟨6,6,⟨6,.right,.work 3,none⟩⟩,
  ⟨6,7,⟨5,.left,.work 6,none⟩⟩,
  ⟨6,8,⟨2,.right,.work 5,none⟩⟩,
  ⟨7,0,⟨0,.left,.work 4,none⟩⟩,
  ⟨7,1,⟨7,.right,.work 7,none⟩⟩,
  ⟨7,3,⟨2,.left,.work 7,none⟩⟩,
  ⟨7,4,⟨4,.left,.work 9,none⟩⟩,
  ⟨7,5,⟨3,.right,.work 7,none⟩⟩,
  ⟨7,6,⟨4,.right,.work 7,none⟩⟩,
  ⟨7,7,⟨7,.left,.work 7,none⟩⟩,
  ⟨8,0,⟨1,.left,.work 8,none⟩⟩,
  ⟨8,1,⟨4,.right,.work 2,none⟩⟩,
  ⟨8,2,⟨8,.left,.work 8,none⟩⟩,
  ⟨8,3,⟨2,.left,.work 8,none⟩⟩,
  ⟨8,4,⟨0,.right,.work 5,none⟩⟩,
  ⟨8,5,⟨6,.left,.work 8,none⟩⟩,
  ⟨8,6,⟨6,.left,.work 0,none⟩⟩,
  ⟨8,7,⟨5,.left,.work 8,none⟩⟩,
  ⟨8,8,⟨3,.right,.work 0,none⟩⟩,
  ⟨9,0,⟨3,.right,.work 4,none⟩⟩,
  ⟨9,1,⟨0,.right,.work 5,none⟩⟩,
  ⟨9,2,⟨2,.right,.work 5,none⟩⟩,
  ⟨9,3,⟨3,.right,.work 3,none⟩⟩,
  ⟨9,4,⟨4,.right,.work 6,some 0⟩⟩,
  ⟨9,5,⟨7,.right,.work 9,none⟩⟩,
  ⟨9,6,⟨5,.right,.work 6,none⟩⟩,
  ⟨9,7,⟨7,.right,.work 3,none⟩⟩,
]

def rows : List Entry := [
  ⟨0,0,⟨1,.right,.work 51,none⟩⟩,
  ⟨0,1,⟨1,.right,.work 52,none⟩⟩,
  ⟨1,0,⟨1,.left,.work 52,none⟩⟩,
  ⟨1,1,⟨0,.left,.work 54,none⟩⟩,
  ⟨2,0,⟨1,.left,.work 56,none⟩⟩,
  ⟨2,1,⟨0,.left,.work 57,none⟩⟩,
  ⟨3,0,⟨0,.right,.work 60,none⟩⟩,
  ⟨3,1,⟨0,.right,.work 5,none⟩⟩,
  ⟨4,0,⟨0,.left,.work 61,none⟩⟩,
  ⟨4,1,⟨0,.left,.work 62,none⟩⟩,
  ⟨5,0,⟨0,.right,.work 64,none⟩⟩,
  ⟨5,1,⟨0,.right,.work 31,none⟩⟩,
  ⟨6,0,⟨1,.left,.work 18,none⟩⟩,
  ⟨6,1,⟨1,.left,.work 65,none⟩⟩,
  ⟨7,0,⟨0,.left,.work 66,none⟩⟩,
  ⟨7,1,⟨1,.left,.work 67,none⟩⟩,
  ⟨8,0,⟨1,.left,.work 6,none⟩⟩,
  ⟨8,1,⟨0,.left,.work 68,none⟩⟩,
  ⟨9,0,⟨0,.right,.work 71,none⟩⟩,
  ⟨9,1,⟨0,.right,.work 31,none⟩⟩,
  ⟨10,0,⟨0,.right,.work 72,none⟩⟩,
  ⟨10,1,⟨0,.right,.work 66,none⟩⟩,
  ⟨11,0,⟨0,.right,.work 74,none⟩⟩,
  ⟨11,1,⟨1,.right,.work 74,none⟩⟩,
  ⟨12,0,⟨0,.right,.work 75,none⟩⟩,
  ⟨12,1,⟨0,.right,.work 76,none⟩⟩,
  ⟨13,0,⟨0,.right,.work 79,none⟩⟩,
  ⟨13,1,⟨1,.right,.work 79,none⟩⟩,
  ⟨14,0,⟨0,.right,.work 81,none⟩⟩,
  ⟨14,1,⟨1,.right,.work 82,none⟩⟩,
  ⟨15,0,⟨1,.left,.work 55,none⟩⟩,
  ⟨15,1,⟨0,.left,.work 83,none⟩⟩,
  ⟨16,0,⟨0,.right,.work 86,none⟩⟩,
  ⟨16,1,⟨1,.right,.work 86,none⟩⟩,
  ⟨17,0,⟨0,.right,.work 88,none⟩⟩,
  ⟨17,1,⟨1,.right,.work 81,none⟩⟩,
  ⟨18,0,⟨1,.left,.work 44,none⟩⟩,
  ⟨18,1,⟨0,.left,.work 89,none⟩⟩,
  ⟨19,0,⟨0,.right,.work 90,none⟩⟩,
  ⟨19,1,⟨1,.right,.work 90,none⟩⟩,
  ⟨20,0,⟨0,.right,.work 92,none⟩⟩,
  ⟨20,1,⟨1,.right,.work 92,none⟩⟩,
  ⟨21,0,⟨1,.left,.work 55,none⟩⟩,
  ⟨21,1,⟨0,.left,.work 94,none⟩⟩,
  ⟨22,0,⟨1,.left,.work 82,none⟩⟩,
  ⟨22,1,⟨1,.left,.work 97,none⟩⟩,
  ⟨23,0,⟨1,.left,.work 98,none⟩⟩,
  ⟨23,1,⟨0,.left,.work 99,none⟩⟩,
  ⟨24,0,⟨0,.left,.work 100,none⟩⟩,
  ⟨24,1,⟨0,.left,.work 78,none⟩⟩,
  ⟨25,0,⟨1,.left,.work 103,none⟩⟩,
  ⟨25,1,⟨1,.left,.work 100,none⟩⟩,
  ⟨26,0,⟨1,.right,.work 45,none⟩⟩,
  ⟨26,1,⟨0,.right,.work 101,none⟩⟩,
  ⟨27,0,⟨0,.right,.work 59,none⟩⟩,
  ⟨27,1,⟨1,.right,.work 59,none⟩⟩,
  ⟨28,0,⟨1,.left,.work 55,none⟩⟩,
  ⟨28,1,⟨0,.left,.work 26,none⟩⟩,
  ⟨29,0,⟨0,.right,.work 70,none⟩⟩,
  ⟨29,1,⟨1,.right,.work 105,none⟩⟩,
  ⟨30,0,⟨1,.left,.work 44,none⟩⟩,
  ⟨30,1,⟨0,.left,.work 106,none⟩⟩,
  ⟨31,0,⟨1,.right,.work 76,none⟩⟩,
  ⟨31,1,⟨0,.right,.work 37,none⟩⟩,
  ⟨32,0,⟨1,.right,.work 107,none⟩⟩,
  ⟨32,1,⟨1,.right,.work 96,none⟩⟩,
  ⟨33,0,⟨1,.left,.work 89,none⟩⟩,
  ⟨33,1,⟨0,.left,.work 108,none⟩⟩,
  ⟨34,0,⟨0,.right,.work 109,none⟩⟩,
  ⟨34,1,⟨0,.right,.work 95,none⟩⟩,
  ⟨35,0,⟨0,.right,.work 110,none⟩⟩,
  ⟨35,1,⟨0,.right,.work 111,none⟩⟩,
  ⟨36,0,⟨1,.left,.work 3,none⟩⟩,
  ⟨36,1,⟨1,.left,.work 113,none⟩⟩,
  ⟨37,0,⟨0,.right,.work 77,none⟩⟩,
  ⟨37,1,⟨0,.right,.work 3,none⟩⟩,
  ⟨38,0,⟨0,.left,.work 9,none⟩⟩,
  ⟨38,1,⟨0,.left,.work 114,none⟩⟩,
  ⟨39,0,⟨1,.right,.work 110,none⟩⟩,
  ⟨39,1,⟨0,.right,.work 115,none⟩⟩,
  ⟨40,0,⟨0,.right,.work 117,none⟩⟩,
  ⟨40,1,⟨0,.right,.work 3,none⟩⟩,
  ⟨41,0,⟨1,.right,.work 115,none⟩⟩,
  ⟨41,1,⟨1,.right,.work 116,none⟩⟩,
  ⟨42,0,⟨0,.left,.work 118,none⟩⟩,
  ⟨42,1,⟨0,.left,.work 14,none⟩⟩,
  ⟨43,0,⟨0,.left,.work 106,none⟩⟩,
  ⟨43,1,⟨0,.left,.work 42,none⟩⟩,
  ⟨44,0,⟨1,.left,.work 8,none⟩⟩,
  ⟨44,1,⟨1,.left,.work 83,none⟩⟩,
  ⟨45,0,⟨0,.left,.work 98,none⟩⟩,
  ⟨45,1,⟨0,.left,.work 97,none⟩⟩,
  ⟨46,0,⟨0,.left,.work 108,none⟩⟩,
  ⟨46,1,⟨1,.left,.work 119,none⟩⟩,
  ⟨47,0,⟨0,.left,.work 120,none⟩⟩,
  ⟨47,1,⟨1,.left,.work 120,none⟩⟩,
  ⟨48,0,⟨0,.right,.work 122,none⟩⟩,
  ⟨48,1,⟨1,.right,.work 122,none⟩⟩,
  ⟨49,0,⟨0,.left,.work 124,none⟩⟩,
  ⟨49,1,⟨1,.left,.work 124,none⟩⟩,
  ⟨50,0,⟨0,.right,.work 105,none⟩⟩,
  ⟨50,1,⟨1,.right,.work 105,none⟩⟩,
  ⟨51,0,⟨1,.right,.work 10,none⟩⟩,
  ⟨51,1,⟨1,.right,.work 53,none⟩⟩,
  ⟨52,0,⟨1,.left,.work 21,none⟩⟩,
  ⟨52,1,⟨1,.right,.work 12,none⟩⟩,
  ⟨53,0,⟨0,.right,.work 8,none⟩⟩,
  ⟨53,1,⟨1,.right,.work 8,none⟩⟩,
  ⟨54,0,⟨1,.right,.work 21,none⟩⟩,
  ⟨54,1,⟨0,.left,.work 22,none⟩⟩,
  ⟨55,0,⟨1,.left,.work 2,none⟩⟩,
  ⟨55,1,⟨1,.left,.work 24,none⟩⟩,
  ⟨56,0,⟨0,.left,.work 15,none⟩⟩,
  ⟨56,1,⟨0,.right,.work 76,none⟩⟩,
  ⟨57,0,⟨1,.right,.work 59,none⟩⟩,
  ⟨57,1,⟨0,.left,.work 25,none⟩⟩,
  ⟨58,0,⟨0,.left,.work 104,none⟩⟩,
  ⟨58,1,⟨1,.left,.work 28,none⟩⟩,
  ⟨59,0,⟨1,.left,.work 58,none⟩⟩,
  ⟨59,1,⟨1,.right,.work 5,none⟩⟩,
  ⟨60,0,⟨1,.right,.work 29,none⟩⟩,
  ⟨60,1,⟨1,.right,.work 32,none⟩⟩,
  ⟨61,0,⟨0,.left,.work 33,none⟩⟩,
  ⟨61,1,⟨1,.left,.work 35,none⟩⟩,
  ⟨62,0,⟨0,.left,.work 38,none⟩⟩,
  ⟨62,1,⟨0,.left,.work 63,none⟩⟩,
  ⟨63,0,⟨0,.left,.work 34,none⟩⟩,
  ⟨63,1,⟨1,.left,.work 34,none⟩⟩,
  ⟨64,0,⟨1,.right,.work 27,none⟩⟩,
  ⟨64,1,⟨0,.right,.work 41,none⟩⟩,
  ⟨65,0,⟨0,.left,.work 23,none⟩⟩,
  ⟨65,1,⟨1,.left,.work 45,none⟩⟩,
  ⟨66,0,⟨0,.left,.work 46,none⟩⟩,
  ⟨66,1,⟨0,.right,.work 16,none⟩⟩,
  ⟨67,0,⟨0,.left,.work 36,none⟩⟩,
  ⟨67,1,⟨1,.left,.work 61,none⟩⟩,
  ⟨68,0,⟨0,.right,.work 70,none⟩⟩,
  ⟨68,1,⟨0,.left,.work 18,none⟩⟩,
  ⟨69,0,⟨0,.left,.work 30,none⟩⟩,
  ⟨69,1,⟨1,.left,.work 49,none⟩⟩,
  ⟨70,0,⟨1,.left,.work 69,none⟩⟩,
  ⟨70,1,⟨1,.left,.work 50,none⟩⟩,
  ⟨71,0,⟨1,.right,.work 39,none⟩⟩,
  ⟨71,1,⟨1,.right,.work 50,none⟩⟩,
  ⟨72,0,⟨1,.right,.work 11,none⟩⟩,
  ⟨72,1,⟨1,.left,.work 73,none⟩⟩,
  ⟨73,0,⟨0,.right,.work 40,none⟩⟩,
  ⟨73,1,⟨0,.right,.work 96,none⟩⟩,
  ⟨74,0,⟨0,.right,.work 53,none⟩⟩,
  ⟨74,1,⟨1,.right,.work 53,none⟩⟩,
  ⟨75,0,⟨0,.right,.work 20,none⟩⟩,
  ⟨75,1,⟨1,.left,.work 78,none⟩⟩,
  ⟨76,0,⟨1,.right,.work 3,none⟩⟩,
  ⟨76,1,⟨0,.left,.work 56,none⟩⟩,
  ⟨77,0,⟨1,.left,.work 102,none⟩⟩,
  ⟨77,1,⟨1,.right,.work 19,none⟩⟩,
  ⟨78,0,⟨1,.right,.work 77,none⟩⟩,
  ⟨78,1,⟨0,.right,.work 101,none⟩⟩,
  ⟨79,0,⟨0,.right,.work 80,none⟩⟩,
  ⟨79,1,⟨1,.right,.work 80,none⟩⟩,
  ⟨80,0,⟨0,.right,.work 7,none⟩⟩,
  ⟨80,1,⟨1,.right,.work 7,none⟩⟩,
  ⟨81,0,⟨0,.right,.work 13,none⟩⟩,
  ⟨81,1,⟨1,.right,.work 0,none⟩⟩,
  ⟨82,0,⟨0,.right,.work 32,none⟩⟩,
  ⟨82,1,⟨1,.right,.work 16,none⟩⟩,
  ⟨83,0,⟨0,.right,.work 85,none⟩⟩,
  ⟨83,1,⟨0,.right,.work 84,none⟩⟩,
  ⟨84,0,⟨1,.right,.work 14,none⟩⟩,
  ⟨84,1,⟨0,.right,.work 27,none⟩⟩,
  ⟨85,0,⟨1,.right,.work 17,none⟩⟩,
  ⟨85,1,⟨1,.right,.work 26,none⟩⟩,
  ⟨86,0,⟨0,.right,.work 87,none⟩⟩,
  ⟨86,1,⟨1,.right,.work 87,none⟩⟩,
  ⟨87,0,⟨0,.right,.work 1,none⟩⟩,
  ⟨87,1,⟨1,.right,.work 1,none⟩⟩,
  ⟨88,0,⟨0,.right,.work 48,none⟩⟩,
  ⟨88,1,⟨0,.right,.work 0,none⟩⟩,
  ⟨89,0,⟨0,.right,.work 73,none⟩⟩,
  ⟨89,1,⟨0,.right,.work 85,none⟩⟩,
  ⟨90,0,⟨0,.right,.work 91,none⟩⟩,
  ⟨90,1,⟨1,.right,.work 91,none⟩⟩,
  ⟨91,0,⟨0,.right,.work 6,none⟩⟩,
  ⟨91,1,⟨1,.right,.work 6,none⟩⟩,
  ⟨92,0,⟨0,.right,.work 93,none⟩⟩,
  ⟨92,1,⟨1,.right,.work 93,none⟩⟩,
  ⟨93,0,⟨0,.right,.work 4,none⟩⟩,
  ⟨93,1,⟨1,.right,.work 4,none⟩⟩,
  ⟨94,0,⟨0,.right,.work 95,none⟩⟩,
  ⟨94,1,⟨1,.right,.work 84,none⟩⟩,
  ⟨95,0,⟨0,.right,.work 14,none⟩⟩,
  ⟨95,1,⟨0,.right,.work 35,none⟩⟩,
  ⟨96,0,⟨0,.right,.work 23,none⟩⟩,
  ⟨96,1,⟨1,.right,.work 9,none⟩⟩,
  ⟨97,0,⟨0,.left,.work 6,none⟩⟩,
  ⟨97,1,⟨0,.right,.work 73,none⟩⟩,
  ⟨98,0,⟨0,.right,.work 82,none⟩⟩,
  ⟨98,1,⟨0,.left,.work 2,none⟩⟩,
  ⟨99,0,⟨0,.left,.work 6,none⟩⟩,
  ⟨99,1,⟨1,.right,.work 60,none⟩⟩,
  ⟨100,0,⟨0,.right,.work 84,none⟩⟩,
  ⟨100,1,⟨1,.left,.work 2,none⟩⟩,
  ⟨101,0,⟨0,.right,.work 10,none⟩⟩,
  ⟨101,1,⟨0,.right,.work 9,none⟩⟩,
  ⟨102,0,⟨1,.left,.work 36,none⟩⟩,
  ⟨102,1,⟨1,.left,.work 1,none⟩⟩,
  ⟨103,0,⟨0,.left,.work 2,none⟩⟩,
  ⟨104,0,⟨0,.left,.work 26,none⟩⟩,
  ⟨104,1,⟨1,.left,.work 26,none⟩⟩,
  ⟨105,0,⟨0,.right,.work 19,some 0⟩⟩,
  ⟨105,1,⟨1,.right,.work 3,none⟩⟩,
  ⟨106,0,⟨0,.left,.work 8,none⟩⟩,
  ⟨106,1,⟨1,.right,.work 70,none⟩⟩,
  ⟨107,0,⟨1,.left,.work 37,none⟩⟩,
  ⟨107,1,⟨1,.right,.work 13,none⟩⟩,
  ⟨108,0,⟨0,.left,.work 4,none⟩⟩,
  ⟨108,1,⟨1,.right,.work 71,none⟩⟩,
  ⟨109,0,⟨1,.right,.work 35,none⟩⟩,
  ⟨109,1,⟨1,.right,.work 37,none⟩⟩,
  ⟨110,0,⟨1,.right,.work 20,none⟩⟩,
  ⟨110,1,⟨0,.left,.work 113,none⟩⟩,
  ⟨111,0,⟨1,.right,.work 9,none⟩⟩,
  ⟨111,1,⟨1,.right,.work 112,none⟩⟩,
  ⟨112,0,⟨0,.right,.work 42,none⟩⟩,
  ⟨112,1,⟨1,.right,.work 46,none⟩⟩,
  ⟨113,0,⟨0,.left,.work 7,none⟩⟩,
  ⟨113,1,⟨0,.right,.work 111,none⟩⟩,
  ⟨114,0,⟨0,.left,.work 4,none⟩⟩,
  ⟨114,1,⟨1,.right,.work 109,none⟩⟩,
  ⟨115,0,⟨1,.left,.work 43,none⟩⟩,
  ⟨115,1,⟨1,.left,.work 116,none⟩⟩,
  ⟨116,0,⟨1,.left,.work 25,none⟩⟩,
  ⟨116,1,⟨0,.left,.work 43,none⟩⟩,
  ⟨117,0,⟨1,.left,.work 115,none⟩⟩,
  ⟨117,1,⟨1,.right,.work 11,none⟩⟩,
  ⟨118,0,⟨0,.left,.work 1,none⟩⟩,
  ⟨119,0,⟨0,.left,.work 47,none⟩⟩,
  ⟨119,1,⟨0,.right,.work 107,none⟩⟩,
  ⟨120,0,⟨0,.left,.work 121,none⟩⟩,
  ⟨120,1,⟨1,.left,.work 121,none⟩⟩,
  ⟨121,0,⟨0,.left,.work 9,none⟩⟩,
  ⟨121,1,⟨1,.left,.work 9,none⟩⟩,
  ⟨122,0,⟨0,.right,.work 123,none⟩⟩,
  ⟨122,1,⟨1,.right,.work 123,none⟩⟩,
  ⟨123,0,⟨0,.right,.work 2,none⟩⟩,
  ⟨123,1,⟨1,.right,.work 2,none⟩⟩,
  ⟨124,0,⟨0,.left,.work 125,none⟩⟩,
  ⟨124,1,⟨1,.left,.work 125,none⟩⟩,
  ⟨125,0,⟨0,.left,.work 0,none⟩⟩,
  ⟨125,1,⟨1,.left,.work 0,none⟩⟩,
]
abbrev raw := ofEntries rows
abbrev V := system raw 0

def localDest : Destination → Bool
  | .work q => q < 126
  | .halt => false

set_option maxRecDepth 16000
set_option maxHeartbeats 32000000

theorem chart : UniqueKeys rows ∧ rows.length = 250 ∧
    (rows.flatMap fun e=>[e.read,e.arm.write]).eraseDups.length = 2 ∧
    (rows.map Entry.state).eraseDups.length = 126 ∧
    ((rows.filter (fun e=>e.arm.pre.isSome)).map (fun e=>(e.state,e.read,e.arm))) =
      [(105,0,⟨0,.right,.work 19,some 0⟩)] ∧
    (∀ e ∈ rows, e.state < 126 ∧ e.read < 2 ∧ e.arm.write < 2 ∧ localDest e.arm.next = true) := by
  unfold UniqueKeys
  decide +kernel

theorem coding : Well layout := by
  refine ⟨rfl,fun _ _ _ => rfl,?_⟩
  intro a j lo hi
  have small : ∀ x ∈ List.range 9, ∀ y ∈ List.range 4, layout.code x y < 2 := by decide
  by_cases lim : a < 9
  · have dig := small _ (List.mem_range.mpr lim) j.toNat (List.mem_range.mpr (by omega))
    rw [Int.toNat_of_nonneg lo] at dig
    exact dig
  · obtain ⟨k,rfl⟩ : ∃ k, a = k + 9 := ⟨a-9,by omega⟩
    exact Nat.zero_lt_succ _

private theorem combine {A B : List Entry}
    (u : Checks A raw layout) (v : Checks B raw layout) :
    Checks (A ++ B) raw layout := by
  intro e h
  rcases List.mem_append.mp h with l|r
  · exact u e l
  · exact v e r

private theorem batch0 : Checks ((parent.drop 0).take 4) raw layout := by
  decide +kernel

private theorem batch1 : Checks ((parent.drop 4).take 4) raw layout := by
  decide +kernel

private theorem batch2 : Checks ((parent.drop 8).take 4) raw layout := by
  decide +kernel

private theorem batch3 : Checks ((parent.drop 12).take 4) raw layout := by
  decide +kernel

private theorem batch4 : Checks ((parent.drop 16).take 4) raw layout := by
  decide +kernel

private theorem batch5 : Checks ((parent.drop 20).take 4) raw layout := by
  decide +kernel

private theorem batch6 : Checks ((parent.drop 24).take 4) raw layout := by
  decide +kernel

private theorem batch7 : Checks ((parent.drop 28).take 4) raw layout := by
  decide +kernel

private theorem batch8 : Checks ((parent.drop 32).take 4) raw layout := by
  decide +kernel

private theorem batch9 : Checks ((parent.drop 36).take 4) raw layout := by
  decide +kernel

private theorem batch10 : Checks ((parent.drop 40).take 4) raw layout := by
  decide +kernel

private theorem batch11 : Checks ((parent.drop 44).take 4) raw layout := by
  decide +kernel

private theorem batch12 : Checks ((parent.drop 48).take 4) raw layout := by
  decide +kernel

private theorem batch13 : Checks ((parent.drop 52).take 4) raw layout := by
  decide +kernel

private theorem batch14 : Checks ((parent.drop 56).take 4) raw layout := by
  decide +kernel

private theorem batch15 : Checks ((parent.drop 60).take 4) raw layout := by
  decide +kernel

private theorem batch16 : Checks ((parent.drop 64).take 4) raw layout := by
  decide +kernel

private theorem batch17 : Checks ((parent.drop 68).take 4) raw layout := by
  decide +kernel

private theorem batch18 : Checks ((parent.drop 72).take 4) raw layout := by
  decide +kernel

private theorem batch19 : Checks ((parent.drop 76).take 4) raw layout := by
  decide +kernel

private theorem batch20 : Checks ((parent.drop 80).take 3) raw layout := by
  decide +kernel

/-- All 83 source rows, every exterior crossing transparent on both digits. -/
theorem folded : Checks parent raw layout := by
  exact (combine batch0 (combine batch1 (combine batch2 (combine batch3 (combine batch4 (combine batch5 (combine batch6 (combine batch7 (combine batch8 (combine batch9 (combine batch10 (combine batch11 (combine batch12 (combine batch13 (combine batch14 (combine batch15 (combine batch16 (combine batch17 (combine batch18 (combine batch19 batch20))))))))))))))))))))

end Z2Quad126x2_250
#print axioms Z2Quad126x2_250.chart
#print axioms Z2Quad126x2_250.folded
