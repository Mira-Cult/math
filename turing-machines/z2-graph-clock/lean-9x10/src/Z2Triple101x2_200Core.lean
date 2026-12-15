import Z2BinaryBlock


namespace Z2Triple101x2_200
open TMLib.Sparse TMLib.Stream Z2BinaryBlock

def code : Nat → Int → Nat
  | 0 => fun _ => 0
  | 1 => fun j => if j=0 then 0 else if j=1 then 1 else 0
  | 2 => fun j => if j=0 then 1 else if j=1 then 0 else 1
  | 3 => fun j => if j=0 then 1 else if j=1 then 1 else 1
  | 4 => fun j => if j=0 then 1 else if j=1 then 1 else 0
  | 5 => fun j => if j=0 then 0 else if j=1 then 1 else 1
  | 6 => fun j => if j=0 then 1 else if j=1 then 0 else 0
  | 7 => fun j => if j=0 then 0 else if j=1 then 0 else 1
  | _ => fun _ => 0

def offset : Nat → Int
  | 2 | 4 | 6 | 8 => 2
  | _ => 0

def duration (q x : Nat) : Nat :=
  match 8*q+x with
  | 0 => 9
  | 1 => 7
  | 2 => 7
  | 3 => 7
  | 4 => 3
  | 5 => 7
  | 6 => 3
  | 7 => 3
  | 8 => 5
  | 9 => 3
  | 10 => 7
  | 11 => 7
  | 12 => 3
  | 13 => 5
  | 14 => 3
  | 15 => 5
  | 16 => 5
  | 17 => 5
  | 18 => 3
  | 19 => 5
  | 20 => 5
  | 21 => 3
  | 23 => 5
  | 24 => 3
  | 25 => 3
  | 26 => 3
  | 27 => 5
  | 28 => 5
  | 29 => 5
  | 30 => 3
  | 32 => 5
  | 33 => 7
  | 34 => 7
  | 35 => 5
  | 36 => 7
  | 37 => 3
  | 38 => 7
  | 39 => 5
  | 40 => 5
  | 41 => 3
  | 42 => 3
  | 43 => 3
  | 44 => 7
  | 45 => 5
  | 46 => 5
  | 47 => 3
  | 48 => 3
  | 49 => 5
  | 50 => 5
  | 51 => 5
  | 52 => 3
  | 53 => 3
  | 54 => 5
  | 55 => 3
  | 56 => 5
  | 57 => 3
  | 58 => 3
  | 59 => 3
  | 60 => 3
  | 61 => 7
  | 62 => 3
  | 63 => 7
  | 64 => 9
  | 65 => 5
  | 66 => 3
  | 67 => 5
  | 68 => 3
  | 69 => 3
  | 70 => 3
  | 71 => 5
  | 72 => 7
  | 73 => 3
  | 74 => 3
  | 75 => 3
  | 76 => 7
  | 78 => 5
  | 80 => 3
  | 81 => 3
  | 82 => 3
  | 83 => 7
  | 84 => 3
  | 85 => 5
  | 86 => 5
  | 87 => 7
  | 88 => 5
  | 89 => 7
  | 90 => 5
  | 91 => 3
  | 92 => 7
  | 93 => 3
  | 94 => 3
  | 95 => 3
  | _ => 0

def layout : Layout := ⟨3, 11, by decide, code, offset, duration⟩

def parent : List Entry := [
  ⟨0,0,⟨2,.right,.work 8,none⟩⟩,
  ⟨0,1,⟨5,.left,.work 0,none⟩⟩,
  ⟨0,2,⟨1,.left,.work 0,none⟩⟩,
  ⟨0,3,⟨6,.left,.work 0,none⟩⟩,
  ⟨0,4,⟨0,.right,.work 11,none⟩⟩,
  ⟨0,5,⟨2,.left,.work 0,none⟩⟩,
  ⟨0,6,⟨0,.right,.work 10,none⟩⟩,
  ⟨0,7,⟨7,.right,.work 3,none⟩⟩,
  ⟨1,0,⟨7,.right,.work 2,none⟩⟩,
  ⟨1,1,⟨1,.right,.work 7,none⟩⟩,
  ⟨1,2,⟨4,.left,.work 0,none⟩⟩,
  ⟨1,3,⟨4,.left,.work 1,none⟩⟩,
  ⟨1,4,⟨2,.right,.work 7,none⟩⟩,
  ⟨1,5,⟨5,.left,.work 2,none⟩⟩,
  ⟨1,6,⟨3,.right,.work 1,none⟩⟩,
  ⟨1,7,⟨1,.left,.work 8,none⟩⟩,
  ⟨2,0,⟨3,.right,.work 5,none⟩⟩,
  ⟨2,1,⟨1,.right,.work 1,none⟩⟩,
  ⟨2,2,⟨4,.left,.work 2,none⟩⟩,
  ⟨2,3,⟨6,.left,.work 2,none⟩⟩,
  ⟨2,4,⟨3,.right,.work 3,none⟩⟩,
  ⟨2,5,⟨1,.left,.work 2,none⟩⟩,
  ⟨2,7,⟨7,.right,.work 1,none⟩⟩,
  ⟨3,0,⟨5,.right,.work 0,none⟩⟩,
  ⟨3,1,⟨0,.right,.work 0,none⟩⟩,
  ⟨3,2,⟨1,.right,.work 7,none⟩⟩,
  ⟨3,3,⟨1,.right,.work 9,none⟩⟩,
  ⟨3,4,⟨7,.right,.work 4,none⟩⟩,
  ⟨3,5,⟨5,.right,.work 3,none⟩⟩,
  ⟨3,6,⟨1,.right,.work 5,none⟩⟩,
  ⟨4,0,⟨0,.left,.work 10,none⟩⟩,
  ⟨4,1,⟨7,.right,.work 4,none⟩⟩,
  ⟨4,2,⟨2,.right,.work 2,none⟩⟩,
  ⟨4,3,⟨0,.left,.work 4,none⟩⟩,
  ⟨4,4,⟨3,.right,.work 4,none⟩⟩,
  ⟨4,5,⟨1,.left,.work 4,none⟩⟩,
  ⟨4,6,⟨5,.right,.work 4,none⟩⟩,
  ⟨4,7,⟨0,.left,.work 11,none⟩⟩,
  ⟨5,0,⟨4,.left,.work 6,none⟩⟩,
  ⟨5,1,⟨5,.right,.work 5,none⟩⟩,
  ⟨5,2,⟨4,.right,.work 5,none⟩⟩,
  ⟨5,3,⟨6,.right,.work 5,none⟩⟩,
  ⟨5,4,⟨7,.right,.work 5,none⟩⟩,
  ⟨5,5,⟨0,.right,.work 5,none⟩⟩,
  ⟨5,6,⟨2,.right,.work 5,none⟩⟩,
  ⟨5,7,⟨5,.right,.work 3,none⟩⟩,
  ⟨6,0,⟨5,.left,.work 6,none⟩⟩,
  ⟨6,1,⟨3,.right,.work 3,none⟩⟩,
  ⟨6,2,⟨6,.left,.work 6,none⟩⟩,
  ⟨6,3,⟨5,.right,.work 5,none⟩⟩,
  ⟨6,4,⟨2,.left,.work 6,none⟩⟩,
  ⟨6,5,⟨1,.left,.work 6,none⟩⟩,
  ⟨6,6,⟨3,.left,.work 6,none⟩⟩,
  ⟨6,7,⟨4,.left,.work 6,none⟩⟩,
  ⟨7,0,⟨6,.left,.work 8,none⟩⟩,
  ⟨7,1,⟨5,.right,.work 7,none⟩⟩,
  ⟨7,2,⟨4,.right,.work 7,none⟩⟩,
  ⟨7,3,⟨6,.right,.work 7,none⟩⟩,
  ⟨7,4,⟨2,.right,.work 7,none⟩⟩,
  ⟨7,5,⟨6,.left,.work 1,none⟩⟩,
  ⟨7,6,⟨3,.right,.work 7,none⟩⟩,
  ⟨7,7,⟨0,.left,.work 1,none⟩⟩,
  ⟨8,0,⟨4,.left,.work 1,none⟩⟩,
  ⟨8,1,⟨5,.right,.work 3,none⟩⟩,
  ⟨8,2,⟨4,.left,.work 8,none⟩⟩,
  ⟨8,3,⟨6,.left,.work 8,none⟩⟩,
  ⟨8,4,⟨2,.left,.work 8,none⟩⟩,
  ⟨8,5,⟨1,.left,.work 8,none⟩⟩,
  ⟨8,6,⟨3,.left,.work 8,none⟩⟩,
  ⟨8,7,⟨2,.right,.work 7,none⟩⟩,
  ⟨9,0,⟨7,.right,.work 5,none⟩⟩,
  ⟨9,1,⟨3,.right,.work 9,none⟩⟩,
  ⟨9,2,⟨4,.right,.work 9,none⟩⟩,
  ⟨9,3,⟨6,.right,.work 9,none⟩⟩,
  ⟨9,4,⟨7,.right,.work 9,none⟩⟩,
  ⟨9,6,⟨2,.right,.work 9,none⟩⟩,
  ⟨10,0,⟨7,.right,.work 7,none⟩⟩,
  ⟨10,1,⟨7,.right,.work 0,none⟩⟩,
  ⟨10,2,⟨4,.right,.work 10,none⟩⟩,
  ⟨10,3,⟨0,.left,.work 10,none⟩⟩,
  ⟨10,4,⟨2,.right,.work 11,none⟩⟩,
  ⟨10,5,⟨7,.left,.work 4,none⟩⟩,
  ⟨10,6,⟨6,.right,.work 11,none⟩⟩,
  ⟨10,7,⟨0,.left,.work 10,none⟩⟩,
  ⟨11,0,⟨7,.right,.work 8,none⟩⟩,
  ⟨11,1,⟨7,.right,.work 0,none⟩⟩,
  ⟨11,2,⟨4,.right,.work 11,none⟩⟩,
  ⟨11,3,⟨3,.right,.work 10,none⟩⟩,
  ⟨11,4,⟨2,.right,.work 11,none⟩⟩,
  ⟨11,5,⟨5,.right,.work 10,none⟩⟩,
  ⟨11,6,⟨3,.right,.work 11,none⟩⟩,
  ⟨11,7,⟨7,.right,.work 1,some 0⟩⟩
]

def rows : List Entry := [
  ⟨0,0,⟨0,.right,.work 12,none⟩⟩,
  ⟨0,1,⟨0,.right,.work 25,none⟩⟩,
  ⟨1,0,⟨0,.right,.work 30,none⟩⟩,
  ⟨1,1,⟨1,.right,.work 35,none⟩⟩,
  ⟨2,0,⟨1,.left,.work 45,none⟩⟩,
  ⟨2,1,⟨0,.left,.work 42,none⟩⟩,
  ⟨3,0,⟨0,.right,.work 52,none⟩⟩,
  ⟨3,1,⟨0,.right,.work 55,none⟩⟩,
  ⟨4,0,⟨0,.left,.work 63,none⟩⟩,
  ⟨4,1,⟨0,.left,.work 67,none⟩⟩,
  ⟨5,0,⟨0,.right,.work 62,none⟩⟩,
  ⟨5,1,⟨1,.right,.work 75,none⟩⟩,
  ⟨6,0,⟨1,.left,.work 78,none⟩⟩,
  ⟨6,1,⟨0,.left,.work 81,none⟩⟩,
  ⟨7,0,⟨0,.right,.work 83,none⟩⟩,
  ⟨7,1,⟨1,.right,.work 86,none⟩⟩,
  ⟨8,0,⟨1,.left,.work 90,none⟩⟩,
  ⟨8,1,⟨0,.left,.work 93,none⟩⟩,
  ⟨9,0,⟨1,.right,.work 47,none⟩⟩,
  ⟨9,1,⟨1,.right,.work 59,none⟩⟩,
  ⟨10,0,⟨0,.right,.work 94,none⟩⟩,
  ⟨10,1,⟨1,.right,.work 96,none⟩⟩,
  ⟨11,0,⟨0,.right,.work 17,none⟩⟩,
  ⟨11,1,⟨1,.right,.work 100,none⟩⟩,
  ⟨12,0,⟨0,.right,.work 13,none⟩⟩,
  ⟨12,1,⟨0,.right,.work 20,none⟩⟩,
  ⟨13,0,⟨0,.left,.work 19,none⟩⟩,
  ⟨13,1,⟨1,.right,.work 3,none⟩⟩,
  ⟨14,0,⟨0,.right,.work 8,none⟩⟩,
  ⟨14,1,⟨1,.right,.work 8,none⟩⟩,
  ⟨15,0,⟨0,.right,.work 14,none⟩⟩,
  ⟨15,1,⟨1,.right,.work 14,none⟩⟩,
  ⟨16,0,⟨1,.right,.work 15,none⟩⟩,
  ⟨16,1,⟨1,.right,.work 1,some 0⟩⟩,
  ⟨17,0,⟨0,.right,.work 16,none⟩⟩,
  ⟨17,1,⟨1,.right,.work 99,none⟩⟩,
  ⟨18,0,⟨1,.right,.work 17,none⟩⟩,
  ⟨18,1,⟨1,.left,.work 22,none⟩⟩,
  ⟨19,0,⟨0,.left,.work 18,none⟩⟩,
  ⟨19,1,⟨1,.left,.work 73,none⟩⟩,
  ⟨20,0,⟨1,.left,.work 24,none⟩⟩,
  ⟨20,1,⟨1,.left,.work 29,none⟩⟩,
  ⟨21,0,⟨0,.left,.work 0,none⟩⟩,
  ⟨21,1,⟨1,.left,.work 0,none⟩⟩,
  ⟨22,0,⟨0,.left,.work 21,none⟩⟩,
  ⟨22,1,⟨1,.left,.work 21,none⟩⟩,
  ⟨23,0,⟨0,.left,.work 22,none⟩⟩,
  ⟨23,1,⟨1,.left,.work 40,none⟩⟩,
  ⟨24,0,⟨1,.left,.work 23,none⟩⟩,
  ⟨24,1,⟨0,.left,.work 88,none⟩⟩,
  ⟨25,0,⟨0,.right,.work 26,none⟩⟩,
  ⟨25,1,⟨0,.right,.work 27,none⟩⟩,
  ⟨26,0,⟨0,.right,.work 10,none⟩⟩,
  ⟨26,1,⟨0,.left,.work 24,none⟩⟩,
  ⟨27,0,⟨0,.right,.work 11,none⟩⟩,
  ⟨27,1,⟨0,.left,.work 29,none⟩⟩,
  ⟨28,0,⟨1,.left,.work 22,none⟩⟩,
  ⟨28,1,⟨0,.left,.work 66,none⟩⟩,
  ⟨29,0,⟨0,.left,.work 28,none⟩⟩,
  ⟨29,1,⟨1,.right,.work 27,none⟩⟩,
  ⟨30,0,⟨0,.right,.work 31,none⟩⟩,
  ⟨30,1,⟨1,.right,.work 34,none⟩⟩,
  ⟨31,0,⟨1,.right,.work 33,none⟩⟩,
  ⟨31,1,⟨0,.left,.work 44,none⟩⟩,
  ⟨32,0,⟨0,.right,.work 2,none⟩⟩,
  ⟨32,1,⟨1,.right,.work 2,none⟩⟩,
  ⟨33,0,⟨0,.right,.work 32,none⟩⟩,
  ⟨33,1,⟨1,.right,.work 32,none⟩⟩,
  ⟨34,0,⟨0,.right,.work 7,none⟩⟩,
  ⟨34,1,⟨1,.left,.work 42,none⟩⟩,
  ⟨35,0,⟨1,.right,.work 36,none⟩⟩,
  ⟨35,1,⟨0,.right,.work 38,none⟩⟩,
  ⟨36,0,⟨1,.right,.work 1,none⟩⟩,
  ⟨36,1,⟨0,.left,.work 37,none⟩⟩,
  ⟨37,0,⟨1,.left,.work 2,none⟩⟩,
  ⟨37,1,⟨1,.left,.work 18,none⟩⟩,
  ⟨38,0,⟨1,.right,.work 7,none⟩⟩,
  ⟨38,1,⟨0,.left,.work 24,none⟩⟩,
  ⟨39,0,⟨0,.left,.work 1,none⟩⟩,
  ⟨39,1,⟨1,.left,.work 1,none⟩⟩,
  ⟨40,0,⟨0,.left,.work 39,none⟩⟩,
  ⟨40,1,⟨1,.left,.work 39,none⟩⟩,
  ⟨41,0,⟨0,.left,.work 2,none⟩⟩,
  ⟨41,1,⟨0,.right,.work 36,none⟩⟩,
  ⟨42,0,⟨1,.left,.work 50,none⟩⟩,
  ⟨42,1,⟨1,.left,.work 41,none⟩⟩,
  ⟨43,0,⟨0,.left,.work 8,none⟩⟩,
  ⟨43,1,⟨1,.right,.work 90,none⟩⟩,
  ⟨44,0,⟨1,.left,.work 43,none⟩⟩,
  ⟨44,1,⟨0,.right,.work 1,none⟩⟩,
  ⟨45,0,⟨1,.left,.work 9,none⟩⟩,
  ⟨45,1,⟨1,.left,.work 48,none⟩⟩,
  ⟨46,0,⟨1,.right,.work 9,none⟩⟩,
  ⟨46,1,⟨1,.right,.work 5,none⟩⟩,
  ⟨47,0,⟨0,.right,.work 76,none⟩⟩,
  ⟨47,1,⟨1,.right,.work 46,none⟩⟩,
  ⟨48,0,⟨0,.right,.work 49,none⟩⟩,
  ⟨48,1,⟨1,.right,.work 51,none⟩⟩,
  ⟨49,0,⟨0,.right,.work 57,none⟩⟩,
  ⟨49,1,⟨1,.right,.work 44,none⟩⟩,
  ⟨50,0,⟨0,.right,.work 41,none⟩⟩,
  ⟨50,1,⟨1,.left,.work 2,none⟩⟩,
  ⟨51,0,⟨1,.right,.work 57,none⟩⟩,
  ⟨51,1,⟨1,.right,.work 13,none⟩⟩,
  ⟨52,0,⟨1,.right,.work 53,none⟩⟩,
  ⟨52,1,⟨0,.right,.work 54,none⟩⟩,
  ⟨53,0,⟨1,.right,.work 0,none⟩⟩,
  ⟨53,1,⟨1,.left,.work 77,none⟩⟩,
  ⟨54,0,⟨0,.right,.work 0,none⟩⟩,
  ⟨54,1,⟨1,.left,.work 62,none⟩⟩,
  ⟨55,0,⟨1,.right,.work 56,none⟩⟩,
  ⟨55,1,⟨0,.right,.work 57,none⟩⟩,
  ⟨56,0,⟨0,.right,.work 5,none⟩⟩,
  ⟨56,1,⟨0,.right,.work 7,none⟩⟩,
  ⟨57,0,⟨1,.right,.work 61,none⟩⟩,
  ⟨57,1,⟨1,.left,.work 59,none⟩⟩,
  ⟨58,0,⟨0,.left,.work 77,none⟩⟩,
  ⟨58,1,⟨0,.right,.work 9,none⟩⟩,
  ⟨59,0,⟨1,.right,.work 58,none⟩⟩,
  ⟨59,1,⟨0,.right,.work 58,none⟩⟩,
  ⟨60,0,⟨0,.right,.work 4,none⟩⟩,
  ⟨60,1,⟨1,.right,.work 4,none⟩⟩,
  ⟨61,0,⟨0,.right,.work 60,none⟩⟩,
  ⟨61,1,⟨1,.right,.work 60,none⟩⟩,
  ⟨62,0,⟨1,.right,.work 13,none⟩⟩,
  ⟨62,1,⟨1,.right,.work 74,none⟩⟩,
  ⟨63,0,⟨0,.left,.work 64,none⟩⟩,
  ⟨63,1,⟨0,.left,.work 48,none⟩⟩,
  ⟨64,0,⟨0,.left,.work 66,none⟩⟩,
  ⟨64,1,⟨0,.right,.work 51,none⟩⟩,
  ⟨65,0,⟨0,.left,.work 10,none⟩⟩,
  ⟨65,1,⟨1,.left,.work 10,none⟩⟩,
  ⟨66,0,⟨0,.left,.work 65,none⟩⟩,
  ⟨66,1,⟨1,.left,.work 65,none⟩⟩,
  ⟨67,0,⟨0,.left,.work 68,none⟩⟩,
  ⟨67,1,⟨1,.left,.work 69,none⟩⟩,
  ⟨68,0,⟨0,.left,.work 72,none⟩⟩,
  ⟨68,1,⟨1,.right,.work 30,none⟩⟩,
  ⟨69,0,⟨0,.left,.work 4,none⟩⟩,
  ⟨69,1,⟨0,.right,.work 70,none⟩⟩,
  ⟨70,0,⟨0,.right,.work 46,none⟩⟩,
  ⟨70,1,⟨0,.left,.work 69,none⟩⟩,
  ⟨71,0,⟨0,.left,.work 11,none⟩⟩,
  ⟨71,1,⟨1,.left,.work 11,none⟩⟩,
  ⟨72,0,⟨0,.left,.work 71,none⟩⟩,
  ⟨72,1,⟨1,.left,.work 71,none⟩⟩,
  ⟨73,0,⟨1,.left,.work 6,none⟩⟩,
  ⟨73,1,⟨1,.right,.work 78,none⟩⟩,
  ⟨74,0,⟨1,.right,.work 5,none⟩⟩,
  ⟨74,1,⟨1,.left,.work 75,none⟩⟩,
  ⟨75,0,⟨1,.right,.work 76,none⟩⟩,
  ⟨75,1,⟨0,.right,.work 76,none⟩⟩,
  ⟨76,0,⟨1,.left,.work 77,none⟩⟩,
  ⟨76,1,⟨0,.right,.work 5,none⟩⟩,
  ⟨77,0,⟨0,.left,.work 69,none⟩⟩,
  ⟨77,1,⟨0,.right,.work 46,none⟩⟩,
  ⟨78,0,⟨1,.left,.work 79,none⟩⟩,
  ⟨78,1,⟨0,.left,.work 80,none⟩⟩,
  ⟨79,0,⟨0,.left,.work 6,none⟩⟩,
  ⟨79,1,⟨0,.right,.work 19,none⟩⟩,
  ⟨80,0,⟨1,.right,.work 62,none⟩⟩,
  ⟨80,1,⟨1,.left,.work 6,none⟩⟩,
  ⟨81,0,⟨1,.left,.work 73,none⟩⟩,
  ⟨81,1,⟨1,.left,.work 82,none⟩⟩,
  ⟨82,0,⟨0,.left,.work 6,none⟩⟩,
  ⟨82,1,⟨0,.right,.work 62,none⟩⟩,
  ⟨83,0,⟨1,.right,.work 84,none⟩⟩,
  ⟨83,1,⟨1,.right,.work 38,none⟩⟩,
  ⟨84,0,⟨0,.left,.work 84,none⟩⟩,
  ⟨84,1,⟨0,.left,.work 85,none⟩⟩,
  ⟨85,0,⟨1,.left,.work 8,none⟩⟩,
  ⟨85,1,⟨0,.left,.work 89,none⟩⟩,
  ⟨86,0,⟨1,.right,.work 87,none⟩⟩,
  ⟨86,1,⟨0,.right,.work 87,none⟩⟩,
  ⟨87,0,⟨1,.right,.work 7,none⟩⟩,
  ⟨87,1,⟨0,.right,.work 7,none⟩⟩,
  ⟨88,0,⟨1,.left,.work 40,none⟩⟩,
  ⟨89,0,⟨0,.left,.work 40,none⟩⟩,
  ⟨90,0,⟨1,.left,.work 91,none⟩⟩,
  ⟨90,1,⟨0,.left,.work 92,none⟩⟩,
  ⟨91,0,⟨1,.right,.work 35,none⟩⟩,
  ⟨91,1,⟨1,.left,.work 8,none⟩⟩,
  ⟨92,0,⟨0,.right,.work 62,none⟩⟩,
  ⟨92,1,⟨1,.left,.work 8,none⟩⟩,
  ⟨93,0,⟨1,.left,.work 91,none⟩⟩,
  ⟨93,1,⟨1,.left,.work 43,none⟩⟩,
  ⟨94,0,⟨0,.right,.work 95,none⟩⟩,
  ⟨94,1,⟨0,.right,.work 53,none⟩⟩,
  ⟨95,0,⟨1,.right,.work 7,none⟩⟩,
  ⟨95,1,⟨0,.left,.work 63,none⟩⟩,
  ⟨96,0,⟨1,.right,.work 97,none⟩⟩,
  ⟨96,1,⟨0,.right,.work 98,none⟩⟩,
  ⟨97,0,⟨0,.left,.work 25,none⟩⟩,
  ⟨97,1,⟨0,.right,.work 10,none⟩⟩,
  ⟨98,0,⟨1,.right,.work 11,none⟩⟩,
  ⟨98,1,⟨0,.left,.work 29,none⟩⟩,
  ⟨99,0,⟨0,.left,.work 65,none⟩⟩,
  ⟨99,1,⟨1,.right,.work 10,none⟩⟩,
  ⟨100,0,⟨1,.right,.work 98,none⟩⟩,
  ⟨100,1,⟨1,.right,.work 99,none⟩⟩
]

abbrev raw := ofEntries rows
abbrev V := system raw 0

def localDest : Destination → Bool
  | .work q => q < 101
  | .halt => false

set_option maxRecDepth 16000
set_option maxHeartbeats 32000000

theorem chart : UniqueKeys rows ∧ rows.length = 200 ∧
    (rows.flatMap fun e=>[e.read,e.arm.write]).eraseDups.length = 2 ∧
    (rows.map Entry.state).eraseDups.length = 101 ∧
    ((rows.filter (fun e=>e.arm.pre.isSome)).map (fun e=>(e.state,e.read,e.arm))) =
      [(16,1,⟨1,.right,.work 1,some 0⟩)] ∧
    (∀ e ∈ rows, e.state < 101 ∧ e.read < 2 ∧ e.arm.write < 2 ∧ localDest e.arm.next = true) := by
  unfold UniqueKeys
  decide +kernel

theorem coding : Well layout := by
  refine ⟨rfl,fun _ _ _ => rfl,?_⟩
  intro a j lo hi
  change j < (3 : Int) at hi
  have small : ∀ x ∈ List.range 8, ∀ y ∈ List.range 3, layout.code x y < 2 := by decide
  by_cases lim : a < 8
  · have dig := small _ (List.mem_range.mpr lim) j.toNat (List.mem_range.mpr (by omega))
    rw [Int.toNat_of_nonneg lo] at dig
    exact dig
  · obtain ⟨k,rfl⟩ : ∃ k, a = k + 8 := ⟨a-8,by omega⟩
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

private theorem batch20 : Checks ((parent.drop 80).take 4) raw layout := by
  decide +kernel

private theorem batch21 : Checks ((parent.drop 84).take 4) raw layout := by
  decide +kernel

private theorem batch22 : Checks ((parent.drop 88).take 4) raw layout := by
  decide +kernel

/-- All 92 source rows, every exterior crossing transparent on both digits. -/
theorem folded : Checks parent raw layout := by
  exact combine batch0 (combine batch1 (combine batch2 (combine batch3 (combine batch4 (combine batch5 (combine batch6 (combine batch7 (combine batch8 (combine batch9 (combine batch10 (combine batch11 (combine batch12 (combine batch13 (combine batch14 (combine batch15 (combine batch16 (combine batch17 (combine batch18 (combine batch19 (combine batch20 (combine batch21 batch22)))))))))))))))))))))

end Z2Triple101x2_200
#print axioms Z2Triple101x2_200.chart
#print axioms Z2Triple101x2_200.folded
