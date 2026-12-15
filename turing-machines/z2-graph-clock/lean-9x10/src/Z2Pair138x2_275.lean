import Z2TwoCells
import Z2Pair51x3_152

namespace Z2Pair138x2_275
open TMLib.Sparse TMLib.Stream Z2TwoCells

def code : Nat → Bits
  | 0 => (0,0)
  | 1 => (1,1)
  | 2 => (0,1)
  | _ => (0,0)

def left : Nat → Bool
  | 0 | 3 | 5 | 9 | 10 | 11 | 12 | 13 | 14 | 16 | 17 | 18 | 19 | 25 | 26 | 27 | 29 | 31 | 32 | 37 | 38 | 39 | 40 | 42 | 47 | 48 | 50 => true
  | _ => false

def layout : Layout := ⟨2,code,left⟩

def rows : List Entry := [
  ⟨0,0,⟨1,.right,.work 51,none⟩⟩,
  ⟨0,1,⟨1,.right,.work 52,none⟩⟩,
  ⟨1,0,⟨1,.left,.work 52,none⟩⟩,
  ⟨1,1,⟨0,.left,.work 54,none⟩⟩,
  ⟨2,0,⟨1,.left,.work 57,none⟩⟩,
  ⟨2,1,⟨0,.left,.work 58,none⟩⟩,
  ⟨3,0,⟨0,.right,.work 61,none⟩⟩,
  ⟨3,1,⟨0,.right,.work 5,none⟩⟩,
  ⟨4,0,⟨0,.left,.work 62,none⟩⟩,
  ⟨4,1,⟨0,.left,.work 63,none⟩⟩,
  ⟨5,0,⟨0,.right,.work 66,none⟩⟩,
  ⟨5,1,⟨0,.right,.work 31,none⟩⟩,
  ⟨6,0,⟨1,.left,.work 8,none⟩⟩,
  ⟨6,1,⟨1,.left,.work 67,none⟩⟩,
  ⟨7,0,⟨0,.left,.work 69,none⟩⟩,
  ⟨7,1,⟨1,.left,.work 70,none⟩⟩,
  ⟨8,0,⟨1,.left,.work 44,none⟩⟩,
  ⟨8,1,⟨0,.left,.work 71,none⟩⟩,
  ⟨9,0,⟨0,.right,.work 74,none⟩⟩,
  ⟨9,1,⟨0,.right,.work 31,none⟩⟩,
  ⟨10,0,⟨0,.right,.work 75,none⟩⟩,
  ⟨10,1,⟨0,.right,.work 76,none⟩⟩,
  ⟨11,0,⟨0,.right,.work 77,none⟩⟩,
  ⟨11,1,⟨1,.right,.work 77,none⟩⟩,
  ⟨12,0,⟨1,.right,.work 79,none⟩⟩,
  ⟨12,1,⟨0,.right,.work 82,none⟩⟩,
  ⟨13,0,⟨0,.right,.work 83,none⟩⟩,
  ⟨13,1,⟨1,.right,.work 83,none⟩⟩,
  ⟨14,0,⟨0,.right,.work 85,none⟩⟩,
  ⟨14,1,⟨1,.right,.work 17,none⟩⟩,
  ⟨15,0,⟨1,.left,.work 86,none⟩⟩,
  ⟨15,1,⟨0,.left,.work 87,none⟩⟩,
  ⟨16,0,⟨0,.right,.work 90,none⟩⟩,
  ⟨16,1,⟨1,.right,.work 90,none⟩⟩,
  ⟨17,0,⟨0,.right,.work 65,none⟩⟩,
  ⟨17,1,⟨1,.right,.work 16,none⟩⟩,
  ⟨18,0,⟨0,.right,.work 92,none⟩⟩,
  ⟨18,1,⟨1,.right,.work 92,none⟩⟩,
  ⟨19,0,⟨0,.right,.work 94,none⟩⟩,
  ⟨19,1,⟨1,.right,.work 94,none⟩⟩,
  ⟨20,0,⟨1,.left,.work 86,none⟩⟩,
  ⟨20,1,⟨1,.left,.work 96,none⟩⟩,
  ⟨21,0,⟨1,.left,.work 97,none⟩⟩,
  ⟨21,1,⟨1,.left,.work 99,none⟩⟩,
  ⟨22,0,⟨1,.left,.work 101,none⟩⟩,
  ⟨22,1,⟨0,.left,.work 102,none⟩⟩,
  ⟨23,0,⟨0,.left,.work 97,none⟩⟩,
  ⟨23,1,⟨1,.left,.work 81,none⟩⟩,
  ⟨24,0,⟨1,.left,.work 104,none⟩⟩,
  ⟨24,1,⟨1,.left,.work 105,none⟩⟩,
  ⟨25,0,⟨1,.right,.work 82,none⟩⟩,
  ⟨25,1,⟨0,.right,.work 107,none⟩⟩,
  ⟨26,0,⟨1,.right,.work 108,none⟩⟩,
  ⟨26,1,⟨1,.right,.work 110,none⟩⟩,
  ⟨27,0,⟨0,.right,.work 111,none⟩⟩,
  ⟨27,1,⟨0,.right,.work 113,none⟩⟩,
  ⟨28,0,⟨1,.left,.work 86,none⟩⟩,
  ⟨28,1,⟨0,.left,.work 104,none⟩⟩,
  ⟨29,0,⟨0,.right,.work 73,none⟩⟩,
  ⟨29,1,⟨1,.right,.work 73,none⟩⟩,
  ⟨30,0,⟨1,.left,.work 6,none⟩⟩,
  ⟨30,1,⟨0,.left,.work 112,none⟩⟩,
  ⟨31,0,⟨1,.right,.work 115,none⟩⟩,
  ⟨31,1,⟨0,.right,.work 42,none⟩⟩,
  ⟨32,0,⟨1,.right,.work 107,none⟩⟩,
  ⟨32,1,⟨1,.right,.work 118,none⟩⟩,
  ⟨33,0,⟨1,.left,.work 119,none⟩⟩,
  ⟨33,1,⟨0,.left,.work 120,none⟩⟩,
  ⟨34,0,⟨1,.left,.work 87,none⟩⟩,
  ⟨34,1,⟨1,.left,.work 102,none⟩⟩,
  ⟨35,0,⟨0,.left,.work 120,none⟩⟩,
  ⟨35,1,⟨1,.left,.work 122,none⟩⟩,
  ⟨36,0,⟨0,.left,.work 9,none⟩⟩,
  ⟨36,1,⟨0,.left,.work 124,none⟩⟩,
  ⟨37,0,⟨0,.right,.work 118,none⟩⟩,
  ⟨37,1,⟨0,.right,.work 115,none⟩⟩,
  ⟨38,0,⟨0,.right,.work 126,none⟩⟩,
  ⟨38,1,⟨1,.right,.work 101,none⟩⟩,
  ⟨39,0,⟨0,.right,.work 127,none⟩⟩,
  ⟨39,1,⟨1,.right,.work 127,none⟩⟩,
  ⟨40,0,⟨0,.right,.work 60,none⟩⟩,
  ⟨40,1,⟨0,.right,.work 3,none⟩⟩,
  ⟨41,0,⟨1,.left,.work 6,none⟩⟩,
  ⟨41,1,⟨0,.left,.work 119,none⟩⟩,
  ⟨42,0,⟨0,.right,.work 56,none⟩⟩,
  ⟨42,1,⟨0,.right,.work 3,none⟩⟩,
  ⟨43,0,⟨1,.left,.work 3,none⟩⟩,
  ⟨43,1,⟨1,.left,.work 53,none⟩⟩,
  ⟨44,0,⟨1,.left,.work 41,none⟩⟩,
  ⟨44,1,⟨1,.left,.work 129,none⟩⟩,
  ⟨45,0,⟨0,.left,.work 129,none⟩⟩,
  ⟨45,1,⟨0,.left,.work 99,none⟩⟩,
  ⟨46,0,⟨0,.left,.work 132,none⟩⟩,
  ⟨46,1,⟨1,.left,.work 132,none⟩⟩,
  ⟨47,0,⟨0,.right,.work 134,none⟩⟩,
  ⟨47,1,⟨1,.right,.work 134,none⟩⟩,
  ⟨48,0,⟨0,.right,.work 130,none⟩⟩,
  ⟨48,1,⟨1,.right,.work 85,none⟩⟩,
  ⟨49,0,⟨0,.left,.work 136,none⟩⟩,
  ⟨49,1,⟨1,.left,.work 136,none⟩⟩,
  ⟨50,0,⟨0,.right,.work 116,none⟩⟩,
  ⟨50,1,⟨1,.right,.work 116,none⟩⟩,
  ⟨51,0,⟨1,.right,.work 10,none⟩⟩,
  ⟨51,1,⟨1,.left,.work 53,none⟩⟩,
  ⟨52,0,⟨1,.left,.work 20,none⟩⟩,
  ⟨52,1,⟨1,.right,.work 12,none⟩⟩,
  ⟨53,0,⟨0,.left,.work 7,none⟩⟩,
  ⟨53,1,⟨0,.right,.work 14,none⟩⟩,
  ⟨54,0,⟨1,.right,.work 56,none⟩⟩,
  ⟨54,1,⟨0,.left,.work 21,none⟩⟩,
  ⟨55,0,⟨1,.left,.work 43,none⟩⟩,
  ⟨55,1,⟨1,.left,.work 23,none⟩⟩,
  ⟨56,0,⟨1,.left,.work 55,none⟩⟩,
  ⟨56,1,⟨1,.right,.work 18,none⟩⟩,
  ⟨57,0,⟨0,.left,.work 15,none⟩⟩,
  ⟨57,1,⟨0,.left,.work 1,none⟩⟩,
  ⟨58,0,⟨1,.right,.work 60,none⟩⟩,
  ⟨58,1,⟨0,.left,.work 24,none⟩⟩,
  ⟨59,0,⟨1,.left,.work 128,none⟩⟩,
  ⟨59,1,⟨1,.left,.work 28,none⟩⟩,
  ⟨60,0,⟨1,.left,.work 59,none⟩⟩,
  ⟨60,1,⟨1,.right,.work 11,none⟩⟩,
  ⟨61,0,⟨1,.right,.work 29,none⟩⟩,
  ⟨61,1,⟨1,.right,.work 32,none⟩⟩,
  ⟨62,0,⟨0,.left,.work 33,none⟩⟩,
  ⟨62,1,⟨0,.left,.work 30,none⟩⟩,
  ⟨63,0,⟨0,.left,.work 36,none⟩⟩,
  ⟨63,1,⟨1,.right,.work 65,none⟩⟩,
  ⟨64,0,⟨1,.right,.work 85,none⟩⟩,
  ⟨64,1,⟨1,.left,.work 34,none⟩⟩,
  ⟨65,0,⟨1,.left,.work 64,none⟩⟩,
  ⟨65,1,⟨0,.right,.work 13,none⟩⟩,
  ⟨66,0,⟨1,.right,.work 39,none⟩⟩,
  ⟨66,1,⟨1,.right,.work 26,none⟩⟩,
  ⟨67,0,⟨0,.left,.work 68,none⟩⟩,
  ⟨67,1,⟨1,.left,.work 45,none⟩⟩,
  ⟨68,0,⟨0,.left,.work 38,none⟩⟩,
  ⟨68,1,⟨1,.left,.work 38,none⟩⟩,
  ⟨69,0,⟨0,.left,.work 35,none⟩⟩,
  ⟨69,1,⟨0,.left,.work 2,none⟩⟩,
  ⟨70,0,⟨0,.left,.work 43,none⟩⟩,
  ⟨70,1,⟨1,.left,.work 22,none⟩⟩,
  ⟨71,0,⟨0,.right,.work 73,none⟩⟩,
  ⟨71,1,⟨0,.left,.work 41,none⟩⟩,
  ⟨72,0,⟨0,.left,.work 30,none⟩⟩,
  ⟨72,1,⟨0,.left,.work 109,none⟩⟩,
  ⟨73,0,⟨1,.left,.work 72,none⟩⟩,
  ⟨73,1,⟨1,.right,.work 3,none⟩⟩,
  ⟨74,0,⟨1,.right,.work 37,none⟩⟩,
  ⟨74,1,⟨1,.right,.work 50,none⟩⟩,
  ⟨75,0,⟨1,.right,.work 11,none⟩⟩,
  ⟨75,1,⟨0,.right,.work 3,none⟩⟩,
  ⟨76,0,⟨1,.right,.work 123,none⟩⟩,
  ⟨76,1,⟨0,.right,.work 16,none⟩⟩,
  ⟨77,0,⟨0,.right,.work 78,none⟩⟩,
  ⟨77,1,⟨1,.right,.work 78,none⟩⟩,
  ⟨78,0,⟨0,.right,.work 8,none⟩⟩,
  ⟨78,1,⟨1,.right,.work 8,none⟩⟩,
  ⟨79,0,⟨0,.left,.work 81,none⟩⟩,
  ⟨79,1,⟨1,.right,.work 18,none⟩⟩,
  ⟨80,0,⟨0,.right,.work 19,none⟩⟩,
  ⟨80,1,⟨0,.right,.work 10,none⟩⟩,
  ⟨81,0,⟨1,.left,.work 1,none⟩⟩,
  ⟨81,1,⟨0,.right,.work 80,none⟩⟩,
  ⟨82,0,⟨0,.left,.work 69,none⟩⟩,
  ⟨82,1,⟨0,.left,.work 57,none⟩⟩,
  ⟨83,0,⟨0,.right,.work 84,none⟩⟩,
  ⟨83,1,⟨1,.right,.work 84,none⟩⟩,
  ⟨84,0,⟨0,.right,.work 7,none⟩⟩,
  ⟨84,1,⟨1,.right,.work 7,none⟩⟩,
  ⟨85,0,⟨0,.right,.work 13,none⟩⟩,
  ⟨85,1,⟨1,.right,.work 0,none⟩⟩,
  ⟨86,0,⟨1,.left,.work 2,none⟩⟩,
  ⟨86,1,⟨1,.left,.work 49,none⟩⟩,
  ⟨87,0,⟨0,.right,.work 89,none⟩⟩,
  ⟨87,1,⟨0,.right,.work 88,none⟩⟩,
  ⟨88,0,⟨1,.right,.work 14,none⟩⟩,
  ⟨88,1,⟨1,.right,.work 98,none⟩⟩,
  ⟨89,0,⟨1,.right,.work 27,none⟩⟩,
  ⟨89,1,⟨1,.right,.work 121,none⟩⟩,
  ⟨90,0,⟨0,.right,.work 91,none⟩⟩,
  ⟨90,1,⟨1,.right,.work 91,none⟩⟩,
  ⟨91,0,⟨0,.right,.work 1,none⟩⟩,
  ⟨91,1,⟨1,.right,.work 1,none⟩⟩,
  ⟨92,0,⟨0,.right,.work 93,none⟩⟩,
  ⟨92,1,⟨1,.right,.work 93,none⟩⟩,
  ⟨93,0,⟨0,.right,.work 6,none⟩⟩,
  ⟨93,1,⟨1,.right,.work 6,none⟩⟩,
  ⟨94,0,⟨0,.right,.work 95,none⟩⟩,
  ⟨94,1,⟨1,.right,.work 95,none⟩⟩,
  ⟨95,0,⟨0,.right,.work 4,none⟩⟩,
  ⟨95,1,⟨1,.right,.work 4,none⟩⟩,
  ⟨96,0,⟨0,.right,.work 53,none⟩⟩,
  ⟨96,1,⟨1,.right,.work 97,none⟩⟩,
  ⟨97,0,⟨0,.right,.work 88,none⟩⟩,
  ⟨97,1,⟨1,.right,.work 14,none⟩⟩,
  ⟨98,0,⟨0,.right,.work 22,none⟩⟩,
  ⟨98,1,⟨1,.right,.work 22,none⟩⟩,
  ⟨99,0,⟨0,.left,.work 6,none⟩⟩,
  ⟨99,1,⟨0,.right,.work 100,none⟩⟩,
  ⟨100,0,⟨0,.right,.work 40,none⟩⟩,
  ⟨100,1,⟨0,.right,.work 98,none⟩⟩,
  ⟨101,0,⟨0,.right,.work 17,none⟩⟩,
  ⟨101,1,⟨1,.right,.work 29,none⟩⟩,
  ⟨102,0,⟨0,.left,.work 7,none⟩⟩,
  ⟨102,1,⟨0,.right,.work 103,none⟩⟩,
  ⟨103,0,⟨1,.right,.work 25,none⟩⟩,
  ⟨103,1,⟨0,.right,.work 121,none⟩⟩,
  ⟨104,0,⟨0,.left,.work 2,none⟩⟩,
  ⟨104,1,⟨0,.right,.work 114,none⟩⟩,
  ⟨105,0,⟨0,.right,.work 106,none⟩⟩,
  ⟨105,1,⟨1,.left,.work 2,none⟩⟩,
  ⟨106,0,⟨1,.right,.work 48,none⟩⟩,
  ⟨106,1,⟨0,.right,.work 26,none⟩⟩,
  ⟨107,0,⟨0,.left,.work 27,none⟩⟩,
  ⟨107,1,⟨1,.right,.work 13,none⟩⟩,
  ⟨108,0,⟨1,.left,.work 72,none⟩⟩,
  ⟨108,1,⟨1,.left,.work 62,none⟩⟩,
  ⟨109,0,⟨0,.left,.work 25,none⟩⟩,
  ⟨109,1,⟨1,.left,.work 25,none⟩⟩,
  ⟨110,0,⟨0,.left,.work 41,none⟩⟩,
  ⟨110,1,⟨0,.left,.work 72,none⟩⟩,
  ⟨111,0,⟨0,.left,.work 112,none⟩⟩,
  ⟨111,1,⟨0,.right,.work 0,none⟩⟩,
  ⟨112,0,⟨0,.left,.work 8,none⟩⟩,
  ⟨112,1,⟨1,.right,.work 28,none⟩⟩,
  ⟨113,0,⟨0,.right,.work 5,none⟩⟩,
  ⟨113,1,⟨0,.right,.work 9,none⟩⟩,
  ⟨114,0,⟨0,.right,.work 10,none⟩⟩,
  ⟨115,0,⟨1,.right,.work 3,none⟩⟩,
  ⟨115,1,⟨1,.left,.work 117,none⟩⟩,
  ⟨116,0,⟨0,.right,.work 18,some 0⟩⟩,
  ⟨116,1,⟨1,.right,.work 3,none⟩⟩,
  ⟨117,0,⟨1,.left,.work 125,none⟩⟩,
  ⟨117,1,⟨0,.right,.work 116,none⟩⟩,
  ⟨118,0,⟨1,.left,.work 76,none⟩⟩,
  ⟨118,1,⟨1,.right,.work 9,none⟩⟩,
  ⟨119,0,⟨0,.right,.work 100,none⟩⟩,
  ⟨119,1,⟨0,.right,.work 106,none⟩⟩,
  ⟨120,0,⟨0,.left,.work 4,none⟩⟩,
  ⟨120,1,⟨1,.right,.work 74,none⟩⟩,
  ⟨121,0,⟨0,.right,.work 35,none⟩⟩,
  ⟨121,1,⟨1,.right,.work 35,none⟩⟩,
  ⟨122,0,⟨0,.left,.work 46,none⟩⟩,
  ⟨122,1,⟨0,.right,.work 123,none⟩⟩,
  ⟨123,0,⟨1,.right,.work 38,none⟩⟩,
  ⟨123,1,⟨1,.right,.work 19,none⟩⟩,
  ⟨124,0,⟨0,.left,.work 4,none⟩⟩,
  ⟨124,1,⟨1,.right,.work 123,none⟩⟩,
  ⟨125,0,⟨0,.left,.work 48,none⟩⟩,
  ⟨125,1,⟨1,.left,.work 48,none⟩⟩,
  ⟨126,0,⟨1,.right,.work 19,none⟩⟩,
  ⟨126,1,⟨0,.left,.work 99,none⟩⟩,
  ⟨127,0,⟨1,.left,.work 110,none⟩⟩,
  ⟨127,1,⟨1,.right,.work 5,none⟩⟩,
  ⟨128,0,⟨0,.left,.work 27,none⟩⟩,
  ⟨128,1,⟨1,.left,.work 27,none⟩⟩,
  ⟨129,0,⟨0,.right,.work 131,none⟩⟩,
  ⟨129,1,⟨0,.right,.work 130,none⟩⟩,
  ⟨130,0,⟨0,.right,.work 47,none⟩⟩,
  ⟨130,1,⟨0,.right,.work 39,none⟩⟩,
  ⟨131,0,⟨0,.right,.work 32,none⟩⟩,
  ⟨131,1,⟨1,.right,.work 27,none⟩⟩,
  ⟨132,0,⟨0,.left,.work 133,none⟩⟩,
  ⟨132,1,⟨1,.left,.work 133,none⟩⟩,
  ⟨133,0,⟨0,.left,.work 9,none⟩⟩,
  ⟨133,1,⟨1,.left,.work 9,none⟩⟩,
  ⟨134,0,⟨0,.right,.work 135,none⟩⟩,
  ⟨134,1,⟨1,.right,.work 135,none⟩⟩,
  ⟨135,0,⟨0,.right,.work 2,none⟩⟩,
  ⟨135,1,⟨1,.right,.work 2,none⟩⟩,
  ⟨136,0,⟨0,.left,.work 137,none⟩⟩,
  ⟨136,1,⟨1,.left,.work 137,none⟩⟩,
  ⟨137,0,⟨0,.left,.work 0,none⟩⟩,
  ⟨137,1,⟨1,.left,.work 0,none⟩⟩,
]
abbrev raw := ofEntries rows
abbrev V := system raw 0

def localDest : Destination → Bool
  | .work q => q < 138
  | .halt => false

set_option maxRecDepth 16000
set_option maxHeartbeats 32000000

theorem chart : UniqueKeys rows ∧ rows.length = 275 ∧
    (rows.flatMap fun e=>[e.read,e.arm.write]).eraseDups.length = 2 ∧
    (rows.map Entry.state).eraseDups.length = 138 ∧
    ((rows.filter (fun e=>e.arm.pre.isSome)).map (fun e=>(e.state,e.read,e.arm))) =
      [(116,0,⟨0,.right,.work 18,some 0⟩)] ∧
    (∀ e ∈ rows, e.state < 138 ∧ e.read < 2 ∧ e.arm.write < 2 ∧ localDest e.arm.next = true) := by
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
theorem tiled : Checks Z2Pair51x3_152.rows raw layout := by decide

theorem aligned (n : Nat) : ∃ t, 2*n ≤ t ∧ t ≤ 5*n ∧
    Aligned layout (Z2Pair51x3_152.V.run n) (V.run t) ∧
    V.emittedPrefix t = Z2Pair51x3_152.V.emittedPrefix n :=
  simulation coding tiled Z2Pair51x3_152.recurrenceAndPaid.2 n

/-- Composing the two independently certified block layers. -/
theorem chained (n : Nat) : ∃ u t, 4*n ≤ t ∧ t ≤ 25*n ∧
    Aligned Z2Pair51x3_152.layout (Z2NineInk83Final.V.run n) (Z2Pair51x3_152.V.run u) ∧
    Aligned layout (Z2Pair51x3_152.V.run u) (V.run t) ∧
    V.emittedPrefix t = Z2NineInk83Final.V.emittedPrefix n := by
  obtain ⟨u,h,i,r,x⟩ := Z2Pair51x3_152.aligned n
  obtain ⟨t,a,b,s,y⟩ := aligned u
  exact ⟨u,t,by omega,by omega,r,s,y.trans x⟩

theorem recurrenceAndPaid : PRE0Recurs V ∧ ∀ n, Paid raw (V.run n) :=
  recurrence coding tiled Z2Pair51x3_152.recurrenceAndPaid

end Z2Pair138x2_275
#print axioms Z2Pair138x2_275.chart
#print axioms Z2Pair138x2_275.tiled
#print axioms Z2Pair138x2_275.aligned
#print axioms Z2Pair138x2_275.recurrenceAndPaid
#print axioms Z2Pair138x2_275.chained
