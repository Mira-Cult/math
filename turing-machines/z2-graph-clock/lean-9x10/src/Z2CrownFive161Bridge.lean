import Z2RibbonTrap
import Z2DirectStockCold

namespace Z2CrownFive161Bridge
open TMLib.Sparse TMLib.Stream Z2RegularTransport
open Z2RibbonProjection Z2RibbonTrap
open Z2DirectStockCold (raw)

def grammar : Grammar
  | 0 => [⟨0,0,0⟩, ⟨1,4,0⟩, ⟨2,3,0⟩, ⟨3,2,0⟩, ⟨6,1,0⟩, ⟨7,0,0⟩] -- origin
  | 1 => [⟨0,0,1⟩] -- blank
  | 2 => [⟨1,3,2⟩, ⟨2,2,2⟩, ⟨3,4,2⟩, ⟨4,1,2⟩, ⟨6,0,8⟩, ⟨9,2,1⟩, ⟨12,3,2⟩] -- stock
  | 3 => [⟨11,4,2⟩] -- turn
  | 4 => [⟨8,0,0⟩] -- warm root
  | 5 => [⟨1,4,4⟩, ⟨3,2,5⟩] -- warm body
  | 6 => [⟨15,3,5⟩] -- warm tip
  | 7 => [⟨1,4,8⟩, ⟨1,4,1⟩] -- required X
  | 8 => [⟨1,4,8⟩, ⟨1,4,1⟩, ⟨3,3,8⟩, ⟨3,3,1⟩, ⟨2,2,7⟩, ⟨0,0,1⟩] -- suffix
  | 9 => [⟨5,4,10⟩] -- J
  | 10 => [⟨1,1,10⟩, ⟨2,0,10⟩, ⟨2,0,9⟩, ⟨3,3,10⟩, ⟨4,4,10⟩, ⟨5,2,8⟩, ⟨12,1,10⟩] -- B
  | 11 => [⟨1,1,10⟩, ⟨2,0,10⟩, ⟨2,0,9⟩, ⟨3,3,10⟩, ⟨4,4,10⟩, ⟨5,2,8⟩, ⟨12,1,10⟩, ⟨5,4,10⟩] -- H
  | 12 => [⟨2,4,13⟩, ⟨2,4,12⟩] -- copy head
  | 13 => [⟨2,4,13⟩, ⟨2,4,12⟩, ⟨8,0,0⟩, ⟨5,1,12⟩, ⟨1,3,13⟩, ⟨3,2,13⟩, ⟨4,1,13⟩, ⟨1,3,12⟩, ⟨3,2,12⟩, ⟨4,1,12⟩] -- copy back
  | 14 => [⟨2,4,15⟩] -- copy divider
  | 15 => [⟨5,3,13⟩, ⟨5,3,12⟩, ⟨1,1,15⟩, ⟨1,1,14⟩, ⟨3,0,15⟩] -- copy tail
  | 16 => [⟨2,0,17⟩, ⟨2,0,16⟩] -- right head
  | 17 => [⟨2,0,17⟩, ⟨2,0,16⟩, ⟨14,3,0⟩, ⟨5,4,16⟩, ⟨1,1,17⟩, ⟨3,2,17⟩, ⟨4,4,17⟩, ⟨1,1,16⟩, ⟨3,2,16⟩, ⟨4,4,16⟩] -- right back
  | 18 => [⟨2,3,19⟩] -- right divider
  | 19 => [⟨5,1,17⟩, ⟨5,1,16⟩, ⟨1,2,19⟩, ⟨1,2,18⟩, ⟨3,4,19⟩] -- right tail
  | 20 => [⟨16,0,21⟩, ⟨16,0,20⟩] -- unpaid head
  | 21 => [⟨16,0,21⟩, ⟨16,0,20⟩, ⟨8,4,0⟩, ⟨5,3,20⟩, ⟨1,1,21⟩, ⟨3,2,21⟩, ⟨4,3,21⟩, ⟨1,1,20⟩, ⟨3,2,20⟩, ⟨4,3,20⟩] -- unpaid back
  | 22 => [⟨16,2,23⟩] -- unpaid divider
  | 23 => [⟨5,1,21⟩, ⟨5,1,20⟩, ⟨1,2,23⟩, ⟨1,0,22⟩, ⟨3,4,23⟩] -- unpaid tail
  | 24 => [⟨7,3,0⟩] -- cut
  | 25 => [⟨2,1,26⟩] -- cut X
  | 26 => [⟨5,0,24⟩, ⟨5,0,25⟩, ⟨1,1,26⟩, ⟨3,4,26⟩, ⟨4,2,26⟩] -- strict back
  | 27 => [⟨2,3,28⟩] -- strict divider
  | 28 => [⟨5,3,26⟩, ⟨1,2,28⟩, ⟨1,2,27⟩, ⟨3,4,28⟩] -- strict tail
  | 29 => [⟨0,0,1⟩] -- reserved
  | 30 => [⟨1,1,30⟩, ⟨2,0,30⟩, ⟨2,0,32⟩, ⟨3,3,30⟩, ⟨4,4,30⟩, ⟨5,2,8⟩] -- credit B
  | 31 => [⟨1,1,30⟩, ⟨2,0,30⟩, ⟨2,0,32⟩, ⟨3,3,30⟩, ⟨4,4,30⟩, ⟨5,2,8⟩, ⟨5,4,30⟩] -- credit H
  | 32 => [⟨5,4,30⟩] -- credit J
  | 33 => [⟨1,1,33⟩, ⟨12,1,33⟩, ⟨2,4,33⟩, ⟨3,3,33⟩, ⟨6,3,33⟩, ⟨6,0,10⟩] -- pending last six
  | 34 => [⟨8,3,0⟩, ⟨1,2,34⟩, ⟨2,1,34⟩, ⟨3,4,34⟩, ⟨6,4,34⟩] -- prefix back
  | 35 => [⟨2,0,35⟩, ⟨2,0,36⟩, ⟨6,0,34⟩, ⟨5,1,36⟩, ⟨1,2,35⟩, ⟨3,4,35⟩, ⟨4,1,35⟩, ⟨1,2,36⟩, ⟨3,4,36⟩, ⟨4,1,36⟩] -- deferred copy back
  | 36 => [⟨2,0,35⟩, ⟨2,0,36⟩] -- deferred copy head
  | 37 => [⟨5,2,35⟩, ⟨5,2,36⟩, ⟨1,1,37⟩, ⟨1,1,38⟩, ⟨3,0,37⟩] -- deferred copy tail
  | 38 => [⟨2,4,37⟩] -- deferred copy divider
  | 39 => [⟨2,0,40⟩, ⟨2,3,21⟩, ⟨2,0,39⟩, ⟨2,3,20⟩] -- paid head
  | 40 => [⟨2,0,40⟩, ⟨2,3,21⟩, ⟨2,0,39⟩, ⟨2,3,20⟩, ⟨5,1,39⟩, ⟨1,4,40⟩, ⟨3,2,40⟩, ⟨4,1,40⟩, ⟨1,4,39⟩, ⟨3,2,39⟩, ⟨4,1,39⟩] -- paid back
  | 41 => [⟨2,1,42⟩, ⟨2,1,23⟩] -- paid divider
  | 42 => [⟨5,3,40⟩, ⟨5,3,39⟩, ⟨1,2,42⟩, ⟨1,0,41⟩, ⟨3,4,42⟩] -- paid tail
  | 43 => [⟨3,3,43⟩, ⟨4,2,43⟩, ⟨4,0,0⟩, ⟨7,1,0⟩] -- stock crown
  | 44 => [⟨5,2,8⟩] -- false LAST
  | 45 => [⟨2,4,33⟩, ⟨3,3,33⟩] -- blocked prefix
  | _ => []
def roles : List Role := [
  ⟨17,19,.left,0,8⟩,
  ⟨111,22,.left,0,2⟩,
  ⟨112,23,.left,0,2⟩,
  ⟨10,13,.left,0,2⟩,
  ⟨4,26,.right,2,0⟩,
  ⟨13,10,.right,2,43⟩,
  ⟨15,16,.right,2,0⟩,
  ⟨9,0,.right,3,0⟩,
  ⟨18,31,.left,0,3⟩,
  ⟨12,32,.left,0,1⟩,
  ⟨20,30,.right,3,0⟩,
  ⟨21,25,.right,2,4⟩,
  ⟨22,25,.right,2,5⟩,
  ⟨23,30,.right,1,5⟩,
  ⟨24,6,.right,1,5⟩,
  ⟨25,33,.right,1,6⟩,
  ⟨26,19,.left,6,8⟩,
  ⟨26,12,.left,5,10⟩,
  ⟨6,12,.left,4,10⟩,
  ⟨6,12,.left,0,10⟩,
  ⟨7,6,.right,10,0⟩,
  ⟨11,15,.right,8,0⟩,
  ⟨2,1,.right,10,13⟩,
  ⟨2,1,.right,11,12⟩,
  ⟨2,24,.right,8,15⟩,
  ⟨2,24,.right,7,14⟩,
  ⟨3,7,.left,13,10⟩,
  ⟨3,7,.left,12,9⟩,
  ⟨3,28,.left,15,8⟩,
  ⟨3,28,.left,14,7⟩,
  ⟨9,2,.right,10,17⟩,
  ⟨9,2,.right,11,16⟩,
  ⟨9,17,.right,8,19⟩,
  ⟨9,17,.right,7,18⟩,
  ⟨10,5,.left,17,10⟩,
  ⟨10,5,.left,16,9⟩,
  ⟨10,23,.left,19,8⟩,
  ⟨10,23,.left,18,7⟩,
  ⟨16,3,.right,10,21⟩,
  ⟨16,3,.right,11,20⟩,
  ⟨16,25,.right,8,23⟩,
  ⟨16,30,.right,7,22⟩,
  ⟨2,4,.right,30,40⟩,
  ⟨2,4,.right,31,39⟩,
  ⟨2,18,.right,8,42⟩,
  ⟨2,19,.right,7,41⟩,
  ⟨3,8,.left,21,30⟩,
  ⟨3,8,.left,20,32⟩,
  ⟨3,29,.left,23,8⟩,
  ⟨3,18,.left,22,7⟩,
  ⟨5,33,.right,11,24⟩,
  ⟨5,33,.right,11,25⟩,
  ⟨14,14,.right,10,26⟩,
  ⟨8,16,.right,10,26⟩,
  ⟨1,26,.right,8,28⟩,
  ⟨1,26,.right,7,27⟩,
  ⟨2,19,.right,1,27⟩,
  ⟨3,22,.left,26,10⟩,
  ⟨3,31,.left,24,9⟩,
  ⟨3,31,.left,25,9⟩,
  ⟨113,8,.right,9,0⟩,
  ⟨3,22,.left,28,8⟩,
  ⟨3,22,.left,27,7⟩,
  ⟨6,11,.left,0,33⟩,
  ⟨7,30,.right,33,0⟩,
  ⟨2,9,.right,33,34⟩,
  ⟨3,27,.left,34,33⟩,
  ⟨2,9,.right,10,35⟩,
  ⟨2,9,.right,11,36⟩,
  ⟨2,24,.right,8,37⟩,
  ⟨2,24,.right,7,38⟩,
  ⟨3,27,.left,35,10⟩,
  ⟨3,27,.left,36,9⟩,
  ⟨3,28,.left,37,8⟩,
  ⟨3,28,.left,38,7⟩,
  ⟨2,18,.right,1,23⟩,
  ⟨3,21,.left,40,30⟩,
  ⟨3,21,.left,39,32⟩,
  ⟨3,29,.left,42,8⟩,
  ⟨3,18,.left,41,7⟩,
  ⟨17,33,.left,43,8⟩,
  ⟨112,0,.left,43,2⟩,
  ⟨10,20,.left,43,2⟩,
]

def targetRows : List Entry := [
  ⟨0,0,⟨1,.left,.work 23,none⟩⟩,
  ⟨0,1,⟨3,.right,.work 26,none⟩⟩,
  ⟨0,2,⟨1,.left,.work 0,none⟩⟩,
  ⟨0,3,⟨4,.left,.work 0,none⟩⟩,
  ⟨0,4,⟨1,.right,.work 10,none⟩⟩,
  ⟨1,0,⟨4,.right,.work 1,none⟩⟩,
  ⟨1,1,⟨3,.right,.work 1,none⟩⟩,
  ⟨1,2,⟨3,.right,.work 24,none⟩⟩,
  ⟨1,3,⟨2,.right,.work 1,none⟩⟩,
  ⟨1,4,⟨1,.right,.work 1,none⟩⟩,
  ⟨2,0,⟨0,.right,.work 2,none⟩⟩,
  ⟨2,1,⟨1,.right,.work 2,none⟩⟩,
  ⟨2,2,⟨1,.right,.work 17,none⟩⟩,
  ⟨2,3,⟨2,.right,.work 2,none⟩⟩,
  ⟨2,4,⟨4,.right,.work 2,none⟩⟩,
  ⟨3,0,⟨0,.right,.work 3,none⟩⟩,
  ⟨3,1,⟨1,.right,.work 3,none⟩⟩,
  ⟨3,2,⟨1,.right,.work 25,none⟩⟩,
  ⟨3,3,⟨2,.right,.work 3,none⟩⟩,
  ⟨3,4,⟨3,.right,.work 3,none⟩⟩,
  ⟨4,0,⟨0,.right,.work 4,none⟩⟩,
  ⟨4,1,⟨4,.right,.work 4,none⟩⟩,
  ⟨4,2,⟨3,.right,.work 18,none⟩⟩,
  ⟨4,3,⟨2,.right,.work 4,none⟩⟩,
  ⟨4,4,⟨1,.right,.work 4,none⟩⟩,
  ⟨5,0,⟨0,.left,.work 5,none⟩⟩,
  ⟨5,1,⟨1,.left,.work 5,none⟩⟩,
  ⟨5,2,⟨3,.left,.work 5,none⟩⟩,
  ⟨5,3,⟨2,.right,.work 6,none⟩⟩,
  ⟨5,4,⟨4,.left,.work 5,none⟩⟩,
  ⟨6,0,⟨3,.right,.work 33,none⟩⟩,
  ⟨6,1,⟨0,.right,.work 1,none⟩⟩,
  ⟨6,2,⟨0,.right,.work 15,none⟩⟩,
  ⟨6,3,⟨3,.right,.work 2,none⟩⟩,
  ⟨6,4,⟨4,.right,.work 3,none⟩⟩,
  ⟨7,0,⟨4,.right,.work 6,none⟩⟩,
  ⟨7,1,⟨4,.left,.work 7,none⟩⟩,
  ⟨7,2,⟨3,.left,.work 7,none⟩⟩,
  ⟨7,3,⟨1,.left,.work 7,none⟩⟩,
  ⟨7,4,⟨0,.left,.work 7,none⟩⟩,
  ⟨8,0,⟨3,.right,.work 4,none⟩⟩,
  ⟨8,1,⟨1,.left,.work 8,none⟩⟩,
  ⟨8,2,⟨3,.left,.work 8,none⟩⟩,
  ⟨8,3,⟨4,.left,.work 8,none⟩⟩,
  ⟨8,4,⟨4,.right,.work 6,none⟩⟩,
  ⟨9,0,⟨0,.right,.work 9,none⟩⟩,
  ⟨9,1,⟨2,.right,.work 9,none⟩⟩,
  ⟨9,2,⟨2,.right,.work 24,none⟩⟩,
  ⟨9,3,⟨4,.right,.work 9,none⟩⟩,
  ⟨9,4,⟨1,.right,.work 9,none⟩⟩,
  ⟨10,0,⟨3,.left,.work 33,none⟩⟩,
  ⟨10,1,⟨2,.right,.work 10,none⟩⟩,
  ⟨10,2,⟨0,.left,.work 33,none⟩⟩,
  ⟨10,3,⟨1,.left,.work 0,none⟩⟩,
  ⟨10,4,⟨3,.right,.work 10,none⟩⟩,
  ⟨11,0,⟨0,.right,.work 30,none⟩⟩,
  ⟨11,1,⟨3,.left,.work 11,none⟩⟩,
  ⟨11,2,⟨3,.left,.work 11,none⟩⟩,
  ⟨11,3,⟨4,.left,.work 11,none⟩⟩,
  ⟨11,4,⟨1,.left,.work 11,none⟩⟩,
  ⟨12,0,⟨0,.right,.work 6,none⟩⟩,
  ⟨12,1,⟨0,.left,.work 11,none⟩⟩,
  ⟨12,2,⟨3,.left,.work 12,none⟩⟩,
  ⟨12,3,⟨0,.left,.work 12,none⟩⟩,
  ⟨12,4,⟨1,.left,.work 12,none⟩⟩,
  ⟨13,0,⟨0,.right,.work 16,none⟩⟩,
  ⟨13,1,⟨1,.right,.work 16,none⟩⟩,
  ⟨13,2,⟨4,.left,.work 13,none⟩⟩,
  ⟨13,3,⟨2,.left,.work 13,none⟩⟩,
  ⟨13,4,⟨3,.left,.work 13,none⟩⟩,
  ⟨14,0,⟨1,.right,.work 33,none⟩⟩,
  ⟨14,1,⟨1,.right,.work 14,none⟩⟩,
  ⟨14,2,⟨3,.right,.work 26,none⟩⟩,
  ⟨14,3,⟨4,.right,.work 14,none⟩⟩,
  ⟨14,4,⟨1,.right,.work 16,none⟩⟩,
  ⟨15,0,⟨0,.left,.work 32,none⟩⟩,
  ⟨15,2,⟨0,.right,.work 15,none⟩⟩,
  ⟨15,3,⟨2,.right,.work 15,none⟩⟩,
  ⟨15,4,⟨4,.right,.work 15,none⟩⟩,
  ⟨16,0,⟨1,.right,.work 33,none⟩⟩,
  ⟨16,1,⟨2,.right,.work 14,none⟩⟩,
  ⟨16,2,⟨3,.right,.work 26,none⟩⟩,
  ⟨16,3,⟨4,.right,.work 16,none⟩⟩,
  ⟨16,4,⟨1,.right,.work 26,none⟩⟩,
  ⟨17,0,⟨3,.left,.work 23,none⟩⟩,
  ⟨17,2,⟨3,.right,.work 17,none⟩⟩,
  ⟨17,3,⟨4,.right,.work 17,none⟩⟩,
  ⟨17,4,⟨2,.right,.work 17,none⟩⟩,
  ⟨18,0,⟨4,.left,.work 29,none⟩⟩,
  ⟨18,1,⟨2,.left,.work 29,none⟩⟩,
  ⟨18,2,⟨1,.right,.work 19,none⟩⟩,
  ⟨18,3,⟨4,.right,.work 18,none⟩⟩,
  ⟨18,4,⟨2,.right,.work 18,none⟩⟩,
  ⟨19,0,⟨4,.left,.work 22,none⟩⟩,
  ⟨19,2,⟨0,.left,.work 13,none⟩⟩,
  ⟨19,3,⟨2,.left,.work 12,none⟩⟩,
  ⟨19,4,⟨0,.right,.work 18,none⟩⟩,
  ⟨20,0,⟨1,.left,.work 13,none⟩⟩,
  ⟨20,1,⟨0,.right,.work 16,none⟩⟩,
  ⟨20,2,⟨1,.left,.work 20,none⟩⟩,
  ⟨20,3,⟨4,.left,.work 20,none⟩⟩,
  ⟨21,0,⟨0,.left,.work 21,none⟩⟩,
  ⟨21,1,⟨4,.left,.work 21,none⟩⟩,
  ⟨21,2,⟨3,.left,.work 21,none⟩⟩,
  ⟨21,3,⟨0,.left,.work 8,none⟩⟩,
  ⟨21,4,⟨1,.left,.work 21,none⟩⟩,
  ⟨22,0,⟨4,.left,.work 31,none⟩⟩,
  ⟨22,1,⟨1,.left,.work 22,none⟩⟩,
  ⟨22,2,⟨4,.left,.work 22,none⟩⟩,
  ⟨22,3,⟨2,.left,.work 22,none⟩⟩,
  ⟨22,4,⟨3,.left,.work 22,none⟩⟩,
  ⟨23,0,⟨3,.right,.work 26,none⟩⟩,
  ⟨23,1,⟨2,.left,.work 5,none⟩⟩,
  ⟨23,2,⟨4,.left,.work 23,none⟩⟩,
  ⟨23,3,⟨2,.left,.work 23,none⟩⟩,
  ⟨23,4,⟨3,.left,.work 23,none⟩⟩,
  ⟨24,0,⟨4,.left,.work 28,none⟩⟩,
  ⟨24,2,⟨4,.right,.work 24,none⟩⟩,
  ⟨24,3,⟨0,.right,.work 24,none⟩⟩,
  ⟨24,4,⟨1,.right,.work 24,none⟩⟩,
  ⟨25,0,⟨2,.right,.work 18,none⟩⟩,
  ⟨25,2,⟨2,.right,.work 30,none⟩⟩,
  ⟨25,3,⟨4,.right,.work 25,none⟩⟩,
  ⟨25,4,⟨2,.right,.work 25,none⟩⟩,
  ⟨26,0,⟨3,.right,.work 19,none⟩⟩,
  ⟨26,1,⟨0,.right,.work 10,none⟩⟩,
  ⟨26,2,⟨3,.right,.work 26,none⟩⟩,
  ⟨26,3,⟨4,.right,.work 26,none⟩⟩,
  ⟨26,4,⟨2,.right,.work 26,none⟩⟩,
  ⟨27,0,⟨0,.left,.work 27,none⟩⟩,
  ⟨27,1,⟨4,.left,.work 27,none⟩⟩,
  ⟨27,2,⟨1,.left,.work 27,none⟩⟩,
  ⟨27,3,⟨4,.right,.work 30,none⟩⟩,
  ⟨27,4,⟨3,.left,.work 27,none⟩⟩,
  ⟨28,0,⟨3,.left,.work 28,none⟩⟩,
  ⟨28,1,⟨4,.left,.work 28,none⟩⟩,
  ⟨28,2,⟨2,.left,.work 27,none⟩⟩,
  ⟨28,3,⟨2,.left,.work 7,none⟩⟩,
  ⟨28,4,⟨2,.left,.work 28,none⟩⟩,
  ⟨29,0,⟨4,.left,.work 18,none⟩⟩,
  ⟨29,1,⟨2,.left,.work 8,none⟩⟩,
  ⟨29,2,⟨4,.left,.work 29,none⟩⟩,
  ⟨29,3,⟨2,.left,.work 21,none⟩⟩,
  ⟨29,4,⟨3,.left,.work 29,none⟩⟩,
  ⟨30,0,⟨2,.right,.work 6,none⟩⟩,
  ⟨30,1,⟨3,.right,.work 9,none⟩⟩,
  ⟨30,3,⟨2,.right,.work 30,none⟩⟩,
  ⟨30,4,⟨0,.right,.work 25,none⟩⟩,
  ⟨31,0,⟨0,.right,.work 30,some 0⟩⟩,
  ⟨31,1,⟨0,.left,.work 22,none⟩⟩,
  ⟨31,2,⟨2,.right,.work 0,none⟩⟩,
  ⟨31,3,⟨0,.right,.work 8,none⟩⟩,
  ⟨31,4,⟨4,.right,.work 0,none⟩⟩,
  ⟨32,0,⟨0,.left,.work 32,none⟩⟩,
  ⟨32,2,⟨2,.left,.work 22,none⟩⟩,
  ⟨32,4,⟨0,.left,.work 32,none⟩⟩,
  ⟨33,0,⟨4,.left,.work 19,none⟩⟩,
  ⟨33,1,⟨0,.right,.work 16,none⟩⟩,
  ⟨33,2,⟨4,.left,.work 33,none⟩⟩,
  ⟨33,3,⟨0,.left,.work 20,none⟩⟩,
  ⟨33,4,⟨0,.right,.work 14,none⟩⟩,
]
abbrev target : Table := ofEntries targetRows
def nursery (_ _ : Nat) : Bool := false
def localDest : Destination → Bool
  | .work q => q<34
  | .halt => false

set_option maxRecDepth 10000
set_option maxHeartbeats 25000000

theorem chart : UniqueKeys targetRows ∧ targetRows.length=161 ∧
    (targetRows.flatMap fun e=>[e.read,e.arm.write]).eraseDups.length=5 ∧
    (targetRows.map Entry.state).eraseDups.length=34 ∧
    ((targetRows.filter (fun e=>e.arm.pre.isSome)).map (fun e=>(e.state,e.read,e.arm)))=[(31,0,⟨0,.right,.work 30,some 0⟩)] ∧
    target 15 1=none ∧ target 17 1=none ∧ target 19 1=none ∧ target 20 4=none ∧ target 24 1=none ∧ target 25 1=none ∧ target 30 2=none ∧ target 32 1=none ∧ target 32 3=none ∧
    (∀ e∈targetRows, e.state<34 ∧ e.read<5 ∧ e.arm.write<5 ∧
      localDest e.arm.next=true) := by
  unfold UniqueKeys; decide

/-- Type map from the three credit-return types back to general B/H/J. -/
def dropCredit : Nat → Nat
  | 30 => 10
  | 31 => 11
  | 32 => 9
  | k => k

theorem creditLaw : Law grammar dropCredit := by
  have finite : ∀ i ∈ List.range 46, ∀ e ∈ grammar i,
      (⟨e.src,e.dst,dropCredit e.tail⟩ : Edge) ∈ grammar (dropCredit i) := by decide
  intro i
  by_cases h : i < 46
  · exact finite i (List.mem_range.mpr h)
  · obtain ⟨n,rfl⟩ : ∃ n, i=n+46 := ⟨i-46,by omega⟩
    change ∀ e ∈ ([] : List Edge), _
    simp

/-- If one of these oriented rays occurred, every defined subsequent
    logical action would be silent and would move strictly right.
    The list uses the logical source only, not a guess about the output. -/
def traps : Traps := [(5,44),(14,8),(8,8),(5,7),
  (7,45),(5,33),(8,33),(14,33),(9,33)]
theorem sealedTraps : Sealed raw grammar traps := by decide

theorem closure : Guarded raw target grammar dropCredit traps roles nursery := by decide

/-- Every emitted key has a non-retired logical owner. This does not
    assert that a particular finite blank run visits every owner. -/
theorem owners : ∀ x ∈ targetRows, ∃ r ∈ roles, r.dst = x.state ∧
    ∃ e ∈ grammar r.front, e.dst = x.read ∧ (raw r.src e.src).isSome = true ∧
      ¬Retired grammar traps r e := by decide

/-- A paid logical read of zero must see physical zero. This is not assumed for other logical letters. -/
theorem zeroCheck : ∀ r ∈ roles, ∀ e ∈ grammar r.front, e.src = 0 →
    (raw r.src e.src).isSome = true → e.dst = 0 := by decide

theorem noDirtyRead {a b : Config} (s : Sim grammar roles a b)
    (p : Paid raw a) (z : a.tape a.head = 0) : b.tape b.head = 0 := by
  rcases s with ⟨r,hr,h,t,u,rfl,rfl,f,_⟩
  obtain ⟨j,e,_⟩ := f.pop
  rw [frontZero] at e
  exact zeroCheck r hr ⟨t h,u h,j⟩ e z p.2

end Z2CrownFive161Bridge
#print axioms Z2CrownFive161Bridge.chart
#print axioms Z2CrownFive161Bridge.closure

#print axioms Z2CrownFive161Bridge.owners

#print axioms Z2CrownFive161Bridge.creditLaw

#print axioms Z2CrownFive161Bridge.sealedTraps
