import Z2RegularTransport
import Z2DirectStockCold

namespace Z2NineInk83Bridge
open TMLib.Sparse TMLib.Stream Z2RegularTransport
open Z2DirectStockCold (raw)

def grammar : Grammar
  | 0 => [⟨0,0,0⟩, ⟨1,7,0⟩, ⟨2,0,0⟩, ⟨3,3,0⟩, ⟨4,7,0⟩, ⟨6,2,0⟩, ⟨7,4,0⟩] -- base
  | 1 => [⟨0,0,1⟩] -- 0
  | 2 => [⟨1,5,2⟩, ⟨2,1,2⟩, ⟨3,2,2⟩, ⟨4,5,2⟩, ⟨6,4,8⟩, ⟨9,3,1⟩, ⟨12,7,2⟩] -- stock
  | 3 => [⟨11,4,2⟩] -- turn
  | 4 => [⟨8,4,0⟩] -- warm0
  | 5 => [⟨1,7,4⟩, ⟨3,3,5⟩] -- warm1
  | 6 => [⟨15,5,5⟩] -- warm2
  | 7 => [⟨1,1,8⟩, ⟨1,1,1⟩] -- X
  | 8 => [⟨1,1,8⟩, ⟨1,1,1⟩, ⟨3,5,8⟩, ⟨3,5,1⟩, ⟨2,6,7⟩, ⟨0,0,1⟩] -- S
  | 9 => [⟨5,8,10⟩] -- J
  | 10 => [⟨1,2,10⟩, ⟨2,6,10⟩, ⟨2,6,9⟩, ⟨3,5,10⟩, ⟨4,8,10⟩, ⟨5,1,8⟩, ⟨6,4,10⟩, ⟨12,2,10⟩] -- B
  | 11 => [⟨1,2,10⟩, ⟨2,6,10⟩, ⟨2,6,9⟩, ⟨3,5,10⟩, ⟨4,8,10⟩, ⟨5,1,8⟩, ⟨6,4,10⟩, ⟨12,2,10⟩, ⟨5,8,10⟩] -- H
  | 12 => [⟨2,0,13⟩, ⟨2,0,12⟩] -- x2
  | 13 => [⟨2,0,13⟩, ⟨2,0,12⟩, ⟨8,8,0⟩, ⟨5,1,12⟩, ⟨1,7,13⟩, ⟨3,3,13⟩, ⟨4,1,13⟩, ⟨6,2,13⟩, ⟨1,7,12⟩, ⟨3,3,12⟩, ⟨4,1,12⟩, ⟨6,2,12⟩] -- x
  | 14 => [⟨2,0,15⟩] -- xs2
  | 15 => [⟨5,5,13⟩, ⟨5,5,12⟩, ⟨1,5,15⟩, ⟨1,5,14⟩, ⟨3,3,15⟩] -- xs
  | 16 => [⟨2,5,17⟩, ⟨2,5,16⟩] -- r2
  | 17 => [⟨2,5,17⟩, ⟨2,5,16⟩, ⟨14,8,0⟩, ⟨5,2,16⟩, ⟨1,3,17⟩, ⟨3,7,17⟩, ⟨4,2,17⟩, ⟨1,3,16⟩, ⟨3,7,16⟩, ⟨4,2,16⟩] -- r
  | 18 => [⟨2,5,19⟩] -- rs2
  | 19 => [⟨5,0,17⟩, ⟨5,0,16⟩, ⟨1,0,19⟩, ⟨1,0,18⟩, ⟨3,7,19⟩] -- rs
  | 20 => [⟨2,0,21⟩, ⟨2,0,20⟩, ⟨16,6,21⟩, ⟨16,6,20⟩] -- c2
  | 21 => [⟨2,0,21⟩, ⟨2,0,20⟩, ⟨16,6,21⟩, ⟨16,6,20⟩, ⟨8,8,0⟩, ⟨5,1,20⟩, ⟨1,7,21⟩, ⟨3,3,21⟩, ⟨4,1,21⟩, ⟨6,2,21⟩, ⟨1,7,20⟩, ⟨3,3,20⟩, ⟨4,1,20⟩, ⟨6,2,20⟩] -- c
  | 22 => [⟨2,0,23⟩, ⟨16,6,23⟩] -- cs2
  | 23 => [⟨5,5,21⟩, ⟨5,5,20⟩, ⟨1,5,23⟩, ⟨1,5,22⟩, ⟨3,3,23⟩] -- cs
  | 24 => [⟨7,1,0⟩] -- hf
  | 25 => [⟨2,5,26⟩] -- h2
  | 26 => [⟨5,2,24⟩, ⟨5,2,25⟩, ⟨1,3,26⟩, ⟨3,7,26⟩, ⟨4,2,26⟩] -- h
  | 27 => [⟨2,5,28⟩] -- hs2
  | 28 => [⟨5,0,26⟩, ⟨1,0,28⟩, ⟨1,0,27⟩, ⟨3,7,28⟩] -- hs
  | 29 => [⟨5,0,24⟩, ⟨5,0,25⟩, ⟨5,0,29⟩, ⟨1,0,29⟩, ⟨4,0,29⟩, ⟨2,5,29⟩, ⟨3,7,29⟩] -- sink
  | _ => []
def roles : List Role := [
  ⟨17,1,.left,0,8⟩,
  ⟨111,7,.left,0,2⟩,
  ⟨112,8,.left,0,2⟩,
  ⟨10,6,.left,0,2⟩,
  ⟨4,5,.right,2,0⟩,
  ⟨13,5,.right,2,0⟩,
  ⟨15,9,.right,2,0⟩,
  ⟨9,3,.right,3,0⟩,
  ⟨18,9,.left,0,3⟩,
  ⟨12,4,.left,0,1⟩,
  ⟨20,6,.right,3,0⟩,
  ⟨21,9,.right,2,4⟩,
  ⟨22,3,.right,2,5⟩,
  ⟨23,9,.right,1,5⟩,
  ⟨24,4,.right,1,5⟩,
  ⟨25,1,.right,1,6⟩,
  ⟨26,2,.left,6,8⟩,
  ⟨26,2,.left,5,10⟩,
  ⟨6,2,.left,4,10⟩,
  ⟨6,2,.left,0,10⟩,
  ⟨7,0,.right,10,0⟩,
  ⟨11,7,.right,8,0⟩,
  ⟨2,1,.right,10,13⟩,
  ⟨2,1,.right,11,12⟩,
  ⟨2,1,.right,8,15⟩,
  ⟨2,1,.right,7,14⟩,
  ⟨3,2,.left,13,10⟩,
  ⟨3,2,.left,12,9⟩,
  ⟨3,2,.left,15,8⟩,
  ⟨3,2,.left,14,7⟩,
  ⟨9,3,.right,10,17⟩,
  ⟨9,3,.right,11,16⟩,
  ⟨9,3,.right,8,19⟩,
  ⟨9,3,.right,7,18⟩,
  ⟨10,8,.left,17,10⟩,
  ⟨10,8,.left,16,9⟩,
  ⟨10,8,.left,19,8⟩,
  ⟨10,8,.left,18,7⟩,
  ⟨16,4,.right,10,21⟩,
  ⟨16,4,.right,11,20⟩,
  ⟨16,4,.right,8,23⟩,
  ⟨16,4,.right,7,22⟩,
  ⟨2,1,.right,10,21⟩,
  ⟨2,1,.right,11,20⟩,
  ⟨2,1,.right,8,23⟩,
  ⟨2,1,.right,7,22⟩,
  ⟨3,2,.left,21,10⟩,
  ⟨3,2,.left,20,9⟩,
  ⟨3,2,.left,23,8⟩,
  ⟨3,2,.left,22,7⟩,
  ⟨5,6,.right,11,24⟩,
  ⟨5,6,.right,11,25⟩,
  ⟨14,5,.right,10,26⟩,
  ⟨8,9,.right,10,26⟩,
  ⟨1,5,.right,8,28⟩,
  ⟨1,6,.right,7,27⟩,
  ⟨2,8,.right,1,27⟩,
  ⟨3,8,.left,26,10⟩,
  ⟨3,8,.left,24,9⟩,
  ⟨3,8,.left,25,9⟩,
  ⟨113,2,.right,9,0⟩,
  ⟨3,8,.left,28,8⟩,
  ⟨3,8,.left,27,7⟩,
  ⟨14,5,.right,8,29⟩,
  ⟨8,5,.right,8,29⟩,
  ⟨5,6,.right,7,29⟩,
]

def targetRows : List Entry := [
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
abbrev target : Table := ofEntries targetRows
def nursery (q a : Nat) : Bool := (q==0 && a==0) || (a==6 && (q==8 || q==6))
def localDest : Destination → Bool
  | .work q => q<10
  | .halt => false

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem chart : UniqueKeys targetRows ∧ targetRows.length=83 ∧
    (targetRows.flatMap fun e=>[e.read,e.arm.write]).eraseDups.length=9 ∧
    (targetRows.map Entry.state).eraseDups.length=10 ∧
    ((targetRows.filter (fun e=>e.arm.pre.isSome)).map (fun e=>(e.state,e.read,e.arm)))=[(9,4,⟨4,.right,.work 6,some 0⟩)] ∧
    target 0 0=some ⟨6,.right,.work 8,none⟩ ∧
    target 8 6=some ⟨6,.left,.work 0,none⟩ ∧
    target 6 6=some ⟨6,.right,.work 3,none⟩ ∧
    target 0 3=none ∧ target 0 7=none ∧ target 3 7=none ∧ target 6 5=none ∧ target 7 2=none ∧ target 7 8=none ∧ target 9 8=none ∧
    (∀ e∈targetRows, e.state<10 ∧ e.read<9 ∧ e.arm.write<9 ∧
      localDest e.arm.next=true) := by
  unfold UniqueKeys; decide

theorem closure : Closed raw target grammar roles nursery := by decide

end Z2NineInk83Bridge
#print axioms Z2NineInk83Bridge.chart
#print axioms Z2NineInk83Bridge.closure
