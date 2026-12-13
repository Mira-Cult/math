import Z2RegularTransport
import Z2DirectStockCold

namespace Z2NineInk90Bridge
open TMLib.Sparse TMLib.Stream Z2RegularTransport
open Z2DirectStockCold (raw)

def grammar : Grammar
  | 0 => [⟨0,0,0⟩, ⟨1,2,0⟩, ⟨2,6,0⟩, ⟨3,1,0⟩, ⟨4,2,0⟩, ⟨6,3,0⟩, ⟨7,8,0⟩] -- base
  | 1 => [⟨0,0,1⟩] -- 0
  | 2 => [⟨1,5,2⟩, ⟨2,7,2⟩, ⟨3,4,2⟩, ⟨4,5,2⟩, ⟨6,1,8⟩, ⟨9,2,1⟩, ⟨12,8,2⟩] -- stock
  | 3 => [⟨11,0,2⟩] -- turn
  | 4 => [⟨8,8,0⟩] -- warm0
  | 5 => [⟨1,2,4⟩, ⟨3,1,5⟩] -- warm1
  | 6 => [⟨15,6,5⟩] -- warm2
  | 7 => [⟨1,7,8⟩, ⟨1,7,1⟩] -- X
  | 8 => [⟨1,7,8⟩, ⟨1,7,1⟩, ⟨3,4,8⟩, ⟨3,4,1⟩, ⟨2,3,7⟩, ⟨0,0,1⟩] -- S
  | 9 => [⟨5,7,10⟩] -- J
  | 10 => [⟨1,4,10⟩, ⟨2,3,10⟩, ⟨2,3,9⟩, ⟨3,5,10⟩, ⟨4,6,10⟩, ⟨5,7,8⟩, ⟨6,1,10⟩, ⟨12,4,10⟩] -- B
  | 11 => [⟨1,4,10⟩, ⟨2,3,10⟩, ⟨2,3,9⟩, ⟨3,5,10⟩, ⟨4,6,10⟩, ⟨5,7,8⟩, ⟨6,1,10⟩, ⟨12,4,10⟩, ⟨5,7,10⟩] -- H
  | 12 => [⟨2,2,13⟩, ⟨2,2,12⟩] -- x2
  | 13 => [⟨2,2,13⟩, ⟨2,2,12⟩, ⟨8,7,0⟩, ⟨5,8,12⟩, ⟨1,1,13⟩, ⟨3,3,13⟩, ⟨4,4,13⟩, ⟨6,5,13⟩, ⟨1,1,12⟩, ⟨3,3,12⟩, ⟨4,4,12⟩, ⟨6,5,12⟩] -- x
  | 14 => [⟨2,2,15⟩] -- xs2
  | 15 => [⟨5,8,13⟩, ⟨5,8,12⟩, ⟨1,8,15⟩, ⟨1,8,14⟩, ⟨3,1,15⟩] -- xs
  | 16 => [⟨2,2,17⟩, ⟨2,2,16⟩] -- r2
  | 17 => [⟨2,2,17⟩, ⟨2,2,16⟩, ⟨14,0,0⟩, ⟨5,8,16⟩, ⟨1,1,17⟩, ⟨3,3,17⟩, ⟨4,4,17⟩, ⟨1,1,16⟩, ⟨3,3,16⟩, ⟨4,4,16⟩] -- r
  | 18 => [⟨2,2,19⟩] -- rs2
  | 19 => [⟨5,8,17⟩, ⟨5,8,16⟩, ⟨1,8,19⟩, ⟨1,8,18⟩, ⟨3,1,19⟩] -- rs
  | 20 => [⟨2,2,21⟩, ⟨2,2,20⟩, ⟨16,6,21⟩, ⟨16,6,20⟩] -- c2
  | 21 => [⟨2,2,21⟩, ⟨2,2,20⟩, ⟨16,6,21⟩, ⟨16,6,20⟩, ⟨8,7,0⟩, ⟨5,8,20⟩, ⟨1,1,21⟩, ⟨3,3,21⟩, ⟨4,4,21⟩, ⟨6,5,21⟩, ⟨1,1,20⟩, ⟨3,3,20⟩, ⟨4,4,20⟩, ⟨6,5,20⟩] -- c
  | 22 => [⟨2,2,23⟩, ⟨16,6,23⟩] -- cs2
  | 23 => [⟨5,8,21⟩, ⟨5,8,20⟩, ⟨1,8,23⟩, ⟨1,8,22⟩, ⟨3,1,23⟩] -- cs
  | 24 => [⟨7,5,0⟩] -- hf
  | 25 => [⟨2,8,26⟩] -- h2
  | 26 => [⟨5,0,24⟩, ⟨5,0,25⟩, ⟨1,1,26⟩, ⟨3,2,26⟩, ⟨4,5,26⟩] -- h
  | 27 => [⟨2,8,28⟩] -- hs2
  | 28 => [⟨5,6,26⟩, ⟨1,6,28⟩, ⟨1,0,27⟩, ⟨3,1,28⟩] -- hs
  | 29 => [⟨5,0,24⟩, ⟨5,0,25⟩, ⟨5,0,29⟩, ⟨1,6,29⟩, ⟨4,6,29⟩, ⟨2,8,29⟩, ⟨3,1,29⟩] -- sink
  | _ => []
def roles : List Role := [
  ⟨17,8,.left,0,8⟩,
  ⟨111,3,.left,0,2⟩,
  ⟨112,4,.left,0,2⟩,
  ⟨10,6,.left,0,2⟩,
  ⟨4,5,.right,2,0⟩,
  ⟨13,5,.right,2,0⟩,
  ⟨15,9,.right,2,0⟩,
  ⟨9,0,.right,3,0⟩,
  ⟨18,0,.left,0,3⟩,
  ⟨12,2,.left,0,1⟩,
  ⟨20,3,.right,3,0⟩,
  ⟨21,1,.right,2,4⟩,
  ⟨22,1,.right,2,5⟩,
  ⟨23,9,.right,1,5⟩,
  ⟨24,4,.right,1,5⟩,
  ⟨25,6,.right,1,6⟩,
  ⟨26,8,.left,6,8⟩,
  ⟨26,9,.left,5,10⟩,
  ⟨6,9,.left,4,10⟩,
  ⟨6,9,.left,0,10⟩,
  ⟨7,0,.right,10,0⟩,
  ⟨11,8,.right,8,0⟩,
  ⟨2,1,.right,10,13⟩,
  ⟨2,1,.right,11,12⟩,
  ⟨2,1,.right,8,15⟩,
  ⟨2,1,.right,7,14⟩,
  ⟨3,7,.left,13,10⟩,
  ⟨3,7,.left,12,9⟩,
  ⟨3,7,.left,15,8⟩,
  ⟨3,7,.left,14,7⟩,
  ⟨9,2,.right,10,17⟩,
  ⟨9,2,.right,11,16⟩,
  ⟨9,2,.right,8,19⟩,
  ⟨9,2,.right,7,18⟩,
  ⟨10,7,.left,17,10⟩,
  ⟨10,7,.left,16,9⟩,
  ⟨10,7,.left,19,8⟩,
  ⟨10,7,.left,18,7⟩,
  ⟨16,3,.right,10,21⟩,
  ⟨16,3,.right,11,20⟩,
  ⟨16,3,.right,8,23⟩,
  ⟨16,3,.right,7,22⟩,
  ⟨2,1,.right,10,21⟩,
  ⟨2,1,.right,11,20⟩,
  ⟨2,1,.right,8,23⟩,
  ⟨2,1,.right,7,22⟩,
  ⟨3,7,.left,21,10⟩,
  ⟨3,7,.left,20,9⟩,
  ⟨3,7,.left,23,8⟩,
  ⟨3,7,.left,22,7⟩,
  ⟨5,6,.right,11,24⟩,
  ⟨5,6,.right,11,25⟩,
  ⟨14,5,.right,10,26⟩,
  ⟨8,4,.right,10,26⟩,
  ⟨1,5,.right,8,28⟩,
  ⟨1,6,.right,7,27⟩,
  ⟨2,6,.right,1,27⟩,
  ⟨3,6,.left,26,10⟩,
  ⟨3,8,.left,24,9⟩,
  ⟨3,8,.left,25,9⟩,
  ⟨113,7,.right,9,0⟩,
  ⟨3,6,.left,28,8⟩,
  ⟨3,8,.left,27,7⟩,
  ⟨14,5,.right,8,29⟩,
  ⟨8,5,.right,8,29⟩,
  ⟨5,6,.right,7,29⟩,
]

def targetRows : List Entry := [
  ⟨0,0,⟨8,.right,.work 5,none⟩⟩,
  ⟨0,1,⟨1,.right,.work 0,none⟩⟩,
  ⟨0,2,⟨2,.right,.work 0,none⟩⟩,
  ⟨0,3,⟨5,.right,.work 6,none⟩⟩,
  ⟨0,4,⟨7,.right,.work 1,none⟩⟩,
  ⟨0,5,⟨0,.right,.work 2,none⟩⟩,
  ⟨0,6,⟨7,.right,.work 3,none⟩⟩,
  ⟨0,7,⟨8,.right,.work 8,none⟩⟩,
  ⟨0,8,⟨8,.right,.work 3,some 0⟩⟩,
  ⟨1,0,⟨7,.left,.work 7,none⟩⟩,
  ⟨1,1,⟨5,.right,.work 1,none⟩⟩,
  ⟨1,2,⟨1,.right,.work 9,none⟩⟩,
  ⟨1,3,⟨2,.right,.work 1,none⟩⟩,
  ⟨1,4,⟨1,.right,.work 1,none⟩⟩,
  ⟨1,5,⟨3,.right,.work 1,none⟩⟩,
  ⟨1,6,⟨4,.right,.work 1,none⟩⟩,
  ⟨1,7,⟨8,.right,.work 1,none⟩⟩,
  ⟨1,8,⟨2,.right,.work 1,none⟩⟩,
  ⟨2,0,⟨4,.left,.work 7,none⟩⟩,
  ⟨2,1,⟨2,.left,.work 3,none⟩⟩,
  ⟨2,2,⟨0,.left,.work 2,none⟩⟩,
  ⟨2,3,⟨2,.right,.work 2,none⟩⟩,
  ⟨2,4,⟨1,.right,.work 2,none⟩⟩,
  ⟨2,5,⟨3,.right,.work 2,none⟩⟩,
  ⟨2,6,⟨4,.right,.work 2,none⟩⟩,
  ⟨2,7,⟨8,.right,.work 2,none⟩⟩,
  ⟨2,8,⟨0,.left,.work 2,none⟩⟩,
  ⟨3,0,⟨8,.right,.work 1,none⟩⟩,
  ⟨3,1,⟨4,.left,.work 3,none⟩⟩,
  ⟨3,2,⟨8,.left,.work 3,none⟩⟩,
  ⟨3,3,⟨6,.right,.work 3,none⟩⟩,
  ⟨3,4,⟨1,.right,.work 3,none⟩⟩,
  ⟨3,5,⟨3,.right,.work 3,none⟩⟩,
  ⟨3,6,⟨4,.right,.work 3,none⟩⟩,
  ⟨3,7,⟨8,.right,.work 3,none⟩⟩,
  ⟨3,8,⟨0,.left,.work 0,none⟩⟩,
  ⟨4,0,⟨6,.right,.work 6,none⟩⟩,
  ⟨4,1,⟨4,.left,.work 4,none⟩⟩,
  ⟨4,2,⟨5,.left,.work 4,none⟩⟩,
  ⟨4,3,⟨8,.right,.work 6,none⟩⟩,
  ⟨4,4,⟨5,.right,.work 5,none⟩⟩,
  ⟨4,5,⟨2,.right,.work 4,none⟩⟩,
  ⟨4,6,⟨7,.left,.work 4,none⟩⟩,
  ⟨4,7,⟨6,.right,.work 5,none⟩⟩,
  ⟨4,8,⟨6,.right,.work 5,none⟩⟩,
  ⟨5,0,⟨8,.right,.work 6,none⟩⟩,
  ⟨5,1,⟨4,.left,.work 8,none⟩⟩,
  ⟨5,2,⟨0,.left,.work 8,none⟩⟩,
  ⟨5,3,⟨8,.right,.work 6,none⟩⟩,
  ⟨5,4,⟨1,.right,.work 5,none⟩⟩,
  ⟨5,5,⟨2,.right,.work 5,none⟩⟩,
  ⟨5,6,⟨1,.right,.work 4,none⟩⟩,
  ⟨5,7,⟨6,.right,.work 5,none⟩⟩,
  ⟨5,8,⟨5,.left,.work 4,none⟩⟩,
  ⟨6,0,⟨7,.left,.work 8,none⟩⟩,
  ⟨6,1,⟨4,.left,.work 6,none⟩⟩,
  ⟨6,2,⟨5,.left,.work 6,none⟩⟩,
  ⟨6,3,⟨3,.right,.work 9,none⟩⟩,
  ⟨6,4,⟨0,.right,.work 4,none⟩⟩,
  ⟨6,5,⟨6,.left,.work 6,none⟩⟩,
  ⟨6,6,⟨7,.left,.work 6,none⟩⟩,
  ⟨6,7,⟨0,.right,.work 5,none⟩⟩,
  ⟨6,8,⟨8,.right,.work 9,none⟩⟩,
  ⟨7,0,⟨1,.right,.work 0,none⟩⟩,
  ⟨7,1,⟨4,.left,.work 7,none⟩⟩,
  ⟨7,2,⟨3,.left,.work 7,none⟩⟩,
  ⟨7,3,⟨5,.left,.work 7,none⟩⟩,
  ⟨7,4,⟨6,.left,.work 7,none⟩⟩,
  ⟨7,5,⟨1,.left,.work 7,none⟩⟩,
  ⟨7,6,⟨2,.right,.work 1,none⟩⟩,
  ⟨7,7,⟨2,.right,.work 0,none⟩⟩,
  ⟨7,8,⟨7,.left,.work 7,none⟩⟩,
  ⟨8,0,⟨0,.left,.work 2,none⟩⟩,
  ⟨8,1,⟨1,.left,.work 6,none⟩⟩,
  ⟨8,2,⟨7,.left,.work 8,none⟩⟩,
  ⟨8,3,⟨8,.right,.work 8,none⟩⟩,
  ⟨8,4,⟨1,.right,.work 8,none⟩⟩,
  ⟨8,5,⟨8,.right,.work 7,none⟩⟩,
  ⟨8,6,⟨7,.left,.work 9,none⟩⟩,
  ⟨8,7,⟨2,.right,.work 8,none⟩⟩,
  ⟨8,8,⟨3,.left,.work 6,none⟩⟩,
  ⟨9,0,⟨1,.right,.work 4,none⟩⟩,
  ⟨9,1,⟨5,.left,.work 9,none⟩⟩,
  ⟨9,2,⟨4,.left,.work 9,none⟩⟩,
  ⟨9,3,⟨1,.left,.work 9,none⟩⟩,
  ⟨9,4,⟨3,.right,.work 5,none⟩⟩,
  ⟨9,5,⟨2,.right,.work 9,none⟩⟩,
  ⟨9,6,⟨3,.left,.work 9,none⟩⟩,
  ⟨9,7,⟨6,.right,.work 5,none⟩⟩,
  ⟨9,8,⟨8,.right,.work 0,none⟩⟩,
]
abbrev target : Table := ofEntries targetRows
def nursery (_ _ : Nat) : Bool := false
def localDest : Destination → Bool
  | .work q => q<10
  | .halt => false

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem chart : UniqueKeys targetRows ∧ targetRows.length=90 ∧
    (targetRows.flatMap fun e=>[e.read,e.arm.write]).eraseDups.length=9 ∧
    (targetRows.map Entry.state).eraseDups.length=10 ∧
    ((targetRows.filter (fun e=>e.arm.pre.isSome)).map (fun e=>(e.state,e.read,e.arm)))=[(0,8,⟨8,.right,.work 3,some 0⟩)] ∧
    target 0 0=some ⟨8,.right,.work 5,none⟩ ∧
    (∀ e∈targetRows, e.state<10 ∧ e.read<9 ∧ e.arm.write<9 ∧
      localDest e.arm.next=true) := by
  unfold UniqueKeys; decide

theorem closure : Closed raw target grammar roles nursery := by decide

end Z2NineInk90Bridge
#print axioms Z2NineInk90Bridge.chart
#print axioms Z2NineInk90Bridge.closure
