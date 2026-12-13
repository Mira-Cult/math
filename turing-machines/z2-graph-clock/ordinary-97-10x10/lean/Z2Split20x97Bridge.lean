import Z2RegularTransport
import Z2Split20Cold

namespace Z2Split20x97Bridge
open TMLib.Sparse TMLib.Stream Z2RegularTransport
open Z2Split20Cold (raw)

def grammar : Grammar
  | 0 => [⟨0,0,0⟩, ⟨1,6,0⟩, ⟨2,4,0⟩, ⟨3,8,0⟩, ⟨4,6,0⟩, ⟨6,2,0⟩, ⟨7,9,0⟩, ⟨8,0,0⟩]
  | 1 => [⟨8,0,0⟩, ⟨15,9,2⟩]
  | 2 => [⟨1,6,1⟩, ⟨3,8,2⟩, ⟨8,0,0⟩, ⟨15,9,2⟩]
  | 3 => [⟨1,6,3⟩, ⟨2,5,3⟩, ⟨3,4,3⟩, ⟨4,3,3⟩, ⟨5,2,3⟩, ⟨6,1,3⟩, ⟨8,7,0⟩]
  | 4 => [⟨1,6,4⟩, ⟨2,5,4⟩, ⟨3,4,4⟩, ⟨4,3,4⟩, ⟨5,2,4⟩, ⟨14,9,0⟩]
  | 5 => [⟨1,6,5⟩, ⟨2,4,5⟩, ⟨3,8,5⟩, ⟨4,1,5⟩, ⟨5,9,5⟩, ⟨7,5,0⟩]
  | 6 => [⟨1,6,6⟩, ⟨2,5,6⟩, ⟨3,4,6⟩, ⟨4,3,6⟩, ⟨5,2,6⟩, ⟨8,7,0⟩, ⟨16,8,6⟩]
  | 7 => [⟨0,0,8⟩, ⟨1,3,7⟩, ⟨2,9,7⟩, ⟨3,8,7⟩, ⟨4,3,7⟩, ⟨6,7,10⟩, ⟨9,2,8⟩, ⟨10,4,8⟩, ⟨11,4,7⟩, ⟨12,6,7⟩]
  | 8 => [⟨0,0,8⟩]
  | 9 => [⟨11,4,7⟩]
  | 10 => [⟨0,0,8⟩, ⟨1,3,8⟩, ⟨1,3,10⟩, ⟨1,3,11⟩, ⟨2,5,10⟩, ⟨2,5,11⟩, ⟨3,1,8⟩, ⟨3,1,10⟩, ⟨3,1,11⟩, ⟨4,2,10⟩, ⟨4,2,11⟩, ⟨5,7,10⟩, ⟨5,7,11⟩, ⟨6,4,10⟩, ⟨12,3,10⟩]
  | 11 => [⟨0,0,8⟩, ⟨1,3,8⟩, ⟨1,3,11⟩, ⟨2,5,11⟩, ⟨3,1,11⟩, ⟨4,2,11⟩, ⟨5,7,11⟩]
  | _ => []
def roles : List Role := [
  ⟨17,7,.left,0,10⟩,
  ⟨1,0,.right,10,5⟩,
  ⟨2,1,.right,10,3⟩,
  ⟨2,1,.right,11,6⟩,
  ⟨2,5,.right,8,5⟩,
  ⟨3,8,.left,3,10⟩,
  ⟨3,8,.left,6,11⟩,
  ⟨3,6,.left,5,10⟩,
  ⟨4,9,.right,7,0⟩,
  ⟨5,6,.right,10,5⟩,
  ⟨6,6,.left,0,10⟩,
  ⟨6,6,.left,1,10⟩,
  ⟨7,5,.right,10,0⟩,
  ⟨8,4,.right,10,5⟩,
  ⟨9,0,.right,9,0⟩,
  ⟨9,2,.right,10,4⟩,
  ⟨10,4,.left,0,7⟩,
  ⟨10,8,.left,4,10⟩,
  ⟨11,9,.right,10,0⟩,
  ⟨12,5,.left,0,8⟩,
  ⟨13,9,.right,7,0⟩,
  ⟨14,3,.right,10,5⟩,
  ⟨15,3,.right,7,0⟩,
  ⟨16,7,.right,10,6⟩,
  ⟨18,0,.left,0,9⟩,
  ⟨20,3,.right,7,0⟩,
  ⟨21,0,.right,7,1⟩,
  ⟨22,0,.right,7,2⟩,
  ⟨23,8,.right,7,2⟩,
  ⟨24,6,.right,7,2⟩,
  ⟨25,5,.right,7,1⟩,
  ⟨26,6,.left,2,10⟩,
  ⟨111,1,.left,0,7⟩,
  ⟨112,2,.left,0,7⟩,
  ⟨113,8,.right,10,0⟩,
]
def targetRows : List Entry := [
  ⟨0,0,⟨4,.right,.work 5,none⟩⟩,
  ⟨0,1,⟨8,.right,.work 0,none⟩⟩,
  ⟨0,2,⟨8,.right,.work 8,none⟩⟩,
  ⟨0,3,⟨6,.right,.work 0,none⟩⟩,
  ⟨0,4,⟨9,.right,.work 9,none⟩⟩,
  ⟨0,5,⟨4,.right,.work 0,none⟩⟩,
  ⟨0,6,⟨6,.right,.work 0,none⟩⟩,
  ⟨0,8,⟨8,.right,.work 0,none⟩⟩,
  ⟨0,9,⟨9,.right,.work 3,some 0⟩⟩,
  ⟨1,0,⟨3,.left,.work 8,none⟩⟩,
  ⟨1,1,⟨4,.right,.work 1,none⟩⟩,
  ⟨1,2,⟨3,.right,.work 1,none⟩⟩,
  ⟨1,3,⟨6,.right,.work 1,none⟩⟩,
  ⟨1,4,⟨1,.right,.work 1,none⟩⟩,
  ⟨1,5,⟨5,.right,.work 1,none⟩⟩,
  ⟨1,6,⟨6,.left,.work 1,none⟩⟩,
  ⟨1,7,⟨2,.right,.work 1,none⟩⟩,
  ⟨1,8,⟨8,.left,.work 1,none⟩⟩,
  ⟨1,9,⟨4,.left,.work 0,none⟩⟩,
  ⟨2,0,⟨1,.left,.work 8,none⟩⟩,
  ⟨2,1,⟨4,.right,.work 2,none⟩⟩,
  ⟨2,2,⟨3,.right,.work 2,none⟩⟩,
  ⟨2,3,⟨6,.right,.work 2,none⟩⟩,
  ⟨2,4,⟨9,.left,.work 2,none⟩⟩,
  ⟨2,5,⟨5,.right,.work 2,none⟩⟩,
  ⟨2,6,⟨3,.left,.work 2,none⟩⟩,
  ⟨2,7,⟨2,.right,.work 2,none⟩⟩,
  ⟨2,8,⟨8,.left,.work 2,none⟩⟩,
  ⟨2,9,⟨0,.right,.work 9,none⟩⟩,
  ⟨3,0,⟨4,.left,.work 0,none⟩⟩,
  ⟨3,1,⟨8,.right,.work 3,none⟩⟩,
  ⟨3,2,⟨6,.right,.work 4,none⟩⟩,
  ⟨3,3,⟨6,.right,.work 3,none⟩⟩,
  ⟨3,4,⟨0,.right,.work 0,none⟩⟩,
  ⟨3,5,⟨4,.right,.work 6,none⟩⟩,
  ⟨3,7,⟨9,.right,.work 0,none⟩⟩,
  ⟨3,8,⟨2,.right,.work 9,none⟩⟩,
  ⟨3,9,⟨4,.right,.work 9,none⟩⟩,
  ⟨4,0,⟨0,.right,.work 3,none⟩⟩,
  ⟨4,1,⟨8,.right,.work 4,none⟩⟩,
  ⟨4,2,⟨2,.right,.work 3,none⟩⟩,
  ⟨4,3,⟨1,.right,.work 3,none⟩⟩,
  ⟨4,4,⟨9,.left,.work 4,none⟩⟩,
  ⟨4,5,⟨4,.right,.work 6,none⟩⟩,
  ⟨4,6,⟨3,.left,.work 4,none⟩⟩,
  ⟨4,7,⟨9,.right,.work 0,none⟩⟩,
  ⟨4,8,⟨8,.left,.work 4,none⟩⟩,
  ⟨4,9,⟨4,.right,.work 9,none⟩⟩,
  ⟨5,0,⟨3,.left,.work 6,none⟩⟩,
  ⟨5,1,⟨9,.right,.work 2,none⟩⟩,
  ⟨5,2,⟨7,.right,.work 7,none⟩⟩,
  ⟨5,3,⟨7,.right,.work 1,none⟩⟩,
  ⟨5,4,⟨8,.right,.work 5,none⟩⟩,
  ⟨5,5,⟨5,.right,.work 6,none⟩⟩,
  ⟨5,6,⟨0,.left,.work 5,none⟩⟩,
  ⟨5,7,⟨9,.right,.work 9,none⟩⟩,
  ⟨5,8,⟨2,.left,.work 1,none⟩⟩,
  ⟨5,9,⟨0,.left,.work 5,none⟩⟩,
  ⟨6,0,⟨9,.right,.work 5,none⟩⟩,
  ⟨6,1,⟨2,.left,.work 6,none⟩⟩,
  ⟨6,2,⟨4,.left,.work 6,none⟩⟩,
  ⟨6,3,⟨9,.right,.work 4,none⟩⟩,
  ⟨6,4,⟨5,.left,.work 6,none⟩⟩,
  ⟨6,5,⟨9,.right,.work 8,none⟩⟩,
  ⟨6,6,⟨3,.left,.work 6,none⟩⟩,
  ⟨6,7,⟨9,.right,.work 3,none⟩⟩,
  ⟨6,8,⟨1,.left,.work 6,none⟩⟩,
  ⟨6,9,⟨7,.left,.work 6,none⟩⟩,
  ⟨7,0,⟨6,.right,.work 1,none⟩⟩,
  ⟨7,1,⟨4,.right,.work 7,none⟩⟩,
  ⟨7,2,⟨3,.right,.work 7,none⟩⟩,
  ⟨7,3,⟨6,.right,.work 7,none⟩⟩,
  ⟨7,4,⟨7,.left,.work 6,none⟩⟩,
  ⟨7,5,⟨8,.right,.work 7,none⟩⟩,
  ⟨7,6,⟨3,.left,.work 7,none⟩⟩,
  ⟨7,7,⟨2,.right,.work 7,none⟩⟩,
  ⟨7,8,⟨7,.left,.work 4,none⟩⟩,
  ⟨8,0,⟨8,.right,.work 6,none⟩⟩,
  ⟨8,1,⟨4,.left,.work 8,none⟩⟩,
  ⟨8,2,⟨7,.left,.work 8,none⟩⟩,
  ⟨8,3,⟨2,.left,.work 8,none⟩⟩,
  ⟨8,4,⟨1,.left,.work 8,none⟩⟩,
  ⟨8,5,⟨5,.left,.work 8,none⟩⟩,
  ⟨8,6,⟨3,.left,.work 8,none⟩⟩,
  ⟨8,7,⟨6,.right,.work 5,none⟩⟩,
  ⟨8,8,⟨5,.right,.work 1,none⟩⟩,
  ⟨8,9,⟨8,.right,.work 5,none⟩⟩,
  ⟨9,0,⟨0,.left,.work 5,none⟩⟩,
  ⟨9,1,⟨8,.right,.work 9,none⟩⟩,
  ⟨9,2,⟨4,.left,.work 2,none⟩⟩,
  ⟨9,3,⟨6,.right,.work 9,none⟩⟩,
  ⟨9,4,⟨0,.left,.work 7,none⟩⟩,
  ⟨9,5,⟨9,.right,.work 9,none⟩⟩,
  ⟨9,6,⟨3,.left,.work 4,none⟩⟩,
  ⟨9,7,⟨1,.left,.work 7,none⟩⟩,
  ⟨9,8,⟨8,.right,.work 9,none⟩⟩,
  ⟨9,9,⟨4,.right,.work 9,none⟩⟩,
]

abbrev target : Table := ofEntries targetRows
def nursery (q a : Nat) : Bool := q==3 && a==0
def localDest : Destination → Bool
  | .work q => q<10
  | .halt => false

set_option maxRecDepth 10000
set_option maxHeartbeats 3200000

theorem chart : UniqueKeys targetRows ∧ targetRows.length=97 ∧
    (targetRows.flatMap fun e=>[e.read,e.arm.write]).eraseDups.length=10 ∧
    (targetRows.map Entry.state).eraseDups.length=10 ∧
    ((targetRows.filter (fun e=>e.arm.pre.isSome)).map (fun e=>(e.state,e.read,e.arm)))=[(0,9,⟨9,.right,.work 3,some 0⟩)] ∧
    target 0 7=none ∧ target 3 6=none ∧ target 7 9=none ∧
    target 3 0=some ⟨4,.left,.work 0,none⟩ ∧
    (∀ e∈targetRows, e.state<10 ∧ e.read<10 ∧ e.arm.write<10 ∧
      localDest e.arm.next=true) := by
  unfold UniqueKeys; decide

theorem closure : Closed raw target grammar roles nursery := by decide

end Z2Split20x97Bridge
#print axioms Z2Split20x97Bridge.chart
#print axioms Z2Split20x97Bridge.closure

