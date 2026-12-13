import Z2RegularTransport
import Z2DirectStockCold

namespace Z2EightInk92Bridge
open TMLib.Sparse TMLib.Stream Z2RegularTransport
open Z2DirectStockCold (raw)

def grammar : Grammar
  | 0 => [⟨0,0,0⟩, ⟨1,3,0⟩, ⟨2,2,0⟩, ⟨3,5,0⟩, ⟨4,3,0⟩, ⟨6,1,0⟩, ⟨7,7,0⟩, ⟨0,3,0⟩, ⟨0,7,0⟩] -- base
  | 1 => [⟨0,0,1⟩] -- 0
  | 2 => [⟨1,6,2⟩, ⟨2,4,2⟩, ⟨3,1,2⟩, ⟨4,6,2⟩, ⟨6,5,8⟩, ⟨9,7,1⟩, ⟨12,0,2⟩] -- stock
  | 3 => [⟨11,0,2⟩] -- turn
  | 4 => [⟨8,7,0⟩] -- warm0
  | 5 => [⟨1,3,4⟩, ⟨3,5,5⟩] -- warm1
  | 6 => [⟨15,2,5⟩] -- warm2
  | 7 => [⟨1,4,8⟩, ⟨1,4,1⟩] -- X
  | 8 => [⟨1,4,8⟩, ⟨1,4,1⟩, ⟨3,6,8⟩, ⟨3,6,1⟩, ⟨2,1,7⟩, ⟨0,0,1⟩] -- S
  | 9 => [⟨5,4,10⟩] -- J
  | 10 => [⟨1,6,10⟩, ⟨2,1,10⟩, ⟨2,1,9⟩, ⟨3,2,10⟩, ⟨4,3,10⟩, ⟨5,4,8⟩, ⟨6,5,10⟩, ⟨12,6,10⟩] -- B
  | 11 => [⟨1,6,10⟩, ⟨2,1,10⟩, ⟨2,1,9⟩, ⟨3,2,10⟩, ⟨4,3,10⟩, ⟨5,4,8⟩, ⟨6,5,10⟩, ⟨12,6,10⟩, ⟨5,4,10⟩] -- H
  | 12 => [⟨2,5,13⟩, ⟨2,5,12⟩] -- x2
  | 13 => [⟨2,5,13⟩, ⟨2,5,12⟩, ⟨8,1,0⟩, ⟨5,7,12⟩, ⟨1,2,13⟩, ⟨3,4,13⟩, ⟨4,6,13⟩, ⟨6,0,13⟩, ⟨1,2,12⟩, ⟨3,4,12⟩, ⟨4,6,12⟩, ⟨6,0,12⟩] -- x
  | 14 => [⟨2,5,15⟩] -- xs2
  | 15 => [⟨5,7,13⟩, ⟨5,7,12⟩, ⟨1,7,15⟩, ⟨1,7,14⟩, ⟨3,2,15⟩] -- xs
  | 16 => [⟨2,5,17⟩, ⟨2,5,16⟩] -- r2
  | 17 => [⟨2,5,17⟩, ⟨2,5,16⟩, ⟨14,1,0⟩, ⟨5,2,16⟩, ⟨1,3,17⟩, ⟨3,4,17⟩, ⟨4,6,17⟩, ⟨1,3,16⟩, ⟨3,4,16⟩, ⟨4,6,16⟩] -- r
  | 18 => [⟨2,5,19⟩] -- rs2
  | 19 => [⟨5,2,17⟩, ⟨5,2,16⟩, ⟨1,2,19⟩, ⟨1,2,18⟩, ⟨3,3,19⟩] -- rs
  | 20 => [⟨2,5,21⟩, ⟨2,5,20⟩, ⟨16,3,21⟩, ⟨16,3,20⟩] -- c2
  | 21 => [⟨2,5,21⟩, ⟨2,5,20⟩, ⟨16,3,21⟩, ⟨16,3,20⟩, ⟨8,1,0⟩, ⟨5,7,20⟩, ⟨1,2,21⟩, ⟨3,4,21⟩, ⟨4,6,21⟩, ⟨6,0,21⟩, ⟨1,2,20⟩, ⟨3,4,20⟩, ⟨4,6,20⟩, ⟨6,0,20⟩] -- c
  | 22 => [⟨2,5,23⟩, ⟨16,3,23⟩] -- cs2
  | 23 => [⟨5,7,21⟩, ⟨5,7,20⟩, ⟨1,7,23⟩, ⟨1,7,22⟩, ⟨3,2,23⟩] -- cs
  | 24 => [⟨7,0,0⟩] -- hf
  | 25 => [⟨2,7,26⟩] -- h2
  | 26 => [⟨5,0,24⟩, ⟨5,0,25⟩, ⟨1,3,26⟩, ⟨3,4,26⟩, ⟨4,6,26⟩] -- h
  | 27 => [⟨2,7,28⟩] -- hs2
  | 28 => [⟨5,2,26⟩, ⟨1,2,28⟩, ⟨1,0,27⟩, ⟨3,3,28⟩] -- hs
  | 29 => [⟨5,0,24⟩, ⟨5,0,25⟩, ⟨5,0,29⟩, ⟨1,2,29⟩, ⟨4,2,29⟩, ⟨2,7,29⟩, ⟨3,3,29⟩] -- sink
  | _ => []
def roles : List Role := [
  ⟨17,1,.left,0,8⟩,
  ⟨111,4,.left,0,2⟩,
  ⟨112,8,.left,0,2⟩,
  ⟨10,2,.left,0,2⟩,
  ⟨4,7,.right,2,0⟩,
  ⟨13,7,.right,2,0⟩,
  ⟨15,1,.right,2,0⟩,
  ⟨9,10,.right,3,0⟩,
  ⟨18,11,.left,0,3⟩,
  ⟨12,10,.left,0,1⟩,
  ⟨20,1,.right,3,0⟩,
  ⟨21,2,.right,2,4⟩,
  ⟨22,5,.right,2,5⟩,
  ⟨23,3,.right,1,5⟩,
  ⟨24,0,.right,1,5⟩,
  ⟨25,8,.right,1,6⟩,
  ⟨26,1,.left,6,8⟩,
  ⟨26,0,.left,5,10⟩,
  ⟨6,0,.left,4,10⟩,
  ⟨6,0,.left,0,10⟩,
  ⟨7,3,.right,10,0⟩,
  ⟨11,4,.right,8,0⟩,
  ⟨2,5,.right,10,13⟩,
  ⟨2,5,.right,11,12⟩,
  ⟨2,5,.right,8,15⟩,
  ⟨2,5,.right,7,14⟩,
  ⟨3,6,.left,13,10⟩,
  ⟨3,6,.left,12,9⟩,
  ⟨3,6,.left,15,8⟩,
  ⟨3,6,.left,14,7⟩,
  ⟨9,7,.right,10,17⟩,
  ⟨9,7,.right,11,16⟩,
  ⟨9,7,.right,8,19⟩,
  ⟨9,7,.right,7,18⟩,
  ⟨10,8,.left,17,10⟩,
  ⟨10,8,.left,16,9⟩,
  ⟨10,8,.left,19,8⟩,
  ⟨10,8,.left,18,7⟩,
  ⟨16,9,.right,10,21⟩,
  ⟨16,9,.right,11,20⟩,
  ⟨16,9,.right,8,23⟩,
  ⟨16,9,.right,7,22⟩,
  ⟨2,5,.right,10,21⟩,
  ⟨2,5,.right,11,20⟩,
  ⟨2,5,.right,8,23⟩,
  ⟨2,5,.right,7,22⟩,
  ⟨3,6,.left,21,10⟩,
  ⟨3,6,.left,20,9⟩,
  ⟨3,6,.left,23,8⟩,
  ⟨3,6,.left,22,7⟩,
  ⟨5,0,.right,11,24⟩,
  ⟨5,0,.right,11,25⟩,
  ⟨14,11,.right,10,26⟩,
  ⟨8,10,.right,10,26⟩,
  ⟨1,11,.right,8,28⟩,
  ⟨1,0,.right,7,27⟩,
  ⟨2,8,.right,1,27⟩,
  ⟨3,8,.left,26,10⟩,
  ⟨3,1,.left,24,9⟩,
  ⟨3,1,.left,25,9⟩,
  ⟨113,2,.right,9,0⟩,
  ⟨3,8,.left,28,8⟩,
  ⟨3,1,.left,27,7⟩,
  ⟨14,11,.right,8,29⟩,
  ⟨8,11,.right,8,29⟩,
  ⟨5,0,.right,7,29⟩,
]

def targetRows : List Entry := [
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
  ⟨11,7,⟨7,.right,.work 1,some 0⟩⟩,
]
abbrev target : Table := ofEntries targetRows
def nursery (q a : Nat) : Bool := (q==4 && a==2)
def localDest : Destination → Bool
  | .work q => q<12
  | .halt => false

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem chart : UniqueKeys targetRows ∧ targetRows.length=92 ∧
    (targetRows.flatMap fun e=>[e.read,e.arm.write]).eraseDups.length=8 ∧
    (targetRows.map Entry.state).eraseDups.length=12 ∧
    ((targetRows.filter (fun e=>e.arm.pre.isSome)).map (fun e=>(e.state,e.read,e.arm)))=[(11,7,⟨7,.right,.work 1,some 0⟩)] ∧
    target 4 2=some ⟨2,.right,.work 2,none⟩ ∧
    target 2 6=none ∧ target 3 7=none ∧ target 9 5=none ∧ target 9 7=none ∧
    (∀ e∈targetRows, e.state<12 ∧ e.read<8 ∧ e.arm.write<8 ∧
      localDest e.arm.next=true) := by
  unfold UniqueKeys; decide

theorem closure : Closed raw target grammar roles nursery := by decide

/-- A paid logical read of zero must see physical zero. The extra base
    edges for dormant cells cannot license an actual read. -/
theorem zeroCheck : ∀ r ∈ roles, ∀ e ∈ grammar r.front, e.src = 0 →
    (raw r.src e.src).isSome = true → e.dst = 0 := by decide

theorem noDirtyRead {a b : Config} (s : Sim grammar roles a b)
    (p : Paid raw a) (z : a.tape a.head = 0) : b.tape b.head = 0 := by
  rcases s with ⟨r,hr,h,t,u,rfl,rfl,f,_⟩
  obtain ⟨j,e,_⟩ := f.pop
  rw [frontZero] at e
  exact zeroCheck r hr ⟨t h,u h,j⟩ e z p.2

end Z2EightInk92Bridge
#print axioms Z2EightInk92Bridge.chart
#print axioms Z2EightInk92Bridge.closure
