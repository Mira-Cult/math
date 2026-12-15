import Z2RegularTransport
import Z2DirectStockCold

namespace Z2SevenInk95Bridge
open TMLib.Sparse TMLib.Stream Z2RegularTransport
open Z2DirectStockCold (raw)

def grammar : Grammar
  | 0 => [⟨0,0,0⟩, ⟨1,5,0⟩, ⟨2,0,0⟩, ⟨3,1,0⟩, ⟨4,5,0⟩, ⟨6,2,0⟩, ⟨7,6,0⟩, ⟨0,1,0⟩, ⟨0,5,0⟩, ⟨0,6,0⟩] -- base
  | 1 => [⟨0,0,1⟩] -- 0
  | 2 => [⟨1,2,2⟩, ⟨2,4,2⟩, ⟨3,3,2⟩, ⟨4,2,2⟩, ⟨6,5,8⟩, ⟨9,1,1⟩, ⟨12,6,2⟩] -- stock
  | 3 => [⟨11,2,2⟩] -- turn
  | 4 => [⟨8,6,0⟩] -- warm0
  | 5 => [⟨1,5,4⟩, ⟨3,1,5⟩] -- warm1
  | 6 => [⟨15,1,5⟩] -- warm2
  | 7 => [⟨1,2,8⟩, ⟨1,2,1⟩] -- X
  | 8 => [⟨1,2,8⟩, ⟨1,2,1⟩, ⟨3,3,8⟩, ⟨3,3,1⟩, ⟨2,4,7⟩, ⟨0,0,1⟩] -- S
  | 9 => [⟨5,2,10⟩] -- J
  | 10 => [⟨1,3,10⟩, ⟨2,4,10⟩, ⟨2,4,9⟩, ⟨3,2,10⟩, ⟨4,5,10⟩, ⟨5,6,8⟩, ⟨6,1,10⟩, ⟨12,3,10⟩] -- B
  | 11 => [⟨1,3,10⟩, ⟨2,4,10⟩, ⟨2,4,9⟩, ⟨3,2,10⟩, ⟨4,5,10⟩, ⟨5,6,8⟩, ⟨6,1,10⟩, ⟨12,3,10⟩, ⟨5,2,10⟩] -- H
  | 12 => [⟨2,6,13⟩, ⟨2,6,12⟩] -- x2
  | 13 => [⟨2,6,13⟩, ⟨2,6,12⟩, ⟨8,2,0⟩, ⟨5,5,12⟩, ⟨1,1,13⟩, ⟨3,5,13⟩, ⟨4,4,13⟩, ⟨6,0,13⟩, ⟨1,1,12⟩, ⟨3,5,12⟩, ⟨4,4,12⟩, ⟨6,0,12⟩] -- x
  | 14 => [⟨2,0,15⟩] -- xs2
  | 15 => [⟨5,4,13⟩, ⟨5,4,12⟩, ⟨1,5,15⟩, ⟨1,5,14⟩, ⟨3,1,15⟩] -- xs
  | 16 => [⟨2,2,17⟩, ⟨2,2,16⟩] -- r2
  | 17 => [⟨2,2,17⟩, ⟨2,2,16⟩, ⟨14,0,0⟩, ⟨5,4,16⟩, ⟨1,1,17⟩, ⟨3,4,17⟩, ⟨4,3,17⟩, ⟨1,1,16⟩, ⟨3,4,16⟩, ⟨4,3,16⟩] -- r
  | 18 => [⟨2,2,19⟩] -- rs2
  | 19 => [⟨5,5,17⟩, ⟨5,5,16⟩, ⟨1,4,19⟩, ⟨1,4,18⟩, ⟨3,1,19⟩] -- rs
  | 20 => [⟨2,6,21⟩, ⟨2,6,20⟩, ⟨16,3,21⟩, ⟨16,3,20⟩] -- c2
  | 21 => [⟨2,6,21⟩, ⟨2,6,20⟩, ⟨16,3,21⟩, ⟨16,3,20⟩, ⟨8,2,0⟩, ⟨5,5,20⟩, ⟨1,1,21⟩, ⟨3,5,21⟩, ⟨4,4,21⟩, ⟨6,0,21⟩, ⟨1,1,20⟩, ⟨3,5,20⟩, ⟨4,4,20⟩, ⟨6,0,20⟩] -- c
  | 22 => [⟨2,0,23⟩, ⟨16,3,23⟩] -- cs2
  | 23 => [⟨5,4,21⟩, ⟨5,4,20⟩, ⟨1,5,23⟩, ⟨1,5,22⟩, ⟨3,1,23⟩] -- cs
  | 24 => [⟨7,3,0⟩] -- hf
  | 25 => [⟨2,4,26⟩] -- h2
  | 26 => [⟨5,6,24⟩, ⟨5,6,25⟩, ⟨1,1,26⟩, ⟨3,4,26⟩, ⟨4,3,26⟩] -- h
  | 27 => [⟨2,4,28⟩] -- hs2
  | 28 => [⟨5,5,26⟩, ⟨1,4,28⟩, ⟨1,6,27⟩, ⟨3,1,28⟩] -- hs
  | 29 => [⟨5,0,24⟩, ⟨5,0,25⟩, ⟨5,5,29⟩, ⟨1,5,29⟩, ⟨4,5,29⟩, ⟨2,0,29⟩, ⟨3,1,29⟩] -- sink
  | _ => []
def roles : List Role := [
  ⟨17,3,.left,0,8⟩,
  ⟨111,10,.left,0,2⟩,
  ⟨112,6,.left,0,2⟩,
  ⟨10,8,.left,0,2⟩,
  ⟨4,9,.right,2,0⟩,
  ⟨13,9,.right,2,0⟩,
  ⟨15,12,.right,2,0⟩,
  ⟨9,13,.right,3,0⟩,
  ⟨18,13,.left,0,3⟩,
  ⟨12,12,.left,0,1⟩,
  ⟨20,6,.right,3,0⟩,
  ⟨21,2,.right,2,4⟩,
  ⟨22,2,.right,2,5⟩,
  ⟨23,10,.right,1,5⟩,
  ⟨24,4,.right,1,5⟩,
  ⟨25,12,.right,1,6⟩,
  ⟨26,0,.left,6,8⟩,
  ⟨26,11,.left,5,10⟩,
  ⟨6,11,.left,4,10⟩,
  ⟨6,11,.left,0,10⟩,
  ⟨7,4,.right,10,0⟩,
  ⟨11,5,.right,8,0⟩,
  ⟨2,5,.right,10,13⟩,
  ⟨2,5,.right,11,12⟩,
  ⟨2,9,.right,8,15⟩,
  ⟨2,9,.right,7,14⟩,
  ⟨3,7,.left,13,10⟩,
  ⟨3,7,.left,12,9⟩,
  ⟨3,8,.left,15,8⟩,
  ⟨3,8,.left,14,7⟩,
  ⟨9,0,.right,10,17⟩,
  ⟨9,0,.right,11,16⟩,
  ⟨9,0,.right,8,19⟩,
  ⟨9,0,.right,7,18⟩,
  ⟨10,10,.left,17,10⟩,
  ⟨10,10,.left,16,9⟩,
  ⟨10,10,.left,19,8⟩,
  ⟨10,10,.left,18,7⟩,
  ⟨16,1,.right,10,21⟩,
  ⟨16,1,.right,11,20⟩,
  ⟨16,1,.right,8,23⟩,
  ⟨16,1,.right,7,22⟩,
  ⟨2,5,.right,10,21⟩,
  ⟨2,5,.right,11,20⟩,
  ⟨2,9,.right,8,23⟩,
  ⟨2,9,.right,7,22⟩,
  ⟨3,7,.left,21,10⟩,
  ⟨3,7,.left,20,9⟩,
  ⟨3,8,.left,23,8⟩,
  ⟨3,8,.left,22,7⟩,
  ⟨5,6,.right,11,24⟩,
  ⟨5,6,.right,11,25⟩,
  ⟨14,2,.right,10,26⟩,
  ⟨8,3,.right,10,26⟩,
  ⟨1,2,.right,8,28⟩,
  ⟨1,6,.right,7,27⟩,
  ⟨2,13,.right,1,27⟩,
  ⟨3,10,.left,26,10⟩,
  ⟨3,13,.left,24,9⟩,
  ⟨3,13,.left,25,9⟩,
  ⟨113,7,.right,9,0⟩,
  ⟨3,10,.left,28,8⟩,
  ⟨3,13,.left,27,7⟩,
  ⟨14,9,.right,8,29⟩,
  ⟨8,9,.right,8,29⟩,
  ⟨5,9,.right,7,29⟩,
]

def targetRows : List Entry := [
  ⟨0,0,⟨3,.left,.work 10,none⟩⟩,
  ⟨0,1,⟨6,.left,.work 11,none⟩⟩,
  ⟨0,2,⟨4,.right,.work 0,none⟩⟩,
  ⟨0,3,⟨1,.right,.work 0,none⟩⟩,
  ⟨0,4,⟨2,.right,.work 0,none⟩⟩,
  ⟨0,5,⟨3,.right,.work 0,none⟩⟩,
  ⟨0,6,⟨5,.right,.work 0,none⟩⟩,
  ⟨1,0,⟨5,.right,.work 9,none⟩⟩,
  ⟨1,2,⟨5,.right,.work 1,none⟩⟩,
  ⟨1,3,⟨1,.right,.work 1,none⟩⟩,
  ⟨1,4,⟨3,.right,.work 1,none⟩⟩,
  ⟨1,5,⟨4,.right,.work 1,none⟩⟩,
  ⟨1,6,⟨4,.right,.work 1,none⟩⟩,
  ⟨2,0,⟨4,.right,.work 13,none⟩⟩,
  ⟨2,1,⟨1,.right,.work 10,none⟩⟩,
  ⟨2,2,⟨4,.right,.work 2,none⟩⟩,
  ⟨2,3,⟨1,.right,.work 2,none⟩⟩,
  ⟨2,4,⟨4,.right,.work 6,none⟩⟩,
  ⟨2,5,⟨1,.right,.work 3,none⟩⟩,
  ⟨2,6,⟨5,.right,.work 2,none⟩⟩,
  ⟨3,0,⟨6,.left,.work 11,none⟩⟩,
  ⟨3,1,⟨5,.left,.work 8,none⟩⟩,
  ⟨3,2,⟨4,.right,.work 3,none⟩⟩,
  ⟨3,3,⟨3,.right,.work 2,none⟩⟩,
  ⟨3,4,⟨4,.right,.work 6,none⟩⟩,
  ⟨3,5,⟨2,.left,.work 3,none⟩⟩,
  ⟨3,6,⟨5,.right,.work 2,none⟩⟩,
  ⟨4,0,⟨1,.right,.work 12,none⟩⟩,
  ⟨4,1,⟨1,.right,.work 4,none⟩⟩,
  ⟨4,2,⟨0,.right,.work 0,none⟩⟩,
  ⟨4,3,⟨2,.right,.work 5,none⟩⟩,
  ⟨4,4,⟨3,.right,.work 6,none⟩⟩,
  ⟨4,5,⟨2,.right,.work 1,none⟩⟩,
  ⟨4,6,⟨6,.right,.work 5,none⟩⟩,
  ⟨5,0,⟨0,.left,.work 12,none⟩⟩,
  ⟨5,1,⟨0,.right,.work 5,none⟩⟩,
  ⟨5,2,⟨5,.right,.work 5,none⟩⟩,
  ⟨5,3,⟨1,.right,.work 5,none⟩⟩,
  ⟨5,4,⟨6,.right,.work 5,none⟩⟩,
  ⟨5,5,⟨4,.right,.work 5,none⟩⟩,
  ⟨5,6,⟨4,.right,.work 9,none⟩⟩,
  ⟨6,0,⟨4,.left,.work 6,none⟩⟩,
  ⟨6,1,⟨3,.left,.work 6,none⟩⟩,
  ⟨6,2,⟨6,.right,.work 2,none⟩⟩,
  ⟨6,3,⟨6,.right,.work 3,none⟩⟩,
  ⟨6,4,⟨5,.right,.work 8,none⟩⟩,
  ⟨6,5,⟨2,.left,.work 6,none⟩⟩,
  ⟨6,6,⟨0,.right,.work 9,none⟩⟩,
  ⟨7,0,⟨1,.left,.work 7,none⟩⟩,
  ⟨7,1,⟨3,.left,.work 7,none⟩⟩,
  ⟨7,2,⟨5,.right,.work 4,none⟩⟩,
  ⟨7,3,⟨6,.right,.work 5,none⟩⟩,
  ⟨7,4,⟨5,.left,.work 7,none⟩⟩,
  ⟨7,5,⟨2,.left,.work 7,none⟩⟩,
  ⟨7,6,⟨4,.left,.work 7,none⟩⟩,
  ⟨8,0,⟨4,.left,.work 8,none⟩⟩,
  ⟨8,1,⟨3,.left,.work 8,none⟩⟩,
  ⟨8,2,⟨2,.right,.work 12,none⟩⟩,
  ⟨8,3,⟨0,.right,.work 9,none⟩⟩,
  ⟨8,4,⟨6,.left,.work 7,none⟩⟩,
  ⟨8,5,⟨2,.left,.work 8,none⟩⟩,
  ⟨8,6,⟨6,.right,.work 12,none⟩⟩,
  ⟨9,0,⟨2,.left,.work 8,none⟩⟩,
  ⟨9,1,⟨0,.left,.work 3,none⟩⟩,
  ⟨9,2,⟨5,.right,.work 9,none⟩⟩,
  ⟨9,3,⟨1,.right,.work 9,none⟩⟩,
  ⟨9,4,⟨0,.right,.work 9,none⟩⟩,
  ⟨9,5,⟨3,.left,.work 3,none⟩⟩,
  ⟨9,6,⟨2,.left,.work 6,none⟩⟩,
  ⟨10,0,⟨1,.right,.work 4,none⟩⟩,
  ⟨10,1,⟨3,.left,.work 10,none⟩⟩,
  ⟨10,2,⟨4,.left,.work 10,none⟩⟩,
  ⟨10,3,⟨5,.left,.work 10,none⟩⟩,
  ⟨10,4,⟨2,.left,.work 10,none⟩⟩,
  ⟨10,5,⟨6,.left,.work 10,none⟩⟩,
  ⟨10,6,⟨2,.left,.work 13,none⟩⟩,
  ⟨11,0,⟨4,.left,.work 11,none⟩⟩,
  ⟨11,1,⟨2,.left,.work 11,none⟩⟩,
  ⟨11,2,⟨1,.left,.work 11,none⟩⟩,
  ⟨11,5,⟨3,.left,.work 11,none⟩⟩,
  ⟨11,6,⟨6,.right,.work 4,none⟩⟩,
  ⟨12,0,⟨2,.left,.work 0,none⟩⟩,
  ⟨12,1,⟨1,.left,.work 10,none⟩⟩,
  ⟨12,2,⟨5,.right,.work 12,none⟩⟩,
  ⟨12,3,⟨2,.right,.work 9,none⟩⟩,
  ⟨12,4,⟨0,.right,.work 9,none⟩⟩,
  ⟨12,5,⟨0,.left,.work 12,none⟩⟩,
  ⟨12,6,⟨0,.left,.work 12,none⟩⟩,
  ⟨13,0,⟨2,.left,.work 13,none⟩⟩,
  ⟨13,1,⟨1,.right,.work 13,none⟩⟩,
  ⟨13,2,⟨6,.right,.work 9,none⟩⟩,
  ⟨13,3,⟨6,.right,.work 7,none⟩⟩,
  ⟨13,4,⟨4,.left,.work 10,none⟩⟩,
  ⟨13,5,⟨5,.right,.work 13,none⟩⟩,
  ⟨13,6,⟨6,.right,.work 6,some 0⟩⟩,
]
abbrev target : Table := ofEntries targetRows
def nursery (q a : Nat) : Bool := (q==6 && a==4)
def localDest : Destination → Bool
  | .work q => q<14
  | .halt => false

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem chart : UniqueKeys targetRows ∧ targetRows.length=95 ∧
    (targetRows.flatMap fun e=>[e.read,e.arm.write]).eraseDups.length=7 ∧
    (targetRows.map Entry.state).eraseDups.length=14 ∧
    ((targetRows.filter (fun e=>e.arm.pre.isSome)).map (fun e=>(e.state,e.read,e.arm)))=[(13,6,⟨6,.right,.work 6,some 0⟩)] ∧
    target 6 4=some ⟨5,.right,.work 8,none⟩ ∧
    target 1 1=none ∧ target 11 3=none ∧ target 11 4=none ∧
    (∀ e∈targetRows, e.state<14 ∧ e.read<7 ∧ e.arm.write<7 ∧
      localDest e.arm.next=true) := by
  unfold UniqueKeys; decide

/-- Every claimed continuing slot has a logical owner, even when it
    also runs during the silent blank initializer. -/
theorem owners : ∀ x ∈ targetRows, nursery x.state x.read = false →
    ∃ r ∈ roles, r.dst = x.state ∧ ∃ e ∈ grammar r.front,
      e.dst = x.read ∧ (raw r.src e.src).isSome = true := by decide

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

end Z2SevenInk95Bridge
#print axioms Z2SevenInk95Bridge.chart
#print axioms Z2SevenInk95Bridge.closure

#print axioms Z2SevenInk95Bridge.owners
