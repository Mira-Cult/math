import Z2RegularTransport
import Z2DirectStockCold

namespace Z2SevenInk100Bridge
open TMLib.Sparse TMLib.Stream Z2RegularTransport
open Z2DirectStockCold (raw)

def grammar : Grammar
  | 0 => [⟨0,0,0⟩, ⟨1,3,0⟩, ⟨2,2,0⟩, ⟨3,4,0⟩, ⟨4,3,0⟩, ⟨6,1,0⟩, ⟨7,6,0⟩, ⟨0,3,0⟩] -- base
  | 1 => [⟨0,0,1⟩] -- 0
  | 2 => [⟨1,2,2⟩, ⟨2,5,2⟩, ⟨3,1,2⟩, ⟨4,2,2⟩, ⟨6,6,8⟩, ⟨9,4,1⟩, ⟨12,0,2⟩] -- stock
  | 3 => [⟨11,3,2⟩] -- turn
  | 4 => [⟨8,6,0⟩] -- warm0
  | 5 => [⟨1,3,4⟩, ⟨3,4,5⟩] -- warm1
  | 6 => [⟨15,2,5⟩] -- warm2
  | 7 => [⟨1,2,8⟩, ⟨1,2,1⟩] -- X
  | 8 => [⟨1,2,8⟩, ⟨1,2,1⟩, ⟨3,1,8⟩, ⟨3,1,1⟩, ⟨2,5,7⟩, ⟨0,0,1⟩] -- S
  | 9 => [⟨5,1,10⟩] -- J
  | 10 => [⟨1,5,10⟩, ⟨2,4,10⟩, ⟨2,4,9⟩, ⟨3,1,10⟩, ⟨4,2,10⟩, ⟨5,6,8⟩, ⟨6,3,10⟩, ⟨12,5,10⟩] -- B
  | 11 => [⟨1,5,10⟩, ⟨2,4,10⟩, ⟨2,4,9⟩, ⟨3,1,10⟩, ⟨4,2,10⟩, ⟨5,6,8⟩, ⟨6,3,10⟩, ⟨12,5,10⟩, ⟨5,1,10⟩] -- H
  | 12 => [⟨2,3,13⟩, ⟨2,3,12⟩] -- x2
  | 13 => [⟨2,3,13⟩, ⟨2,3,12⟩, ⟨8,1,0⟩, ⟨5,4,12⟩, ⟨1,2,13⟩, ⟨3,4,13⟩, ⟨4,5,13⟩, ⟨6,6,13⟩, ⟨1,2,12⟩, ⟨3,4,12⟩, ⟨4,5,12⟩, ⟨6,6,12⟩] -- x
  | 14 => [⟨2,2,15⟩] -- xs2
  | 15 => [⟨5,0,13⟩, ⟨5,0,12⟩, ⟨1,3,15⟩, ⟨1,3,14⟩, ⟨3,4,15⟩] -- xs
  | 16 => [⟨2,1,17⟩, ⟨2,1,16⟩] -- r2
  | 17 => [⟨2,1,17⟩, ⟨2,1,16⟩, ⟨14,0,0⟩, ⟨5,6,16⟩, ⟨1,5,17⟩, ⟨3,6,17⟩, ⟨4,3,17⟩, ⟨1,5,16⟩, ⟨3,6,16⟩, ⟨4,3,16⟩] -- r
  | 18 => [⟨2,2,19⟩] -- rs2
  | 19 => [⟨5,0,17⟩, ⟨5,0,16⟩, ⟨1,5,19⟩, ⟨1,5,18⟩, ⟨3,4,19⟩] -- rs
  | 20 => [⟨2,3,21⟩, ⟨2,3,20⟩, ⟨16,0,21⟩, ⟨16,0,20⟩] -- c2
  | 21 => [⟨2,3,21⟩, ⟨2,3,20⟩, ⟨16,0,21⟩, ⟨16,0,20⟩, ⟨8,1,0⟩, ⟨5,4,20⟩, ⟨1,2,21⟩, ⟨3,4,21⟩, ⟨4,5,21⟩, ⟨6,6,21⟩, ⟨1,2,20⟩, ⟨3,4,20⟩, ⟨4,5,20⟩, ⟨6,6,20⟩] -- c
  | 22 => [⟨2,2,23⟩, ⟨16,6,23⟩] -- cs2
  | 23 => [⟨5,0,21⟩, ⟨5,0,20⟩, ⟨1,3,23⟩, ⟨1,3,22⟩, ⟨3,4,23⟩] -- cs
  | 24 => [⟨7,0,0⟩] -- hf
  | 25 => [⟨2,2,26⟩] -- h2
  | 26 => [⟨5,4,24⟩, ⟨5,4,25⟩, ⟨1,3,26⟩, ⟨3,4,26⟩, ⟨4,5,26⟩] -- h
  | 27 => [⟨2,5,28⟩] -- hs2
  | 28 => [⟨5,2,26⟩, ⟨1,3,28⟩, ⟨1,3,27⟩, ⟨3,6,28⟩] -- hs
  | 29 => [⟨5,2,24⟩, ⟨5,2,25⟩, ⟨5,3,29⟩, ⟨1,3,29⟩, ⟨4,3,29⟩, ⟨2,2,29⟩, ⟨3,4,29⟩] -- sink
  | _ => []
def roles : List Role := [
  ⟨17,10,.left,0,8⟩,
  ⟨111,12,.left,0,2⟩,
  ⟨112,8,.left,0,2⟩,
  ⟨10,2,.left,0,2⟩,
  ⟨4,1,.right,2,0⟩,
  ⟨13,1,.right,2,0⟩,
  ⟨15,0,.right,2,0⟩,
  ⟨9,11,.right,3,0⟩,
  ⟨18,5,.left,0,3⟩,
  ⟨12,0,.left,0,1⟩,
  ⟨20,1,.right,3,0⟩,
  ⟨21,14,.right,2,4⟩,
  ⟨22,5,.right,2,5⟩,
  ⟨23,11,.right,1,5⟩,
  ⟨24,0,.right,1,5⟩,
  ⟨25,4,.right,1,6⟩,
  ⟨26,10,.left,6,8⟩,
  ⟨26,3,.left,5,10⟩,
  ⟨6,3,.left,4,10⟩,
  ⟨6,3,.left,0,10⟩,
  ⟨7,4,.right,10,0⟩,
  ⟨11,5,.right,8,0⟩,
  ⟨2,6,.right,10,13⟩,
  ⟨2,6,.right,11,12⟩,
  ⟨2,1,.right,8,15⟩,
  ⟨2,1,.right,7,14⟩,
  ⟨3,7,.left,13,10⟩,
  ⟨3,7,.left,12,9⟩,
  ⟨3,8,.left,15,8⟩,
  ⟨3,8,.left,14,7⟩,
  ⟨9,9,.right,10,17⟩,
  ⟨9,9,.right,11,16⟩,
  ⟨9,6,.right,8,19⟩,
  ⟨9,6,.right,7,18⟩,
  ⟨10,10,.left,17,10⟩,
  ⟨10,10,.left,16,9⟩,
  ⟨10,2,.left,19,8⟩,
  ⟨10,2,.left,18,7⟩,
  ⟨16,11,.right,10,21⟩,
  ⟨16,11,.right,11,20⟩,
  ⟨16,12,.right,8,23⟩,
  ⟨16,12,.right,7,22⟩,
  ⟨2,6,.right,10,21⟩,
  ⟨2,6,.right,11,20⟩,
  ⟨2,1,.right,8,23⟩,
  ⟨2,1,.right,7,22⟩,
  ⟨3,7,.left,21,10⟩,
  ⟨3,7,.left,20,9⟩,
  ⟨3,8,.left,23,8⟩,
  ⟨3,8,.left,22,7⟩,
  ⟨5,8,.right,11,24⟩,
  ⟨5,8,.right,11,25⟩,
  ⟨14,13,.right,10,26⟩,
  ⟨8,14,.right,10,26⟩,
  ⟨1,9,.right,8,28⟩,
  ⟨1,9,.right,7,27⟩,
  ⟨2,4,.right,1,27⟩,
  ⟨3,3,.left,26,10⟩,
  ⟨3,3,.left,24,9⟩,
  ⟨3,3,.left,25,9⟩,
  ⟨113,7,.right,9,0⟩,
  ⟨3,10,.left,28,8⟩,
  ⟨3,10,.left,27,7⟩,
  ⟨14,1,.right,8,29⟩,
  ⟨8,1,.right,8,29⟩,
  ⟨5,1,.right,7,29⟩,
]

def targetRows : List Entry := [
  ⟨0,0,⟨2,.right,.work 4,none⟩⟩,
  ⟨0,1,⟨1,.right,.work 1,none⟩⟩,
  ⟨0,2,⟨3,.right,.work 0,none⟩⟩,
  ⟨0,3,⟨0,.left,.work 0,none⟩⟩,
  ⟨0,4,⟨4,.left,.work 12,none⟩⟩,
  ⟨0,5,⟨2,.right,.work 1,none⟩⟩,
  ⟨0,6,⟨0,.left,.work 0,none⟩⟩,
  ⟨1,0,⟨2,.left,.work 8,none⟩⟩,
  ⟨1,1,⟨4,.right,.work 1,none⟩⟩,
  ⟨1,2,⟨3,.right,.work 1,none⟩⟩,
  ⟨1,3,⟨6,.right,.work 14,none⟩⟩,
  ⟨1,4,⟨0,.left,.work 10,none⟩⟩,
  ⟨1,5,⟨2,.right,.work 1,none⟩⟩,
  ⟨1,6,⟨1,.left,.work 10,none⟩⟩,
  ⟨2,0,⟨6,.left,.work 10,none⟩⟩,
  ⟨2,1,⟨1,.right,.work 0,none⟩⟩,
  ⟨2,2,⟨5,.left,.work 2,none⟩⟩,
  ⟨2,3,⟨2,.left,.work 2,none⟩⟩,
  ⟨2,4,⟨1,.left,.work 2,none⟩⟩,
  ⟨2,5,⟨2,.left,.work 2,none⟩⟩,
  ⟨2,6,⟨6,.right,.work 0,none⟩⟩,
  ⟨3,0,⟨6,.right,.work 7,none⟩⟩,
  ⟨3,1,⟨3,.left,.work 3,none⟩⟩,
  ⟨3,2,⟨4,.left,.work 3,none⟩⟩,
  ⟨3,3,⟨5,.left,.work 3,none⟩⟩,
  ⟨3,4,⟨1,.left,.work 3,none⟩⟩,
  ⟨3,5,⟨2,.left,.work 3,none⟩⟩,
  ⟨3,6,⟨6,.right,.work 4,none⟩⟩,
  ⟨4,0,⟨2,.left,.work 10,none⟩⟩,
  ⟨4,1,⟨0,.right,.work 9,none⟩⟩,
  ⟨4,2,⟨1,.right,.work 11,none⟩⟩,
  ⟨4,3,⟨4,.right,.work 4,none⟩⟩,
  ⟨4,4,⟨0,.right,.work 8,none⟩⟩,
  ⟨4,5,⟨1,.right,.work 6,none⟩⟩,
  ⟨4,6,⟨6,.right,.work 5,none⟩⟩,
  ⟨5,0,⟨0,.left,.work 0,none⟩⟩,
  ⟨5,1,⟨4,.right,.work 5,none⟩⟩,
  ⟨5,2,⟨3,.right,.work 5,none⟩⟩,
  ⟨5,3,⟨3,.right,.work 11,none⟩⟩,
  ⟨5,4,⟨4,.right,.work 11,none⟩⟩,
  ⟨5,5,⟨6,.right,.work 5,none⟩⟩,
  ⟨5,6,⟨6,.right,.work 1,some 0⟩⟩,
  ⟨6,0,⟨1,.left,.work 2,none⟩⟩,
  ⟨6,1,⟨4,.right,.work 6,none⟩⟩,
  ⟨6,2,⟨5,.right,.work 6,none⟩⟩,
  ⟨6,3,⟨6,.right,.work 6,none⟩⟩,
  ⟨6,4,⟨3,.right,.work 6,none⟩⟩,
  ⟨6,5,⟨2,.right,.work 6,none⟩⟩,
  ⟨6,6,⟨0,.right,.work 1,none⟩⟩,
  ⟨7,0,⟨3,.right,.work 6,none⟩⟩,
  ⟨7,1,⟨3,.right,.work 4,none⟩⟩,
  ⟨7,2,⟨5,.left,.work 7,none⟩⟩,
  ⟨7,3,⟨4,.left,.work 7,none⟩⟩,
  ⟨7,4,⟨1,.left,.work 7,none⟩⟩,
  ⟨7,5,⟨2,.left,.work 7,none⟩⟩,
  ⟨7,6,⟨3,.left,.work 7,none⟩⟩,
  ⟨8,0,⟨6,.left,.work 7,none⟩⟩,
  ⟨8,1,⟨4,.right,.work 13,none⟩⟩,
  ⟨8,2,⟨5,.left,.work 8,none⟩⟩,
  ⟨8,3,⟨2,.left,.work 8,none⟩⟩,
  ⟨8,4,⟨1,.left,.work 8,none⟩⟩,
  ⟨8,5,⟨4,.right,.work 14,none⟩⟩,
  ⟨8,6,⟨2,.right,.work 1,none⟩⟩,
  ⟨9,0,⟨5,.right,.work 4,none⟩⟩,
  ⟨9,1,⟨6,.right,.work 9,none⟩⟩,
  ⟨9,2,⟨3,.right,.work 9,none⟩⟩,
  ⟨9,4,⟨1,.right,.work 9,none⟩⟩,
  ⟨9,5,⟨5,.right,.work 9,none⟩⟩,
  ⟨9,6,⟨0,.right,.work 6,none⟩⟩,
  ⟨10,0,⟨4,.right,.work 4,none⟩⟩,
  ⟨10,1,⟨4,.left,.work 10,none⟩⟩,
  ⟨10,2,⟨6,.left,.work 3,none⟩⟩,
  ⟨10,3,⟨2,.left,.work 10,none⟩⟩,
  ⟨10,4,⟨6,.left,.work 2,none⟩⟩,
  ⟨10,5,⟨5,.left,.work 10,none⟩⟩,
  ⟨10,6,⟨1,.left,.work 10,none⟩⟩,
  ⟨11,0,⟨4,.right,.work 0,none⟩⟩,
  ⟨11,1,⟨4,.right,.work 11,none⟩⟩,
  ⟨11,2,⟨5,.right,.work 11,none⟩⟩,
  ⟨11,3,⟨6,.right,.work 1,none⟩⟩,
  ⟨11,4,⟨0,.right,.work 11,none⟩⟩,
  ⟨11,5,⟨2,.right,.work 11,none⟩⟩,
  ⟨11,6,⟨0,.right,.work 12,none⟩⟩,
  ⟨12,0,⟨3,.right,.work 1,none⟩⟩,
  ⟨12,1,⟨4,.right,.work 12,none⟩⟩,
  ⟨12,2,⟨3,.right,.work 12,none⟩⟩,
  ⟨12,3,⟨0,.left,.work 12,none⟩⟩,
  ⟨12,4,⟨1,.left,.work 12,none⟩⟩,
  ⟨12,5,⟨6,.right,.work 12,none⟩⟩,
  ⟨12,6,⟨3,.left,.work 5,none⟩⟩,
  ⟨13,1,⟨4,.right,.work 13,none⟩⟩,
  ⟨13,2,⟨3,.right,.work 14,none⟩⟩,
  ⟨13,4,⟨2,.right,.work 8,none⟩⟩,
  ⟨13,5,⟨3,.right,.work 13,none⟩⟩,
  ⟨13,6,⟨2,.right,.work 9,none⟩⟩,
  ⟨14,0,⟨3,.right,.work 5,none⟩⟩,
  ⟨14,1,⟨4,.right,.work 14,none⟩⟩,
  ⟨14,4,⟨2,.right,.work 8,none⟩⟩,
  ⟨14,5,⟨5,.right,.work 13,none⟩⟩,
  ⟨14,6,⟨2,.right,.work 9,none⟩⟩,
]
abbrev target : Table := ofEntries targetRows
def nursery (_ _ : Nat) : Bool := false
def localDest : Destination → Bool
  | .work q => q<15
  | .halt => false

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem chart : UniqueKeys targetRows ∧ targetRows.length=100 ∧
    (targetRows.flatMap fun e=>[e.read,e.arm.write]).eraseDups.length=7 ∧
    (targetRows.map Entry.state).eraseDups.length=15 ∧
    ((targetRows.filter (fun e=>e.arm.pre.isSome)).map (fun e=>(e.state,e.read,e.arm)))=[(5,6,⟨6,.right,.work 1,some 0⟩)] ∧
    target 9 3=none ∧ target 13 0=none ∧ target 13 3=none ∧ target 14 2=none ∧ target 14 3=none ∧
    (∀ e∈targetRows, e.state<15 ∧ e.read<7 ∧ e.arm.write<7 ∧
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

end Z2SevenInk100Bridge
#print axioms Z2SevenInk100Bridge.chart
#print axioms Z2SevenInk100Bridge.closure

#print axioms Z2SevenInk100Bridge.owners
