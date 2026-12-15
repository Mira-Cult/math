import Z2RegularTransport
import Z2DirectStockCold

namespace Z2Orphan82Bridge
open TMLib.Sparse TMLib.Stream Z2RegularTransport
open Z2DirectStockCold (raw)

def grammar : Grammar
  | 0 => [⟨0,0,0⟩, ⟨1,3,0⟩, ⟨2,4,0⟩, ⟨3,2,0⟩, ⟨4,3,0⟩, ⟨6,9,0⟩, ⟨7,7,0⟩, ⟨0,7,0⟩, ⟨0,3,0⟩, ⟨0,2,0⟩] -- base
  | 1 => [⟨0,0,1⟩] -- 0
  | 2 => [⟨1,5,2⟩, ⟨2,1,2⟩, ⟨3,6,2⟩, ⟨4,5,2⟩, ⟨6,2,8⟩, ⟨9,9,1⟩, ⟨12,3,2⟩] -- stock
  | 3 => [⟨11,7,2⟩] -- turn
  | 4 => [⟨8,7,0⟩] -- warm0
  | 5 => [⟨1,3,4⟩, ⟨3,2,5⟩] -- warm1
  | 6 => [⟨15,6,5⟩] -- warm2
  | 7 => [⟨1,1,8⟩, ⟨1,1,1⟩] -- X
  | 8 => [⟨1,1,8⟩, ⟨1,1,1⟩, ⟨3,5,8⟩, ⟨3,5,1⟩, ⟨2,8,7⟩, ⟨0,0,1⟩] -- S
  | 9 => [⟨5,1,10⟩] -- J
  | 10 => [⟨1,6,10⟩, ⟨2,8,10⟩, ⟨2,8,9⟩, ⟨3,5,10⟩, ⟨4,4,10⟩, ⟨5,1,8⟩, ⟨6,9,10⟩, ⟨12,6,10⟩] -- B
  | 11 => [⟨1,6,10⟩, ⟨2,8,10⟩, ⟨2,8,9⟩, ⟨3,5,10⟩, ⟨4,4,10⟩, ⟨5,1,8⟩, ⟨6,9,10⟩, ⟨12,6,10⟩, ⟨5,1,10⟩] -- H
  | 12 => [⟨2,4,13⟩, ⟨2,4,12⟩] -- x2
  | 13 => [⟨2,4,13⟩, ⟨2,4,12⟩, ⟨8,1,0⟩, ⟨5,6,12⟩, ⟨1,3,13⟩, ⟨3,2,13⟩, ⟨4,0,13⟩, ⟨6,9,13⟩, ⟨1,3,12⟩, ⟨3,2,12⟩, ⟨4,0,12⟩, ⟨6,9,12⟩] -- x
  | 14 => [⟨2,4,15⟩] -- xs2
  | 15 => [⟨5,6,13⟩, ⟨5,6,12⟩, ⟨1,6,15⟩, ⟨1,6,14⟩, ⟨3,2,15⟩] -- xs
  | 16 => [⟨2,5,17⟩, ⟨2,5,16⟩] -- r2
  | 17 => [⟨2,5,17⟩, ⟨2,5,16⟩, ⟨14,8,0⟩, ⟨5,4,16⟩, ⟨1,2,17⟩, ⟨3,3,17⟩, ⟨4,9,17⟩, ⟨1,2,16⟩, ⟨3,3,16⟩, ⟨4,9,16⟩] -- r
  | 18 => [⟨2,5,19⟩] -- rs2
  | 19 => [⟨5,4,17⟩, ⟨5,4,16⟩, ⟨1,4,19⟩, ⟨1,4,18⟩, ⟨3,3,19⟩] -- rs
  | 20 => [⟨2,4,21⟩, ⟨2,4,20⟩, ⟨16,8,21⟩, ⟨16,8,20⟩] -- c2
  | 21 => [⟨2,4,21⟩, ⟨2,4,20⟩, ⟨16,8,21⟩, ⟨16,8,20⟩, ⟨8,1,0⟩, ⟨5,6,20⟩, ⟨1,3,21⟩, ⟨3,2,21⟩, ⟨4,0,21⟩, ⟨6,9,21⟩, ⟨1,3,20⟩, ⟨3,2,20⟩, ⟨4,0,20⟩, ⟨6,9,20⟩] -- c
  | 22 => [⟨2,4,23⟩, ⟨16,8,23⟩] -- cs2
  | 23 => [⟨5,6,21⟩, ⟨5,6,20⟩, ⟨1,6,23⟩, ⟨1,6,22⟩, ⟨3,2,23⟩] -- cs
  | 24 => [⟨7,0,0⟩] -- hf
  | 25 => [⟨2,5,26⟩] -- h2
  | 26 => [⟨5,4,24⟩, ⟨5,4,25⟩, ⟨1,2,26⟩, ⟨3,3,26⟩, ⟨4,9,26⟩] -- h
  | 27 => [⟨2,5,28⟩] -- hs2
  | 28 => [⟨5,4,26⟩, ⟨1,4,28⟩, ⟨1,4,27⟩, ⟨3,3,28⟩] -- hs
  | 29 => [⟨5,4,24⟩, ⟨5,4,25⟩, ⟨5,4,29⟩, ⟨1,4,29⟩, ⟨4,4,29⟩, ⟨2,5,29⟩, ⟨3,3,29⟩] -- sink
  | _ => []
def roles : List Role := [
  ⟨17,1,.left,0,8⟩,
  ⟨111,2,.left,0,2⟩,
  ⟨112,3,.left,0,2⟩,
  ⟨10,4,.left,0,2⟩,
  ⟨4,5,.right,2,0⟩,
  ⟨13,5,.right,2,0⟩,
  ⟨15,4,.right,2,0⟩,
  ⟨9,6,.right,3,0⟩,
  ⟨18,0,.left,0,3⟩,
  ⟨12,7,.left,0,1⟩,
  ⟨20,8,.right,3,0⟩,
  ⟨21,0,.right,2,4⟩,
  ⟨22,6,.right,2,5⟩,
  ⟨23,4,.right,1,5⟩,
  ⟨24,2,.right,1,5⟩,
  ⟨25,7,.right,1,6⟩,
  ⟨26,8,.left,6,8⟩,
  ⟨26,8,.left,5,10⟩,
  ⟨6,8,.left,4,10⟩,
  ⟨6,8,.left,0,10⟩,
  ⟨7,0,.right,10,0⟩,
  ⟨11,1,.right,8,0⟩,
  ⟨2,7,.right,10,13⟩,
  ⟨2,7,.right,11,12⟩,
  ⟨2,7,.right,8,15⟩,
  ⟨2,7,.right,7,14⟩,
  ⟨3,8,.left,13,10⟩,
  ⟨3,8,.left,12,9⟩,
  ⟨3,8,.left,15,8⟩,
  ⟨3,8,.left,14,7⟩,
  ⟨9,6,.right,10,17⟩,
  ⟨9,6,.right,11,16⟩,
  ⟨9,6,.right,8,19⟩,
  ⟨9,6,.right,7,18⟩,
  ⟨10,3,.left,17,10⟩,
  ⟨10,3,.left,16,9⟩,
  ⟨10,3,.left,19,8⟩,
  ⟨10,3,.left,18,7⟩,
  ⟨16,2,.right,10,21⟩,
  ⟨16,2,.right,11,20⟩,
  ⟨16,2,.right,8,23⟩,
  ⟨16,2,.right,7,22⟩,
  ⟨2,7,.right,10,21⟩,
  ⟨2,7,.right,11,20⟩,
  ⟨2,7,.right,8,23⟩,
  ⟨2,7,.right,7,22⟩,
  ⟨3,8,.left,21,10⟩,
  ⟨3,8,.left,20,9⟩,
  ⟨3,8,.left,23,8⟩,
  ⟨3,8,.left,22,7⟩,
  ⟨5,3,.right,11,24⟩,
  ⟨5,3,.right,11,25⟩,
  ⟨14,5,.right,10,26⟩,
  ⟨8,4,.right,10,26⟩,
  ⟨1,5,.right,8,28⟩,
  ⟨1,3,.right,7,27⟩,
  ⟨2,0,.right,1,27⟩,
  ⟨3,3,.left,26,10⟩,
  ⟨3,3,.left,24,9⟩,
  ⟨3,3,.left,25,9⟩,
  ⟨113,8,.right,9,0⟩,
  ⟨3,3,.left,28,8⟩,
  ⟨3,3,.left,27,7⟩,
  ⟨14,5,.right,8,29⟩,
  ⟨8,5,.right,8,29⟩,
  ⟨5,3,.right,7,29⟩,
]

def targetRows : List Entry := [
  ⟨0,0,⟨1,.left,.work 3,none⟩⟩,
  ⟨0,1,⟨7,.right,.work 1,none⟩⟩,
  ⟨0,2,⟨2,.right,.work 6,none⟩⟩,
  ⟨0,3,⟨3,.right,.work 6,none⟩⟩,
  ⟨0,4,⟨1,.right,.work 2,none⟩⟩,
  ⟨0,5,⟨8,.right,.work 6,none⟩⟩,
  ⟨0,6,⟨1,.right,.work 7,none⟩⟩,
  ⟨0,7,⟨7,.right,.work 8,some 0⟩⟩,
  ⟨0,8,⟨0,.right,.work 3,none⟩⟩,
  ⟨0,9,⟨2,.right,.work 0,none⟩⟩,
  ⟨1,0,⟨0,.left,.work 7,none⟩⟩,
  ⟨1,1,⟨3,.right,.work 1,none⟩⟩,
  ⟨1,2,⟨2,.left,.work 4,none⟩⟩,
  ⟨1,3,⟨1,.left,.work 1,none⟩⟩,
  ⟨1,4,⟨1,.left,.work 8,none⟩⟩,
  ⟨1,5,⟨2,.right,.work 1,none⟩⟩,
  ⟨1,8,⟨7,.right,.work 1,none⟩⟩,
  ⟨2,0,⟨6,.right,.work 7,none⟩⟩,
  ⟨2,1,⟨6,.right,.work 2,none⟩⟩,
  ⟨2,2,⟨6,.left,.work 2,none⟩⟩,
  ⟨2,3,⟨3,.left,.work 2,none⟩⟩,
  ⟨2,4,⟨0,.right,.work 2,none⟩⟩,
  ⟨2,5,⟨2,.right,.work 2,none⟩⟩,
  ⟨2,6,⟨3,.right,.work 2,none⟩⟩,
  ⟨2,7,⟨7,.left,.work 0,none⟩⟩,
  ⟨2,8,⟨8,.right,.work 2,none⟩⟩,
  ⟨3,0,⟨7,.right,.work 8,none⟩⟩,
  ⟨3,1,⟨4,.right,.work 5,none⟩⟩,
  ⟨3,2,⟨6,.left,.work 3,none⟩⟩,
  ⟨3,3,⟨5,.left,.work 3,none⟩⟩,
  ⟨3,4,⟨1,.left,.work 3,none⟩⟩,
  ⟨3,5,⟨8,.left,.work 3,none⟩⟩,
  ⟨3,6,⟨4,.right,.work 4,none⟩⟩,
  ⟨3,7,⟨4,.right,.work 5,none⟩⟩,
  ⟨3,8,⟨2,.right,.work 0,none⟩⟩,
  ⟨3,9,⟨4,.left,.work 3,none⟩⟩,
  ⟨4,0,⟨2,.right,.work 2,none⟩⟩,
  ⟨4,1,⟨4,.right,.work 5,none⟩⟩,
  ⟨4,2,⟨6,.left,.work 4,none⟩⟩,
  ⟨4,3,⟨5,.left,.work 4,none⟩⟩,
  ⟨4,4,⟨1,.left,.work 4,none⟩⟩,
  ⟨4,5,⟨3,.right,.work 4,none⟩⟩,
  ⟨4,6,⟨9,.right,.work 5,none⟩⟩,
  ⟨4,7,⟨7,.right,.work 4,none⟩⟩,
  ⟨4,8,⟨5,.right,.work 3,none⟩⟩,
  ⟨4,9,⟨9,.right,.work 4,none⟩⟩,
  ⟨5,0,⟨5,.right,.work 0,none⟩⟩,
  ⟨5,1,⟨4,.right,.work 5,none⟩⟩,
  ⟨5,2,⟨5,.left,.work 1,none⟩⟩,
  ⟨5,3,⟨5,.left,.work 3,none⟩⟩,
  ⟨5,4,⟨2,.right,.work 4,none⟩⟩,
  ⟨5,5,⟨3,.right,.work 5,none⟩⟩,
  ⟨5,6,⟨2,.right,.work 5,none⟩⟩,
  ⟨5,8,⟨5,.right,.work 3,none⟩⟩,
  ⟨5,9,⟨0,.left,.work 1,none⟩⟩,
  ⟨6,0,⟨5,.left,.work 3,none⟩⟩,
  ⟨6,1,⟨4,.right,.work 6,none⟩⟩,
  ⟨6,4,⟨9,.right,.work 6,none⟩⟩,
  ⟨6,5,⟨3,.right,.work 6,none⟩⟩,
  ⟨6,6,⟨2,.right,.work 6,none⟩⟩,
  ⟨6,7,⟨7,.right,.work 5,none⟩⟩,
  ⟨6,8,⟨5,.right,.work 6,none⟩⟩,
  ⟨6,9,⟨2,.right,.work 4,none⟩⟩,
  ⟨7,0,⟨1,.left,.work 8,none⟩⟩,
  ⟨7,1,⟨6,.right,.work 7,none⟩⟩,
  ⟨7,2,⟨9,.left,.work 2,none⟩⟩,
  ⟨7,3,⟨0,.left,.work 7,none⟩⟩,
  ⟨7,4,⟨0,.right,.work 7,none⟩⟩,
  ⟨7,5,⟨2,.right,.work 7,none⟩⟩,
  ⟨7,6,⟨3,.right,.work 7,none⟩⟩,
  ⟨7,7,⟨0,.left,.work 7,none⟩⟩,
  ⟨7,8,⟨4,.right,.work 7,none⟩⟩,
  ⟨7,9,⟨9,.right,.work 7,none⟩⟩,
  ⟨8,0,⟨4,.left,.work 8,none⟩⟩,
  ⟨8,1,⟨3,.right,.work 0,none⟩⟩,
  ⟨8,2,⟨5,.left,.work 8,none⟩⟩,
  ⟨8,3,⟨6,.left,.work 8,none⟩⟩,
  ⟨8,4,⟨8,.left,.work 8,none⟩⟩,
  ⟨8,6,⟨1,.left,.work 8,none⟩⟩,
  ⟨8,7,⟨7,.right,.work 0,none⟩⟩,
  ⟨8,8,⟨4,.right,.work 7,none⟩⟩,
  ⟨8,9,⟨9,.left,.work 8,none⟩⟩,
]
abbrev target : Table := ofEntries targetRows
def noExclusions (_ _ : Nat) : Bool := false
def localDest : Destination → Bool
  | .work q => q<9
  | .halt => false

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem chart : UniqueKeys targetRows ∧ targetRows.length=82 ∧
    (targetRows.flatMap fun e=>[e.read,e.arm.write]).eraseDups.length=10 ∧
    (targetRows.map Entry.state).eraseDups.length=9 ∧
    ((targetRows.filter (fun e=>e.arm.pre.isSome)).map (fun e=>(e.state,e.read,e.arm)))=[(0,7,⟨7,.right,.work 8,some 0⟩)] ∧
    target 1 6=none ∧ target 1 7=none ∧ target 1 9=none ∧ target 2 9=none ∧ target 5 7=none ∧
    target 6 2=none ∧ target 6 3=none ∧ target 8 5=none ∧
    (∀ e∈targetRows, e.state<9 ∧ e.read<10 ∧ e.arm.write<10 ∧
      localDest e.arm.next=true) := by
  unfold UniqueKeys; decide

theorem closure : Closed raw target grammar roles noExclusions := by decide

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

end Z2Orphan82Bridge
#print axioms Z2Orphan82Bridge.chart
#print axioms Z2Orphan82Bridge.closure

