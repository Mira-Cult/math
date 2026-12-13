import Z2RegularTransport
import Z2DirectStockCold

namespace Z2Entry81Bridge
open TMLib.Sparse TMLib.Stream Z2RegularTransport
open Z2DirectStockCold (raw)

def grammar : Grammar
  | 0 => [⟨0,0,0⟩, ⟨1,1,0⟩, ⟨2,0,0⟩, ⟨3,2,0⟩, ⟨4,1,0⟩, ⟨6,7,0⟩, ⟨7,3,0⟩] -- base
  | 1 => [⟨0,0,1⟩] -- 0
  | 2 => [⟨1,6,2⟩, ⟨2,8,2⟩, ⟨3,4,2⟩, ⟨4,6,2⟩, ⟨6,3,8⟩, ⟨9,2,1⟩, ⟨12,1,2⟩] -- stock
  | 3 => [⟨11,3,2⟩] -- turn
  | 4 => [⟨8,3,0⟩] -- warm0
  | 5 => [⟨1,1,4⟩, ⟨3,2,5⟩] -- warm1
  | 6 => [⟨15,5,5⟩] -- warm2
  | 7 => [⟨1,8,8⟩, ⟨1,8,1⟩] -- X
  | 8 => [⟨1,8,8⟩, ⟨1,8,1⟩, ⟨3,4,8⟩, ⟨3,4,1⟩, ⟨2,5,7⟩, ⟨0,0,1⟩] -- S
  | 9 => [⟨5,8,10⟩] -- J
  | 10 => [⟨1,4,10⟩, ⟨2,5,10⟩, ⟨2,5,9⟩, ⟨3,6,10⟩, ⟨4,7,10⟩, ⟨5,8,8⟩, ⟨6,9,10⟩, ⟨12,4,10⟩] -- B
  | 11 => [⟨1,4,10⟩, ⟨2,5,10⟩, ⟨2,5,9⟩, ⟨3,6,10⟩, ⟨4,7,10⟩, ⟨5,8,8⟩, ⟨6,9,10⟩, ⟨12,4,10⟩, ⟨5,8,10⟩] -- H
  | 12 => [⟨2,0,13⟩, ⟨2,0,12⟩] -- x2
  | 13 => [⟨2,0,13⟩, ⟨2,0,12⟩, ⟨8,8,0⟩, ⟨5,5,12⟩, ⟨1,1,13⟩, ⟨3,2,13⟩, ⟨4,4,13⟩, ⟨6,7,13⟩, ⟨1,1,12⟩, ⟨3,2,12⟩, ⟨4,4,12⟩, ⟨6,7,12⟩] -- x
  | 14 => [⟨2,0,15⟩] -- xs2
  | 15 => [⟨5,5,13⟩, ⟨5,5,12⟩, ⟨1,5,15⟩, ⟨1,5,14⟩, ⟨3,1,15⟩] -- xs
  | 16 => [⟨2,9,17⟩, ⟨2,9,16⟩] -- r2
  | 17 => [⟨2,9,17⟩, ⟨2,9,16⟩, ⟨14,5,0⟩, ⟨5,0,16⟩, ⟨1,2,17⟩, ⟨3,1,17⟩, ⟨4,7,17⟩, ⟨1,2,16⟩, ⟨3,1,16⟩, ⟨4,7,16⟩] -- r
  | 18 => [⟨2,9,19⟩] -- rs2
  | 19 => [⟨5,0,17⟩, ⟨5,0,16⟩, ⟨1,0,19⟩, ⟨1,0,18⟩, ⟨3,2,19⟩] -- rs
  | 20 => [⟨2,0,21⟩, ⟨2,0,20⟩, ⟨16,6,21⟩, ⟨16,6,20⟩] -- c2
  | 21 => [⟨2,0,21⟩, ⟨2,0,20⟩, ⟨16,6,21⟩, ⟨16,6,20⟩, ⟨8,8,0⟩, ⟨5,5,20⟩, ⟨1,1,21⟩, ⟨3,2,21⟩, ⟨4,4,21⟩, ⟨6,7,21⟩, ⟨1,1,20⟩, ⟨3,2,20⟩, ⟨4,4,20⟩, ⟨6,7,20⟩] -- c
  | 22 => [⟨2,0,23⟩, ⟨16,6,23⟩] -- cs2
  | 23 => [⟨5,5,21⟩, ⟨5,5,20⟩, ⟨1,5,23⟩, ⟨1,5,22⟩, ⟨3,1,23⟩] -- cs
  | 24 => [⟨7,6,0⟩] -- hf
  | 25 => [⟨2,9,26⟩] -- h2
  | 26 => [⟨5,0,24⟩, ⟨5,0,25⟩, ⟨1,2,26⟩, ⟨3,1,26⟩, ⟨4,7,26⟩] -- h
  | 27 => [⟨2,9,28⟩] -- hs2
  | 28 => [⟨5,0,26⟩, ⟨1,0,28⟩, ⟨1,0,27⟩, ⟨3,2,28⟩] -- hs
  | 29 => [⟨5,0,24⟩, ⟨5,0,25⟩, ⟨5,0,29⟩, ⟨1,0,29⟩, ⟨4,0,29⟩, ⟨2,9,29⟩, ⟨3,2,29⟩] -- sink
  | _ => []
def roles : List Role := [
  ⟨17,7,.left,0,8⟩,
  ⟨111,2,.left,0,2⟩,
  ⟨112,3,.left,0,2⟩,
  ⟨10,4,.left,0,2⟩,
  ⟨4,5,.right,2,0⟩,
  ⟨13,5,.right,2,0⟩,
  ⟨15,4,.right,2,0⟩,
  ⟨9,9,.right,3,0⟩,
  ⟨18,6,.left,0,3⟩,
  ⟨12,1,.left,0,1⟩,
  ⟨20,8,.right,3,0⟩,
  ⟨21,6,.right,2,4⟩,
  ⟨22,9,.right,2,5⟩,
  ⟨23,6,.right,1,5⟩,
  ⟨24,2,.right,1,5⟩,
  ⟨25,7,.right,1,6⟩,
  ⟨26,8,.left,6,8⟩,
  ⟨26,8,.left,5,10⟩,
  ⟨6,8,.left,4,10⟩,
  ⟨6,8,.left,0,10⟩,
  ⟨7,6,.right,10,0⟩,
  ⟨11,1,.right,8,0⟩,
  ⟨2,7,.right,10,13⟩,
  ⟨2,7,.right,11,12⟩,
  ⟨2,7,.right,8,15⟩,
  ⟨2,7,.right,7,14⟩,
  ⟨3,8,.left,13,10⟩,
  ⟨3,8,.left,12,9⟩,
  ⟨3,8,.left,15,8⟩,
  ⟨3,8,.left,14,7⟩,
  ⟨9,9,.right,10,17⟩,
  ⟨9,9,.right,11,16⟩,
  ⟨9,9,.right,8,19⟩,
  ⟨9,9,.right,7,18⟩,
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
  ⟨2,3,.right,1,27⟩,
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
  ⟨0,0,⟨3,.right,.work 8,none⟩⟩,
  ⟨1,0,⟨0,.left,.work 1,none⟩⟩,
  ⟨1,1,⟨0,.left,.work 1,none⟩⟩,
  ⟨1,2,⟨2,.left,.work 2,none⟩⟩,
  ⟨1,3,⟨0,.left,.work 1,none⟩⟩,
  ⟨1,4,⟨2,.right,.work 1,none⟩⟩,
  ⟨1,5,⟨3,.right,.work 1,none⟩⟩,
  ⟨1,8,⟨1,.right,.work 1,none⟩⟩,
  ⟨2,0,⟨5,.right,.work 7,none⟩⟩,
  ⟨2,1,⟨1,.left,.work 2,none⟩⟩,
  ⟨2,2,⟨4,.left,.work 2,none⟩⟩,
  ⟨2,3,⟨3,.left,.work 6,none⟩⟩,
  ⟨2,4,⟨1,.right,.work 2,none⟩⟩,
  ⟨2,5,⟨6,.right,.work 2,none⟩⟩,
  ⟨2,6,⟨2,.right,.work 2,none⟩⟩,
  ⟨2,7,⟨4,.right,.work 2,none⟩⟩,
  ⟨2,8,⟨5,.right,.work 2,none⟩⟩,
  ⟨3,0,⟨8,.left,.work 3,none⟩⟩,
  ⟨3,1,⟨6,.left,.work 3,none⟩⟩,
  ⟨3,2,⟨4,.left,.work 3,none⟩⟩,
  ⟨3,3,⟨0,.right,.work 5,none⟩⟩,
  ⟨3,4,⟨0,.right,.work 4,none⟩⟩,
  ⟨3,5,⟨2,.right,.work 6,none⟩⟩,
  ⟨3,6,⟨3,.right,.work 8,none⟩⟩,
  ⟨3,7,⟨7,.left,.work 3,none⟩⟩,
  ⟨3,8,⟨0,.right,.work 5,none⟩⟩,
  ⟨3,9,⟨5,.left,.work 3,none⟩⟩,
  ⟨4,0,⟨8,.left,.work 4,none⟩⟩,
  ⟨4,1,⟨6,.left,.work 4,none⟩⟩,
  ⟨4,2,⟨4,.left,.work 4,none⟩⟩,
  ⟨4,3,⟨3,.right,.work 4,none⟩⟩,
  ⟨4,4,⟨7,.right,.work 5,none⟩⟩,
  ⟨4,5,⟨9,.right,.work 3,none⟩⟩,
  ⟨4,6,⟨1,.right,.work 4,none⟩⟩,
  ⟨4,7,⟨7,.right,.work 4,none⟩⟩,
  ⟨4,8,⟨0,.right,.work 5,none⟩⟩,
  ⟨5,0,⟨9,.right,.work 3,none⟩⟩,
  ⟨5,1,⟨6,.left,.work 3,none⟩⟩,
  ⟨5,2,⟨0,.left,.work 7,none⟩⟩,
  ⟨5,3,⟨4,.left,.work 7,none⟩⟩,
  ⟨5,4,⟨2,.right,.work 5,none⟩⟩,
  ⟨5,5,⟨9,.right,.work 3,none⟩⟩,
  ⟨5,6,⟨1,.right,.work 5,none⟩⟩,
  ⟨5,7,⟨2,.right,.work 4,none⟩⟩,
  ⟨5,8,⟨0,.right,.work 5,none⟩⟩,
  ⟨6,0,⟨2,.right,.work 2,none⟩⟩,
  ⟨6,1,⟨1,.right,.work 9,none⟩⟩,
  ⟨6,2,⟨2,.right,.work 9,none⟩⟩,
  ⟨6,3,⟨3,.right,.work 8,some 0⟩⟩,
  ⟨6,4,⟨8,.right,.work 7,none⟩⟩,
  ⟨6,5,⟨6,.right,.work 3,none⟩⟩,
  ⟨6,6,⟨5,.right,.work 9,none⟩⟩,
  ⟨6,7,⟨8,.right,.work 2,none⟩⟩,
  ⟨6,8,⟨3,.right,.work 1,none⟩⟩,
  ⟨6,9,⟨2,.right,.work 6,none⟩⟩,
  ⟨7,0,⟨8,.left,.work 8,none⟩⟩,
  ⟨7,1,⟨8,.left,.work 7,none⟩⟩,
  ⟨7,2,⟨3,.left,.work 4,none⟩⟩,
  ⟨7,4,⟨1,.right,.work 7,none⟩⟩,
  ⟨7,5,⟨0,.right,.work 7,none⟩⟩,
  ⟨7,6,⟨2,.right,.work 7,none⟩⟩,
  ⟨7,7,⟨4,.right,.work 7,none⟩⟩,
  ⟨7,8,⟨5,.right,.work 7,none⟩⟩,
  ⟨7,9,⟨7,.right,.work 7,none⟩⟩,
  ⟨8,0,⟨5,.left,.work 8,none⟩⟩,
  ⟨8,1,⟨4,.left,.work 8,none⟩⟩,
  ⟨8,2,⟨6,.left,.work 8,none⟩⟩,
  ⟨8,3,⟨3,.right,.work 6,none⟩⟩,
  ⟨8,4,⟨7,.left,.work 8,none⟩⟩,
  ⟨8,5,⟨8,.left,.work 8,none⟩⟩,
  ⟨8,6,⟨0,.right,.work 7,none⟩⟩,
  ⟨8,7,⟨9,.left,.work 8,none⟩⟩,
  ⟨8,8,⟨1,.right,.work 6,none⟩⟩,
  ⟨9,0,⟨4,.left,.work 3,none⟩⟩,
  ⟨9,2,⟨2,.right,.work 6,none⟩⟩,
  ⟨9,3,⟨3,.right,.work 5,none⟩⟩,
  ⟨9,4,⟨2,.right,.work 9,none⟩⟩,
  ⟨9,5,⟨9,.right,.work 9,none⟩⟩,
  ⟨9,6,⟨1,.right,.work 9,none⟩⟩,
  ⟨9,7,⟨7,.right,.work 9,none⟩⟩,
  ⟨9,8,⟨0,.right,.work 9,none⟩⟩,
]
abbrev target : Table := ofEntries targetRows
def nursery (q _ : Nat) : Bool := q==0
def localDest : Destination → Bool
  | .work q => 0<q && q<10
  | .halt => false

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem chart : UniqueKeys targetRows ∧ targetRows.length=81 ∧
    (targetRows.flatMap fun e=>[e.read,e.arm.write]).eraseDups.length=10 ∧
    (targetRows.map Entry.state).eraseDups.length=10 ∧
    ((targetRows.filter (fun e=>e.arm.pre.isSome)).map (fun e=>(e.state,e.read,e.arm)))=[(6,3,⟨3,.right,.work 8,some 0⟩)] ∧
    target 0 0=some ⟨3,.right,.work 8,none⟩ ∧
    target 0 1=none ∧ target 0 2=none ∧ target 0 3=none ∧ target 0 4=none ∧ target 0 5=none ∧ target 0 6=none ∧ target 0 7=none ∧ target 0 8=none ∧ target 0 9=none ∧ target 1 6=none ∧ target 1 7=none ∧ target 1 9=none ∧ target 2 9=none ∧ target 4 9=none ∧ target 5 9=none ∧ target 7 3=none ∧ target 8 9=none ∧ target 9 1=none ∧ target 9 9=none ∧
    (∀ e∈targetRows, e.state<10 ∧ e.read<10 ∧ e.arm.write<10 ∧
      localDest e.arm.next=true) := by
  unfold UniqueKeys; decide

theorem closure : Closed raw target grammar roles nursery := by decide

theorem positiveTarget {q a : Nat} {arm : Arm} (h : target q a=some arm) :
    ∃ k, arm.next = .work k ∧ k ≠ 0 := by
  change ((targetRows.find? fun e : Entry => e.state == q && e.read == a).map Entry.arm) = some arm at h
  cases eq : List.find? (fun e : Entry => e.state == q && e.read == a) targetRows with
  | none => simp [eq] at h
  | some r =>
    have ok : localDest r.arm.next=true := by
      have all : ∀ x∈targetRows, localDest x.arm.next=true := by decide
      exact all r (List.mem_of_find?_eq_some eq)
    have same : r.arm=arm := by simpa [eq] using h
    rw [same] at ok
    cases tag : arm.next with
    | halt => simp [tag, localDest] at ok
    | work k =>
      simp [tag, localDest] at ok
      exact ⟨k,rfl,by omega⟩

end Z2Entry81Bridge
#print axioms Z2Entry81Bridge.chart
#print axioms Z2Entry81Bridge.closure
#print axioms Z2Entry81Bridge.positiveTarget

