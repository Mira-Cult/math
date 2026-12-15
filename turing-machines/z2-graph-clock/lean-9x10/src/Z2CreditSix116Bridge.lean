import Z2RibbonProjection
import Z2DirectStockCold

namespace Z2CreditSix116Bridge
open TMLib.Sparse TMLib.Stream Z2RegularTransport
open Z2RibbonProjection
open Z2DirectStockCold (raw)

def grammar : Grammar
  | 0 => [⟨0,0,0⟩, ⟨1,0,0⟩, ⟨2,4,0⟩, ⟨3,1,0⟩, ⟨4,0,0⟩, ⟨6,3,0⟩, ⟨7,5,0⟩] -- base
  | 1 => [⟨0,0,1⟩] -- 0
  | 2 => [⟨1,4,2⟩, ⟨2,3,2⟩, ⟨3,2,2⟩, ⟨4,4,2⟩, ⟨6,5,8⟩, ⟨9,1,1⟩, ⟨12,0,2⟩] -- stock
  | 3 => [⟨11,5,2⟩] -- turn
  | 4 => [⟨8,5,0⟩] -- warm0
  | 5 => [⟨1,0,4⟩, ⟨3,1,5⟩] -- warm1
  | 6 => [⟨15,2,5⟩] -- warm2
  | 7 => [⟨1,4,8⟩, ⟨1,4,1⟩] -- X
  | 8 => [⟨1,4,8⟩, ⟨1,4,1⟩, ⟨3,2,8⟩, ⟨3,2,1⟩, ⟨2,3,7⟩, ⟨0,0,1⟩] -- S
  | 9 => [⟨5,4,10⟩] -- J
  | 10 => [⟨1,2,10⟩, ⟨2,3,10⟩, ⟨2,3,9⟩, ⟨3,4,10⟩, ⟨4,5,10⟩, ⟨5,1,8⟩, ⟨6,0,10⟩, ⟨12,2,10⟩] -- B
  | 11 => [⟨1,2,10⟩, ⟨2,3,10⟩, ⟨2,3,9⟩, ⟨3,4,10⟩, ⟨4,5,10⟩, ⟨5,1,8⟩, ⟨6,0,10⟩, ⟨12,2,10⟩, ⟨5,4,10⟩] -- H
  | 12 => [⟨2,0,13⟩, ⟨2,0,12⟩] -- x2
  | 13 => [⟨2,0,13⟩, ⟨2,0,12⟩, ⟨8,4,0⟩, ⟨5,1,12⟩, ⟨1,3,13⟩, ⟨3,1,13⟩, ⟨4,5,13⟩, ⟨6,2,13⟩, ⟨1,3,12⟩, ⟨3,1,12⟩, ⟨4,5,12⟩, ⟨6,2,12⟩] -- x
  | 14 => [⟨2,4,15⟩] -- xs2
  | 15 => [⟨5,3,13⟩, ⟨5,3,12⟩, ⟨1,0,15⟩, ⟨1,0,14⟩, ⟨3,1,15⟩] -- xs
  | 16 => [⟨2,3,17⟩, ⟨2,3,16⟩] -- r2
  | 17 => [⟨2,3,17⟩, ⟨2,3,16⟩, ⟨14,4,0⟩, ⟨5,0,16⟩, ⟨1,2,17⟩, ⟨3,0,17⟩, ⟨4,1,17⟩, ⟨1,2,16⟩, ⟨3,0,16⟩, ⟨4,1,16⟩] -- r
  | 18 => [⟨2,4,19⟩] -- rs2
  | 19 => [⟨5,2,17⟩, ⟨5,2,16⟩, ⟨1,1,19⟩, ⟨1,1,18⟩, ⟨3,0,19⟩] -- rs
  | 20 => [⟨2,4,21⟩, ⟨2,4,20⟩, ⟨16,3,21⟩, ⟨16,3,20⟩] -- c2
  | 21 => [⟨2,4,21⟩, ⟨2,4,20⟩, ⟨16,3,21⟩, ⟨16,3,20⟩, ⟨8,5,0⟩, ⟨5,1,20⟩, ⟨1,0,21⟩, ⟨3,1,21⟩, ⟨4,2,21⟩, ⟨1,0,20⟩, ⟨3,1,20⟩, ⟨4,2,20⟩] -- c
  | 22 => [⟨2,4,23⟩, ⟨16,5,23⟩] -- cs2
  | 23 => [⟨5,2,21⟩, ⟨5,2,20⟩, ⟨1,0,23⟩, ⟨1,0,22⟩, ⟨3,1,23⟩] -- cs
  | 24 => [⟨7,5,0⟩] -- hf
  | 25 => [⟨2,3,26⟩] -- h2
  | 26 => [⟨5,0,24⟩, ⟨5,0,25⟩, ⟨1,2,26⟩, ⟨3,0,26⟩, ⟨4,1,26⟩] -- h
  | 27 => [⟨2,3,28⟩] -- hs2
  | 28 => [⟨5,5,26⟩, ⟨1,0,28⟩, ⟨1,0,27⟩, ⟨3,2,28⟩] -- hs
  | 29 => [⟨5,1,24⟩, ⟨5,1,25⟩, ⟨5,0,29⟩, ⟨1,0,29⟩, ⟨4,0,29⟩, ⟨2,5,29⟩, ⟨3,1,29⟩] -- sink
  | 30 => [⟨1,2,30⟩, ⟨2,3,30⟩, ⟨2,3,32⟩, ⟨3,4,30⟩, ⟨4,5,30⟩, ⟨5,1,8⟩] -- credit B
  | 31 => [⟨1,2,30⟩, ⟨2,3,30⟩, ⟨2,3,32⟩, ⟨3,4,30⟩, ⟨4,5,30⟩, ⟨5,1,8⟩, ⟨5,4,30⟩] -- credit H
  | 32 => [⟨5,4,30⟩] -- credit J
  | _ => []
def roles : List Role := [
  ⟨17,11,.left,0,8⟩,
  ⟨111,13,.left,0,2⟩,
  ⟨112,15,.left,0,2⟩,
  ⟨10,12,.left,0,2⟩,
  ⟨4,4,.right,2,0⟩,
  ⟨13,4,.right,2,0⟩,
  ⟨15,13,.right,2,0⟩,
  ⟨9,17,.right,3,0⟩,
  ⟨18,18,.left,0,3⟩,
  ⟨12,14,.left,0,1⟩,
  ⟨20,6,.right,3,0⟩,
  ⟨21,18,.right,2,4⟩,
  ⟨22,17,.right,2,5⟩,
  ⟨23,6,.right,1,5⟩,
  ⟨24,7,.right,1,5⟩,
  ⟨25,12,.right,1,6⟩,
  ⟨26,12,.left,6,8⟩,
  ⟨26,10,.left,5,10⟩,
  ⟨6,10,.left,4,10⟩,
  ⟨6,10,.left,0,10⟩,
  ⟨7,3,.right,10,0⟩,
  ⟨11,14,.right,8,0⟩,
  ⟨2,2,.right,10,13⟩,
  ⟨2,2,.right,11,12⟩,
  ⟨2,4,.right,8,15⟩,
  ⟨2,4,.right,7,14⟩,
  ⟨3,19,.left,13,10⟩,
  ⟨3,19,.left,12,9⟩,
  ⟨3,15,.left,15,8⟩,
  ⟨3,15,.left,14,7⟩,
  ⟨9,7,.right,10,17⟩,
  ⟨9,7,.right,11,16⟩,
  ⟨9,9,.right,8,19⟩,
  ⟨9,9,.right,7,18⟩,
  ⟨10,16,.left,17,10⟩,
  ⟨10,16,.left,16,9⟩,
  ⟨10,10,.left,19,8⟩,
  ⟨10,10,.left,18,7⟩,
  ⟨16,8,.right,10,21⟩,
  ⟨16,8,.right,11,20⟩,
  ⟨16,17,.right,8,23⟩,
  ⟨16,17,.right,7,22⟩,
  ⟨2,9,.right,30,21⟩,
  ⟨2,9,.right,31,20⟩,
  ⟨2,4,.right,8,23⟩,
  ⟨2,4,.right,7,22⟩,
  ⟨3,1,.left,21,30⟩,
  ⟨3,1,.left,20,32⟩,
  ⟨3,15,.left,23,8⟩,
  ⟨3,15,.left,22,7⟩,
  ⟨5,18,.right,11,24⟩,
  ⟨5,18,.right,11,25⟩,
  ⟨14,5,.right,10,26⟩,
  ⟨8,6,.right,10,26⟩,
  ⟨1,5,.right,8,28⟩,
  ⟨1,18,.right,7,27⟩,
  ⟨2,8,.right,1,27⟩,
  ⟨3,16,.left,26,10⟩,
  ⟨3,16,.left,24,9⟩,
  ⟨3,16,.left,25,9⟩,
  ⟨113,19,.right,9,0⟩,
  ⟨3,11,.left,28,8⟩,
  ⟨3,11,.left,27,7⟩,
  ⟨14,17,.right,8,29⟩,
  ⟨8,17,.right,8,29⟩,
  ⟨5,17,.right,7,29⟩,
]

def targetRows : List Entry := [
  ⟨0,0,⟨4,.left,.work 5,none⟩⟩,
  ⟨0,5,⟨4,.right,.work 6,none⟩⟩,
  ⟨1,0,⟨2,.left,.work 1,none⟩⟩,
  ⟨1,1,⟨4,.left,.work 1,none⟩⟩,
  ⟨1,2,⟨5,.left,.work 1,none⟩⟩,
  ⟨1,3,⟨4,.right,.work 9,none⟩⟩,
  ⟨1,4,⟨3,.left,.work 1,none⟩⟩,
  ⟨1,5,⟨0,.right,.work 3,none⟩⟩,
  ⟨2,0,⟨2,.right,.work 2,none⟩⟩,
  ⟨2,1,⟨3,.right,.work 4,none⟩⟩,
  ⟨2,2,⟨3,.right,.work 2,none⟩⟩,
  ⟨2,3,⟨0,.right,.work 2,none⟩⟩,
  ⟨2,4,⟨1,.right,.work 2,none⟩⟩,
  ⟨2,5,⟨5,.right,.work 2,none⟩⟩,
  ⟨3,0,⟨1,.right,.work 3,none⟩⟩,
  ⟨3,1,⟨5,.right,.work 14,none⟩⟩,
  ⟨3,2,⟨4,.right,.work 2,none⟩⟩,
  ⟨3,3,⟨5,.right,.work 18,none⟩⟩,
  ⟨3,4,⟨4,.right,.work 7,none⟩⟩,
  ⟨3,5,⟨5,.right,.work 8,none⟩⟩,
  ⟨4,0,⟨4,.left,.work 15,none⟩⟩,
  ⟨4,1,⟨0,.left,.work 11,none⟩⟩,
  ⟨4,2,⟨1,.right,.work 4,none⟩⟩,
  ⟨4,3,⟨4,.right,.work 4,none⟩⟩,
  ⟨4,4,⟨0,.right,.work 4,none⟩⟩,
  ⟨4,5,⟨2,.left,.work 11,none⟩⟩,
  ⟨5,0,⟨3,.right,.work 8,none⟩⟩,
  ⟨5,1,⟨5,.right,.work 5,none⟩⟩,
  ⟨5,2,⟨2,.right,.work 5,none⟩⟩,
  ⟨5,3,⟨3,.right,.work 18,none⟩⟩,
  ⟨5,4,⟨0,.right,.work 5,none⟩⟩,
  ⟨5,5,⟨2,.right,.work 6,none⟩⟩,
  ⟨6,0,⟨1,.right,.work 7,none⟩⟩,
  ⟨6,1,⟨5,.right,.work 5,none⟩⟩,
  ⟨6,2,⟨1,.right,.work 5,none⟩⟩,
  ⟨6,3,⟨3,.right,.work 18,none⟩⟩,
  ⟨6,4,⟨0,.right,.work 6,none⟩⟩,
  ⟨6,5,⟨5,.right,.work 18,none⟩⟩,
  ⟨7,0,⟨2,.right,.work 12,none⟩⟩,
  ⟨7,1,⟨2,.right,.work 9,none⟩⟩,
  ⟨7,2,⟨2,.right,.work 7,none⟩⟩,
  ⟨7,3,⟨3,.right,.work 7,none⟩⟩,
  ⟨7,4,⟨0,.right,.work 7,none⟩⟩,
  ⟨7,5,⟨1,.right,.work 7,none⟩⟩,
  ⟨8,0,⟨4,.left,.work 11,none⟩⟩,
  ⟨8,1,⟨2,.right,.work 17,none⟩⟩,
  ⟨8,2,⟨0,.right,.work 8,none⟩⟩,
  ⟨8,3,⟨3,.right,.work 8,none⟩⟩,
  ⟨8,4,⟨1,.right,.work 8,none⟩⟩,
  ⟨8,5,⟨2,.right,.work 8,none⟩⟩,
  ⟨9,0,⟨2,.left,.work 10,none⟩⟩,
  ⟨9,1,⟨2,.right,.work 4,none⟩⟩,
  ⟨9,2,⟨0,.right,.work 9,none⟩⟩,
  ⟨9,3,⟨4,.right,.work 9,none⟩⟩,
  ⟨9,4,⟨1,.right,.work 9,none⟩⟩,
  ⟨9,5,⟨2,.right,.work 9,none⟩⟩,
  ⟨10,0,⟨2,.left,.work 10,none⟩⟩,
  ⟨10,1,⟨4,.left,.work 10,none⟩⟩,
  ⟨10,2,⟨1,.left,.work 16,none⟩⟩,
  ⟨10,3,⟨0,.left,.work 10,none⟩⟩,
  ⟨10,4,⟨3,.left,.work 10,none⟩⟩,
  ⟨10,5,⟨5,.right,.work 3,none⟩⟩,
  ⟨11,0,⟨4,.left,.work 11,none⟩⟩,
  ⟨11,1,⟨5,.left,.work 12,none⟩⟩,
  ⟨11,2,⟨2,.left,.work 11,none⟩⟩,
  ⟨11,3,⟨3,.left,.work 11,none⟩⟩,
  ⟨11,4,⟨1,.left,.work 10,none⟩⟩,
  ⟨11,5,⟨1,.left,.work 16,none⟩⟩,
  ⟨12,0,⟨4,.left,.work 12,none⟩⟩,
  ⟨12,1,⟨2,.left,.work 12,none⟩⟩,
  ⟨12,2,⟨1,.left,.work 10,none⟩⟩,
  ⟨12,3,⟨3,.right,.work 13,none⟩⟩,
  ⟨12,4,⟨3,.left,.work 12,none⟩⟩,
  ⟨12,5,⟨5,.right,.work 13,none⟩⟩,
  ⟨13,0,⟨0,.left,.work 13,none⟩⟩,
  ⟨13,1,⟨2,.left,.work 13,none⟩⟩,
  ⟨13,2,⟨3,.right,.work 4,none⟩⟩,
  ⟨13,3,⟨4,.right,.work 4,none⟩⟩,
  ⟨13,4,⟨0,.right,.work 13,none⟩⟩,
  ⟨13,5,⟨5,.left,.work 18,none⟩⟩,
  ⟨14,0,⟨0,.left,.work 14,none⟩⟩,
  ⟨14,1,⟨1,.left,.work 13,none⟩⟩,
  ⟨14,2,⟨1,.right,.work 14,none⟩⟩,
  ⟨14,3,⟨5,.right,.work 14,none⟩⟩,
  ⟨14,4,⟨0,.right,.work 14,none⟩⟩,
  ⟨14,5,⟨0,.left,.work 14,none⟩⟩,
  ⟨15,0,⟨4,.left,.work 15,none⟩⟩,
  ⟨15,1,⟨2,.left,.work 15,none⟩⟩,
  ⟨15,2,⟨1,.left,.work 1,none⟩⟩,
  ⟨15,3,⟨1,.left,.work 19,none⟩⟩,
  ⟨15,4,⟨3,.left,.work 15,none⟩⟩,
  ⟨15,5,⟨4,.right,.work 4,none⟩⟩,
  ⟨16,0,⟨4,.left,.work 16,none⟩⟩,
  ⟨16,1,⟨5,.left,.work 16,none⟩⟩,
  ⟨16,2,⟨2,.left,.work 16,none⟩⟩,
  ⟨16,3,⟨3,.left,.work 16,none⟩⟩,
  ⟨16,4,⟨1,.right,.work 3,none⟩⟩,
  ⟨16,5,⟨5,.right,.work 19,none⟩⟩,
  ⟨17,0,⟨0,.right,.work 4,none⟩⟩,
  ⟨17,1,⟨1,.right,.work 6,none⟩⟩,
  ⟨17,2,⟨1,.right,.work 17,none⟩⟩,
  ⟨17,3,⟨5,.right,.work 17,none⟩⟩,
  ⟨17,4,⟨0,.right,.work 17,none⟩⟩,
  ⟨17,5,⟨5,.right,.work 4,none⟩⟩,
  ⟨18,0,⟨0,.right,.work 17,none⟩⟩,
  ⟨18,1,⟨1,.right,.work 17,none⟩⟩,
  ⟨18,2,⟨0,.right,.work 6,none⟩⟩,
  ⟨18,3,⟨5,.right,.work 0,none⟩⟩,
  ⟨18,4,⟨0,.right,.work 5,none⟩⟩,
  ⟨18,5,⟨5,.right,.work 6,some 0⟩⟩,
  ⟨19,0,⟨3,.left,.work 19,none⟩⟩,
  ⟨19,1,⟨4,.left,.work 19,none⟩⟩,
  ⟨19,2,⟨0,.left,.work 19,none⟩⟩,
  ⟨19,3,⟨2,.left,.work 19,none⟩⟩,
  ⟨19,4,⟨0,.right,.work 3,none⟩⟩,
  ⟨19,5,⟨5,.left,.work 19,none⟩⟩,
]
abbrev target : Table := ofEntries targetRows
def nursery (q a : Nat) : Bool := (q==0 && a==0) || (q==18 && a==3) || (q==0 && a==5)
def localDest : Destination → Bool
  | .work q => q<20
  | .halt => false

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem chart : UniqueKeys targetRows ∧ targetRows.length=116 ∧
    (targetRows.flatMap fun e=>[e.read,e.arm.write]).eraseDups.length=6 ∧
    (targetRows.map Entry.state).eraseDups.length=20 ∧
    ((targetRows.filter (fun e=>e.arm.pre.isSome)).map (fun e=>(e.state,e.read,e.arm)))=[(18,5,⟨5,.right,.work 6,some 0⟩)] ∧
    target 0 0=some ⟨4,.left,.work 5,none⟩ ∧
    target 18 3=some ⟨5,.right,.work 0,none⟩ ∧
    target 0 5=some ⟨4,.right,.work 6,none⟩ ∧
    target 0 1=none ∧ target 0 2=none ∧ target 0 3=none ∧ target 0 4=none ∧
    (∀ e∈targetRows, e.state<20 ∧ e.read<6 ∧ e.arm.write<6 ∧
      localDest e.arm.next=true) := by
  unfold UniqueKeys; decide

/-- Every claimed continuing slot has a logical owner, even when it
    also runs during the silent blank initializer. -/
theorem owners : ∀ x ∈ targetRows, nursery x.state x.read = false →
    ∃ r ∈ roles, r.dst = x.state ∧ ∃ e ∈ grammar r.front,
      e.dst = x.read ∧ (raw r.src e.src).isSome = true := by decide

/-- Type map from the three credit-return types back to general B/H/J. -/
def dropCredit : Nat → Nat
  | 30 => 10
  | 31 => 11
  | 32 => 9
  | k => k

theorem creditLaw : Law grammar dropCredit := by
  have finite : ∀ i ∈ List.range 33, ∀ e ∈ grammar i,
      (⟨e.src,e.dst,dropCredit e.tail⟩ : Edge) ∈ grammar (dropCredit i) := by decide
  intro i
  by_cases h : i < 33
  · exact finite i (List.mem_range.mpr h)
  · obtain ⟨n,rfl⟩ : ∃ n, i=n+33 := ⟨i-33,by omega⟩
    change ∀ e ∈ ([] : List Edge), _
    simp

theorem closure : ProjectedClosed raw target grammar dropCredit roles nursery := by decide

/-- A paid logical read of zero must see physical zero. This is not assumed for other logical letters. -/
theorem zeroCheck : ∀ r ∈ roles, ∀ e ∈ grammar r.front, e.src = 0 →
    (raw r.src e.src).isSome = true → e.dst = 0 := by decide

theorem noDirtyRead {a b : Config} (s : Sim grammar roles a b)
    (p : Paid raw a) (z : a.tape a.head = 0) : b.tape b.head = 0 := by
  rcases s with ⟨r,hr,h,t,u,rfl,rfl,f,_⟩
  obtain ⟨j,e,_⟩ := f.pop
  rw [frontZero] at e
  exact zeroCheck r hr ⟨t h,u h,j⟩ e z p.2

end Z2CreditSix116Bridge
#print axioms Z2CreditSix116Bridge.chart
#print axioms Z2CreditSix116Bridge.closure

#print axioms Z2CreditSix116Bridge.owners

#print axioms Z2CreditSix116Bridge.creditLaw
