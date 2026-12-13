import Z2Prelude93WarmExact

namespace Z2Prelude93BootExact
open TMLib.Sparse TMLib.Stream Z2WarmExact

def firstTape (x : Int) : Nat :=
  if x= -1 ∨ x=0 ∨ x=3 then 6 else
  if x=1 ∨ x=4 ∨ x=5 then 2 else
  if x=2 ∨ x=6 then 3 else 0

def bootWrites : List (Int × Nat) := [(0,1),(1,2),(0,1),(-1,6),(0,27),(1,2),(2,3),(3,5),(4,2),(3,5),(2,3),(1,2),(0,6),(1,23),(2,3),(3,5),(4,2),(5,2),(4,2),(3,5),(2,3),(1,2),(2,32),(3,5),(4,2),(5,2),(6,3),(5,2),(4,2),(3,5),(2,3),(3,6),(4,2),(5,2),(6,3)]

theorem bootWritesEq :
    bootWrites.foldl (fun t (x,v) => patch t x v) (fun (_ : Int) => (0 : Nat)) = firstTape := by
  funext x
  by_cases n:x= -1
  · subst x; decide
  by_cases z:x=0
  · subst x; decide
  by_cases a:x=1
  · subst x; decide
  by_cases b:x=2
  · subst x; decide
  by_cases c:x=3
  · subst x; decide
  by_cases d:x=4
  · subst x; decide
  by_cases e:x=5
  · subst x; decide
  by_cases f:x=6
  · subst x; decide
  simp [bootWrites,patch,firstTape,n,z,a,b,c,d,e,f]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem exactBoot :
    Leg raw (Config.blank 22) 35 (C 19 7 firstTape) [] := by
  constructor
  · change C 19 7 (bootWrites.foldl (fun t (x,v) => patch t x v) (fun (_ : Int) => (0 : Nat))) = C 19 7 firstTape
    rw [bootWritesEq]
  · decide

theorem exactBootPaid (i : Nat) (hi : i<35) :
    Paid raw ((system raw 22).advance (Config.blank 22) i) :=
  exactBoot.paid_before rfl hi

#print axioms exactBoot
#print axioms exactBootPaid
end Z2Prelude93BootExact
