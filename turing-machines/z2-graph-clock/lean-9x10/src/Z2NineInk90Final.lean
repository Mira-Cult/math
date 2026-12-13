import Z2NineInk90Bridge
import Z2DirectStockCompleteGrow

namespace Z2NineInk90Final
open TMLib.Sparse TMLib.Stream Z2RegularTransport Z2WarmExact Z2NineInk90Bridge

abbrev old := system Z2DirectStockCold.raw 0
abbrev V := system target 0

private def coldLogical : List (Int × Nat) := [(0,7),(1,1),(2,3),(3,2),(4,1),(3,5),(2,3),(1,7),(0,9),(-1,1),(0,2),(-1,7),(0,7),(1,5),(2,3),(3,5),(4,1),(5,2),(6,1),(5,2),(4,1),(3,5),(2,3),(1,5),(0,0),(1,0),(0,7),(1,1),(2,14),(3,5),(4,1),(5,2),(6,1),(7,3),(6,1),(5,2),(4,1),(3,5),(2,3),(3,7),(4,1),(5,7),(6,1),(7,3),(8,0),(7,9),(6,7),(5,9),(4,1),(5,7),(6,4),(5,2),(6,4),(7,5),(6,4),(5,2),(4,1),(3,0),(4,1),(5,2),(6,4),(7,0),(6,1),(5,5),(4,7),(3,7),(4,0),(5,5),(6,1),(7,1),(6,1),(5,5),(4,1),(5,7),(6,1),(7,1),(8,0),(7,0),(6,0),(5,0),(4,0),(3,0),(2,9)]
private def coldIssued : List (Int × Nat) := [(0,8),(1,8),(2,7),(1,3),(0,8),(1,1),(0,8),(1,1),(2,8),(3,0),(2,0),(1,2),(0,0),(-1,8),(0,8),(1,5),(0,8),(1,2),(2,1),(3,6),(4,7),(3,7),(2,5),(1,4),(0,8),(1,7),(2,3),(3,8),(4,8),(5,7),(4,7),(3,7),(2,5),(1,2),(2,0),(3,8),(4,8),(5,8),(6,4),(5,7),(4,7),(3,7),(2,1),(3,8),(4,2),(5,2),(6,1),(7,0),(6,2),(5,8),(4,8),(3,0),(2,1),(3,8),(4,5),(3,6),(4,2),(5,5),(4,5),(3,7),(2,4),(1,5),(0,6),(1,2),(2,1),(3,6),(4,2),(5,2),(6,0),(5,7),(4,7),(3,7),(2,5),(1,4),(0,3),(-1,8),(0,5),(1,0),(2,2),(3,6),(4,6),(5,6),(6,8),(7,7),(6,3),(5,7),(4,7),(3,7),(2,5),(1,7),(0,8),(1,2),(2,0),(3,8),(4,8),(5,8),(6,2),(7,8),(8,4),(7,7),(6,3),(5,7),(4,7),(3,7),(2,1),(3,8),(4,2),(5,2),(6,8),(7,2),(8,1),(9,0),(8,2),(7,8),(6,0),(5,2),(6,8),(7,5),(6,6),(7,2),(8,0),(7,7),(6,7),(5,4),(4,4),(3,8),(4,7),(5,1),(6,8),(7,8),(8,7),(7,7),(6,7),(5,4),(4,2),(5,7),(6,8),(7,8),(8,8),(9,7),(8,7),(7,7),(6,7),(5,2),(6,8),(7,2),(8,2),(9,2),(10,0),(9,0),(8,0),(7,0),(6,0),(5,0),(4,0),(3,0),(2,2)]
private def writeAll (L : List (Int×Nat)) := L.foldl (fun t e => patch t e.1 e.2) (fun _ : Int => (0:Nat))
def start (tag one endMark : Nat) (x : Int) :=
  if x = -1 ∨ x=0 then tag else if x=1 then one else if x=2 then endMark else 0

def bare (x : Int) := start 7 1 9 x
def livePaint (x : Int) := start 8 2 2 x

set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

private theorem tapes :
    writeAll coldLogical = start 7 1 9 ∧ writeAll coldIssued = livePaint := by
  constructor <;> funext x
  all_goals by_cases h0 : x= -1
  all_goals try subst x; decide
  all_goals by_cases h1 : x= 0
  all_goals try subst x; decide
  all_goals by_cases h2 : x= 1
  all_goals try subst x; decide
  all_goals by_cases h3 : x= 2
  all_goals try subst x; decide
  all_goals by_cases h4 : x= 3
  all_goals try subst x; decide
  all_goals by_cases h5 : x= 4
  all_goals try subst x; decide
  all_goals by_cases h6 : x= 5
  all_goals try subst x; decide
  all_goals by_cases h7 : x= 6
  all_goals try subst x; decide
  all_goals by_cases h8 : x= 7
  all_goals try subst x; decide
  all_goals by_cases h9 : x= 8
  all_goals try subst x; decide
  all_goals by_cases h10 : x= 9
  all_goals try subst x; decide
  all_goals by_cases h11 : x= 10
  all_goals try subst x; decide
  · simp [writeAll,coldLogical,start,patch,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  · simp [writeAll,coldIssued,livePaint,start,patch,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]

theorem coldA : old.run 83=C 111 1 (start 7 1 9) ∧
    old.wordFrom (Config.blank 0) 83=[] := by
  rw [←tapes.1]
  exact ⟨rfl,by decide⟩

theorem coldB : V.run 157=C 3 1 livePaint ∧
    V.wordFrom (Config.blank 0) 157=[] := by
  rw [←tapes.2]
  exact ⟨rfl,by decide⟩

def A (n : Nat) := old.run (83+n)
def B (n : Nat) := V.run (157+n)
private theorem paidA (n : Nat) : Paid Z2DirectStockCold.raw (A n) := by
  simpa [A,Paid] using Z2DirectStockCompleteGrow.recurrenceAndPaid.2 (83+n)

private theorem stepA (n : Nat) : step Z2DirectStockCold.raw (A n) =
    (A (n+1), (old.step (old.run (83+n))).2) := by rfl

theorem seam : Sim grammar roles (A 0) (B 0) := by
  unfold A B
  rw [Nat.add_zero,Nat.add_zero,coldA.1,coldB.1]
  refine ⟨⟨111,3,.left,0,2⟩,by decide,1,bare,livePaint,rfl,rfl,?_,?_⟩
  · refine ⟨fun _=>0,rfl,?_⟩
    rintro (_|(_|(_|i)))
    · decide
    · decide
    · decide
    · have e : front .left 1 bare livePaint (i+3)=(0,0) := by
        simp [front,bare,livePaint,start]; split_ifs <;> omega
      rw [e]
      change (⟨0,0,0⟩ : Edge) ∈ grammar 0
      decide
  · refine ⟨fun i=>if i=0 then 2 else 1,rfl,?_⟩
    rintro (_|i)
    · decide
    · have e : back .left 1 bare livePaint (i+1)=(0,0) := by
        simp [back,bare,livePaint,start]; split_ifs <;> omega
      rw [e]
      change (⟨0,0,1⟩ : Edge) ∈ grammar 1
      decide

theorem shared (n : Nat) : Sim grammar roles (A n) (B n) ∧
    old.wordFrom (Config.blank 0) (83+n) = V.wordFrom (Config.blank 0) (157+n) := by
  induction n with
  | zero => exact ⟨seam,coldA.2.trans coldB.2.symm⟩
  | succ n ih =>
    obtain ⟨link,marks⟩ := ih
    have h := forward closure link (paidA n)
    rw [stepA] at h
    refine ⟨h.1,?_⟩
    rw [←Nat.add_assoc,←Nat.add_assoc,WordEventSystem.wordFrom_add,
        WordEventSystem.wordFrom_add V,marks]
    exact congrArg (fun r => V.wordFrom (Config.blank 0) (157+n) ++ r) h.2.1

theorem aligned (n : Nat) : (old.run (83+n)).head=(V.run (157+n)).head ∧
    old.wordFrom (Config.blank 0) (83+n)=V.wordFrom (Config.blank 0) (157+n) := by
  exact ⟨(shared n).1.head.1,(shared n).2⟩

/-- From blank: every position in the event stream is a real PRE0,
    and every step has an explicitly present moving arm. -/
theorem recurrenceAndPaid : PRE0Recurs V ∧ ∀ n, Paid target (V.run n) := by
  constructor
  · intro k
    obtain ⟨p,len,n,rest,h⟩ := Z2DirectStockCompleteGrow.recurrenceAndPaid.1 k
    change old.wordFrom (Config.blank 0) n=_ at h
    have ha : 83≤n := by
      by_contra tooShort
      have done := coldA.2
      rw [show 83=n+(83-n) by omega,WordEventSystem.wordFrom_add,h] at done
      simp at done
    obtain ⟨m,rfl⟩ : ∃ m, n=83+m := ⟨n-83,by omega⟩
    exact ⟨p,len,157+m,rest,(shared m).2.symm.trans h⟩
  · apply paidOnBlank_of_liveOnBlank
    intro n
    exact run_live_of_later target 0 (by omega : n≤157+n) (shared n).1.head.2

end Z2NineInk90Final
#print axioms Z2NineInk90Final.aligned
#print axioms Z2NineInk90Final.recurrenceAndPaid
