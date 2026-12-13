import Z2SevenInk95Bridge
import Z2DirectStockCompleteGrow

namespace Z2SevenInk95Final
open TMLib.Sparse TMLib.Stream Z2RegularTransport Z2WarmExact Z2SevenInk95Bridge

abbrev old := system Z2DirectStockCold.raw 0
abbrev V := system target 0

private def coldLogical : List (Int × Nat) := [(0,7),(1,1),(2,3),(3,2),(4,1),(3,5),(2,3),(1,7),(0,9),(-1,1),(0,2),(-1,7),(0,7),(1,5),(2,3),(3,5),(4,1),(5,2),(6,1),(5,2),(4,1),(3,5),(2,3),(1,5),(0,0),(1,0),(0,7),(1,1),(2,14),(3,5),(4,1),(5,2),(6,1),(7,3),(6,1),(5,2),(4,1),(3,5),(2,3),(3,7),(4,1),(5,7),(6,1),(7,3),(8,0),(7,9),(6,7),(5,9),(4,1),(5,7),(6,4),(5,2),(6,4),(7,5),(6,4),(5,2),(4,1),(3,0),(4,1),(5,2),(6,4),(7,0),(6,1),(5,5),(4,7),(3,7),(4,0),(5,5),(6,1),(7,1),(6,1),(5,5),(4,1),(5,7),(6,1),(7,1),(8,0),(7,0),(6,0),(5,0),(4,0),(3,0),(2,9)]
private def coldIssued : List (Int × Nat) := [(0,3),(-1,1),(0,2),(1,0),(0,5),(1,2),(0,3),(1,4),(2,3),(1,2),(0,5),(-1,3),(-2,1),(-1,2),(0,4),(1,5),(2,1),(3,0),(2,1),(1,6),(0,2),(-1,4),(-2,3),(-3,1),(-2,2),(-1,6),(0,5),(1,4),(2,0),(1,4),(2,4),(1,5),(2,6),(1,2),(0,2),(-1,4),(-2,5),(-1,3),(0,6),(1,4),(2,5),(3,4),(4,2),(3,4),(2,6),(1,2),(0,2),(-1,6),(0,5),(1,0),(2,5),(3,2),(4,4),(5,3),(4,2),(3,4),(2,6),(1,1),(2,6),(3,6),(4,5),(5,1),(6,0),(5,1)]
private def writeAll (L : List (Int×Nat)) := L.foldl (fun t e => patch t e.1 e.2) (fun _ : Int => (0:Nat))
def start (tag one endMark : Nat) (x : Int) :=
  if x = -1 ∨ x=0 then tag else if x=1 then one else if x=2 then endMark else 0

def bare (x : Int) := start 7 1 9 (x-3)
def livePaint (x : Int) := if x = -3 then 1 else if x = -2 then 5 else if x = -1 then 6 else if x = 0 then 5 else if x = 1 then 1 else start 6 5 1 (x-3)

set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

private theorem tapes :
    writeAll coldLogical = start 7 1 9 ∧ writeAll coldIssued = livePaint := by
  constructor <;> funext x
  all_goals by_cases h3neg : x= -3
  all_goals try subst x; decide
  all_goals by_cases h2neg : x= -2
  all_goals try subst x; decide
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
  · simp [writeAll,coldLogical,start,patch,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  · simp [writeAll,coldIssued,livePaint,start,patch,h3neg,h2neg,h0,h1,h2,h3,h4,h5,h6,h7]
    split_ifs <;> omega

theorem coldA : old.run 83=C 111 1 (start 7 1 9) ∧
    old.wordFrom (Config.blank 0) 83=[] := by
  rw [←tapes.1]
  exact ⟨rfl,by decide⟩

theorem coldB : V.run 64=C 10 4 livePaint ∧
    V.wordFrom (Config.blank 0) 64=[] := by
  rw [←tapes.2]
  exact ⟨rfl,by decide⟩

def shift (c : Config) : Config := {c with head := c.head+3, tape := fun x=>c.tape (x-3)}

private theorem armShift (c : Config) (a : Arm) :
    applyArm (shift c) a = (shift (applyArm c a).1,(applyArm c a).2) := by
  cases c; rename_i q h t s
  cases a; rename_i w d dst pre
  have tapeEq : (fun i : Int => if i=h+3 then w else t (i-3)) =
      (fun x : Int => if x-3=h then w else t (x-3)) := by
    funext x
    have e : (x=h+3) ↔ (x-3=h) := by omega
    simp only [e]
  cases d <;> cases dst <;>
    simp only [shift,applyArm,Direction.move,show h+3-1=h-1+3 by omega,show h+3+1=h+1+3 by omega] <;>
      exact congrArg (fun z : Int→Nat => (Config.mk _ _ z _,pre.toList)) tapeEq

theorem stepShift (T : Table) (c : Config) :
    step T (shift c) = (shift (step T c).1,(step T c).2) := by
  have a : (shift c).tape (shift c).head=c.tape c.head := by simp [shift]
  cases cs:c.status with
  | halted => simp [step,shift,cs]
  | undefined => simp [step,shift,cs]
  | running =>
    have b : (shift c).status=.running := cs
    have q : (shift c).state=c.state := rfl
    simp only [step,a,q,b,cs]
    cases T c.state (c.tape c.head) with
    | none => rfl
    | some ar => exact armShift c ar

def A (n : Nat) := shift (old.run (83+n))
def B (n : Nat) := V.run (64+n)
private theorem paidA (n : Nat) : Paid Z2DirectStockCold.raw (A n) := by
  simpa [A,Paid,shift] using Z2DirectStockCompleteGrow.recurrenceAndPaid.2 (83+n)

private theorem stepA (n : Nat) : step Z2DirectStockCold.raw (A n) =
    (A (n+1), (old.step (old.run (83+n))).2) := by
  unfold A;rw [stepShift];rfl

theorem seam : Sim grammar roles (A 0) (B 0) := by
  unfold A B
  rw [Nat.add_zero,Nat.add_zero,coldA.1,coldB.1]
  refine ⟨⟨111,10,.left,0,2⟩,by decide,4,bare,livePaint,rfl,rfl,?_,?_⟩
  · refine ⟨fun _=>0,rfl,?_⟩
    rintro (_|(_|(_|(_|(_|(_|(_|(_|i))))))))
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · have e : front .left 4 bare livePaint (i+8)=(0,0) := by
        simp [front,bare,livePaint,start]; split_ifs <;> omega
      rw [e]
      change (⟨0,0,0⟩ : Edge) ∈ grammar 0
      decide
  · refine ⟨fun i=>if i=0 then 2 else 1,rfl,?_⟩
    rintro (_|i)
    · decide
    · have e : back .left 4 bare livePaint (i+1)=(0,0) := by
        simp [back,bare,livePaint,start]; split_ifs <;> omega
      rw [e]
      change (⟨0,0,1⟩ : Edge) ∈ grammar 1
      decide

theorem shared (n : Nat) : Sim grammar roles (A n) (B n) ∧
    old.wordFrom (Config.blank 0) (83+n) = V.wordFrom (Config.blank 0) (64+n) := by
  induction n with
  | zero => exact ⟨seam,coldA.2.trans coldB.2.symm⟩
  | succ n ih =>
    obtain ⟨link,marks⟩ := ih
    have h := forward closure link (paidA n)
    rw [stepA] at h
    refine ⟨h.1,?_⟩
    rw [←Nat.add_assoc,←Nat.add_assoc,WordEventSystem.wordFrom_add,
        WordEventSystem.wordFrom_add V,marks]
    exact congrArg (fun r => V.wordFrom (Config.blank 0) (64+n) ++ r) h.2.1

theorem aligned (n : Nat) : (old.run (83+n)).head+3=(V.run (64+n)).head ∧
    old.wordFrom (Config.blank 0) (83+n)=V.wordFrom (Config.blank 0) (64+n) := by
  exact ⟨(shared n).1.head.1,(shared n).2⟩

private theorem otherCell (T : Table) (c : Config) (x : Int) (hne : x ≠ c.head) :
    (step T c).1.tape x = c.tape x := by
  cases cs:c.status with
  | halted => simp [step,cs]
  | undefined => simp [step,cs]
  | running =>
    cases a:T c.state (c.tape c.head) with
    | none => simp [step,cs,a]
    | some ar => simp [step,cs,a,applyArm,hne]

/-- A disagreement between a logical zero and a physical nonzero is
    permanent and cannot be read on either side of the simulation. -/
theorem isolated (x : Int) (a : (A 0).tape x = 0) (b : (B 0).tape x ≠ 0) (n : Nat) :
    (A n).tape x = 0 ∧ (B n).tape x = (B 0).tape x ∧ (B n).head ≠ x := by
  have untouched (j : Nat) (z : (A j).tape x = 0) (e : (B j).tape x = (B 0).tape x) :
      (B j).head ≠ x := by
    intro hit
    have bad := noDirtyRead (shared j).1 (paidA j)
      (by rw [(shared j).1.head.1,hit]; exact z)
    rw [hit,e] at bad
    exact b bad
  induction n with
  | zero => exact ⟨a,rfl,untouched 0 a rfl⟩
  | succ n h =>
    have hz := otherCell Z2DirectStockCold.raw (A n) x (by rw [(shared n).1.head.1]; exact Ne.symm h.2.2)
    rw [stepA] at hz
    have hu := otherCell target (B n) x (Ne.symm h.2.2)
    have z : (A (n+1)).tape x = 0 := hz.trans h.1
    have e : (B (n+1)).tape x = (B 0).tape x := hu.trans h.2.1
    exact ⟨z,e,untouched _ z e⟩

theorem dormantCells (n : Nat) : ∀ x ∈ ([-3,-2,-1,0,1] : List Int),
    (B n).tape x = livePaint x ∧ (B n).head ≠ x := by
  have startA : A 0=C 111 4 bare := by unfold A;rw [Nat.add_zero,coldA.1];rfl
  have startB : B 0=C 10 4 livePaint := coldB.1
  intro x hx
  have z : (A 0).tape x = 0 := by
    rw [startA]
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  have e : (B 0).tape x ≠ 0 := by
    rw [startB]
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  have h := (isolated x z e n).2
  rw [startB] at h
  exact h

private theorem unitStep (T : Table) (c : Config) :
    c.head-1 ≤ (step T c).1.head := by
  cases cs:c.status with
  | halted => simp [step,cs]
  | undefined => simp [step,cs]
  | running =>
    cases a:T c.state (c.tape c.head) with
    | none => simp [step,cs,a]
    | some ar => cases h:ar.dir <;> simp [step,cs,a,applyArm,h,Direction.move]; omega

/-- After the exact paid seam, even the nearest junk cell is never reached. -/
theorem rightOfPadding (n : Nat) : 1 < (B n).head := by
  induction n with
  | zero => unfold B; rw [Nat.add_zero,coldB.1]; decide
  | succ n ih =>
    have b : (B n).head-1 ≤ (B (n+1)).head := unitStep target (B n)
    have g := (dormantCells (n+1) 1 (by decide)).2
    omega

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
    exact ⟨p,len,64+m,rest,(shared m).2.symm.trans h⟩
  · apply paidOnBlank_of_liveOnBlank
    intro n
    exact run_live_of_later target 0 (by omega : n≤64+n) (shared n).1.head.2

/-- Not just a finite search assumption: every issued role excludes
    the sole startup-only key. -/
theorem suffixNoNursery (n : Nat) :
    nursery (B n).state ((B n).tape (B n).head) = false :=
  (forward closure (shared n).1 (paidA n)).2.2

/-- The sole extra paid slot is used exactly once at tick 31. -/
theorem exactNursery (t : Nat) :
    nursery (V.run t).state ((V.run t).tape (V.run t).head) = true ↔
    t ∈ [31] := by
  by_cases far : 64 ≤ t
  · obtain ⟨n,rfl⟩ : ∃ n, t=64+n := ⟨t-64,by omega⟩
    change nursery (B n).state ((B n).tape (B n).head) = true ↔ _
    rw [suffixNoNursery]
    constructor
    · intro h; contradiction
    · intro h
      have small : ∀ i ∈ [31], i < (64 : Nat) := by decide
      have impr := small _ h
      omega
  · have small : ∀ i ∈ List.range 64,
        nursery (V.run i).state ((V.run i).tape (V.run i).head) = true ↔
        i ∈ [31] := by decide
    exact small t (List.mem_range.mpr (by omega))

end Z2SevenInk95Final
#print axioms Z2SevenInk95Final.aligned
#print axioms Z2SevenInk95Final.recurrenceAndPaid
#print axioms Z2SevenInk95Final.exactNursery

#print axioms Z2SevenInk95Final.dormantCells
#print axioms Z2SevenInk95Final.rightOfPadding
