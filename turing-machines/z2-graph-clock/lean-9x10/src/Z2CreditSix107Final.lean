import Z2CreditSix107Bridge
import Z2DirectStockCompleteGrow

namespace Z2CreditSix107Final
open Z2RibbonProjection
open TMLib.Sparse TMLib.Stream Z2RegularTransport Z2WarmExact Z2CreditSix107Bridge

abbrev old := system Z2DirectStockCold.raw 0
abbrev V := system target 0

private def coldLogical : List (Int × Nat) := [(0,7),(1,1),(2,3),(3,2),(4,1),(3,5),(2,3),(1,7),(0,9),(-1,1),(0,2),(-1,7),(0,7),(1,5),(2,3),(3,5),(4,1),(5,2),(6,1),(5,2),(4,1),(3,5),(2,3),(1,5),(0,0),(1,0),(0,7),(1,1),(2,14),(3,5),(4,1),(5,2),(6,1),(7,3),(6,1),(5,2),(4,1),(3,5),(2,3),(3,7),(4,1),(5,7),(6,1),(7,3),(8,0),(7,9),(6,7),(5,9),(4,1),(5,7),(6,4),(5,2),(6,4),(7,5),(6,4),(5,2),(4,1),(3,0),(4,1),(5,2),(6,4),(7,0),(6,1),(5,5),(4,7),(3,7),(4,0),(5,5),(6,1),(7,1),(6,1),(5,5),(4,1),(5,7),(6,1),(7,1),(8,0),(7,0),(6,0),(5,0),(4,0),(3,0),(2,9)]
private def coldIssued : List (Int × Nat) := [(0,1),(1,2),(0,3),(-1,4),(0,2),(1,5),(2,1),(3,2),(2,3),(1,2),(2,3),(3,0),(4,5),(3,2),(2,3),(1,2),(2,3),(3,0),(4,4),(5,2),(4,5),(3,2),(2,3),(1,1),(0,2),(-1,0),(0,4),(1,2),(2,3),(3,0),(4,4),(5,0),(6,2),(5,2),(4,5),(3,2),(2,3),(1,1),(0,0),(1,1),(2,1),(3,0),(4,4),(5,0),(6,0),(7,0),(6,0),(5,0),(4,4)]
private def writeAll (L : List (Int×Nat)) := L.foldl (fun t e => patch t e.1 e.2) (fun _ : Int => (0:Nat))
def start (tag one endMark : Nat) (x : Int) :=
  if x = -1 ∨ x=0 then tag else if x=1 then one else if x=2 then endMark else 0

def bare (x : Int) := start 7 1 9 (x-2)
def livePaint (x : Int) := start 1 0 4 (x-2)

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
  · simp [writeAll,coldLogical,start,patch,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  · simp [writeAll,coldIssued,livePaint,start,patch,h0,h1,h2,h3,h4,h5,h6,h7,h8]
    split_ifs <;> omega

theorem coldA : old.run 83=C 111 1 (start 7 1 9) ∧
    old.wordFrom (Config.blank 0) 83=[] := by
  rw [←tapes.1]
  exact ⟨rfl,by decide⟩

theorem coldB : V.run 49=C 1 3 livePaint ∧
    V.wordFrom (Config.blank 0) 49=[] := by
  rw [←tapes.2]
  exact ⟨rfl,by decide⟩

def shift (c : Config) : Config := {c with head := c.head+2, tape := fun x=>c.tape (x-2)}

private theorem armShift (c : Config) (a : Arm) :
    applyArm (shift c) a = (shift (applyArm c a).1,(applyArm c a).2) := by
  cases c; rename_i q h t s
  cases a; rename_i w d dst pre
  have tapeEq : (fun i : Int => if i=h+2 then w else t (i-2)) =
      (fun x : Int => if x-2=h then w else t (x-2)) := by
    funext x
    have e : (x=h+2) ↔ (x-2=h) := by omega
    simp only [e]
  cases d <;> cases dst <;>
    simp only [shift,applyArm,Direction.move,show h+2-1=h-1+2 by omega,show h+2+1=h+1+2 by omega] <;>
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
def B (n : Nat) := V.run (49+n)
private theorem paidA (n : Nat) : Paid Z2DirectStockCold.raw (A n) := by
  simpa [A,Paid,shift] using Z2DirectStockCompleteGrow.recurrenceAndPaid.2 (83+n)

private theorem stepA (n : Nat) : step Z2DirectStockCold.raw (A n) =
    (A (n+1), (old.step (old.run (83+n))).2) := by
  unfold A;rw [stepShift];rfl

theorem seam : Sim grammar roles (A 0) (B 0) := by
  unfold A B
  rw [Nat.add_zero,Nat.add_zero,coldA.1,coldB.1]
  refine ⟨⟨111,1,.left,0,2⟩,by decide,3,bare,livePaint,rfl,rfl,?_,?_⟩
  · refine ⟨fun _=>0,rfl,?_⟩
    rintro (_|(_|(_|i)))
    · decide
    · decide
    · decide
    · have e : front .left 3 bare livePaint (i+3)=(0,0) := by
        simp [front,bare,livePaint,start]; split_ifs <;> omega
      rw [e]
      change (⟨0,0,0⟩ : Edge) ∈ grammar 0
      decide
  · refine ⟨fun i=>if i=0 then 2 else 1,rfl,?_⟩
    rintro (_|i)
    · decide
    · have e : back .left 3 bare livePaint (i+1)=(0,0) := by
        simp [back,bare,livePaint,start]; split_ifs <;> omega
      rw [e]
      change (⟨0,0,1⟩ : Edge) ∈ grammar 1
      decide

theorem shared (n : Nat) : Sim grammar roles (A n) (B n) ∧
    old.wordFrom (Config.blank 0) (83+n) = V.wordFrom (Config.blank 0) (49+n) := by
  induction n with
  | zero => exact ⟨seam,coldA.2.trans coldB.2.symm⟩
  | succ n ih =>
    obtain ⟨link,marks⟩ := ih
    have h := projectedForward creditLaw closure link (paidA n)
    rw [stepA] at h
    refine ⟨h.1,?_⟩
    rw [←Nat.add_assoc,←Nat.add_assoc,WordEventSystem.wordFrom_add,
        WordEventSystem.wordFrom_add V,marks]
    exact congrArg (fun r => V.wordFrom (Config.blank 0) (49+n) ++ r) h.2.1

theorem aligned (n : Nat) : (old.run (83+n)).head+2=(V.run (49+n)).head ∧
    old.wordFrom (Config.blank 0) (83+n)=V.wordFrom (Config.blank 0) (49+n) := by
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
    exact ⟨p,len,49+m,rest,(shared m).2.symm.trans h⟩
  · apply paidOnBlank_of_liveOnBlank
    intro n
    exact run_live_of_later target 0 (by omega : n≤49+n) (shared n).1.head.2

/-- Not just a finite search assumption: every issued role excludes
    all three startup-only keys. -/
theorem suffixNoNursery (n : Nat) :
    nursery (B n).state ((B n).tape (B n).head) = false :=
  (projectedForward creditLaw closure (shared n).1 (paidA n)).2.2

/-- Times of all startup-only keys from blank. -/
theorem exactNursery (t : Nat) :
    nursery (V.run t).state ((V.run t).tape (V.run t).head) = true ↔
    t ∈ [0,2,6,8] := by
  by_cases far : 49 ≤ t
  · obtain ⟨n,rfl⟩ : ∃ n, t=49+n := ⟨t-49,by omega⟩
    change nursery (B n).state ((B n).tape (B n).head) = true ↔ _
    rw [suffixNoNursery]
    constructor
    · intro h; contradiction
    · intro h
      have small : ∀ i ∈ [0,2,6,8], i < (49 : Nat) := by decide
      have impr := small _ h
      omega
  · have small : ∀ i ∈ List.range 49,
        nursery (V.run i).state ((V.run i).tape (V.run i).head) = true ↔
        i ∈ [0,2,6,8] := by decide
    exact small t (List.mem_range.mpr (by omega))

end Z2CreditSix107Final
#print axioms Z2CreditSix107Final.aligned
#print axioms Z2CreditSix107Final.recurrenceAndPaid
#print axioms Z2CreditSix107Final.exactNursery
