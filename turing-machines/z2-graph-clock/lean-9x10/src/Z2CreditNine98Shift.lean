
import Z2CreditNine98Local
namespace Z2CreditNine98Shift
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2CreditNine98Local
def shift (c : Config) : Config := {c with head := c.head+1, tape := fun x=>c.tape (x-1)}

private theorem armShift (c : Config) (a : Arm) :
    applyArm (shift c) a = (shift (applyArm c a).1,(applyArm c a).2) := by
  cases c; rename_i q h t s
  cases a; rename_i w d dst pre
  have tapeEq : (fun i : Int => if i=h+1 then w else t (i-1)) =
      (fun x : Int => if x-1=h then w else t (x-1)) := by
    funext x
    have e : (x=h+1) ↔ (x-1=h) := by omega
    simp only [e]
  cases d <;> cases dst <;>
    simp only [shift,applyArm,Direction.move,show h+1-1=h-1+1 by omega] <;>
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

theorem stepShiftMany {T : Table} (c : Config) (j : Nat) :
    (system T 22).advance (shift c) j=shift ((system T 22).advance c j) ∧
    (system T 22).wordFrom (shift c) j=(system T 22).wordFrom c j := by
  let M := system T 22
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    have e := stepShift T (M.advance c j)
    constructor
    · change M.advance (shift c) (j+1)=shift (M.advance c (j+1))
      rw [M.advance_add,M.advance_add,ih.1]
      exact congrArg Prod.fst e
    · change M.wordFrom (shift c) (j+1)=M.wordFrom c (j+1)
      rw [M.wordFrom_add,M.wordFrom_add,ih.1,ih.2]
      exact congrArg (fun z => M.wordFrom c j ++ z.2) e

theorem shiftLeg {T : Table} {c d : Config} {j : Nat} {w : List Nat}
    (leg : Leg T c j d w) : Leg T (shift c) j (shift d) w := by
  have h := stepShiftMany (T:=T) c j
  exact ⟨h.1.trans (congrArg shift leg.1),h.2.trans leg.2⟩

end Z2CreditNine98Shift
#print axioms Z2CreditNine98Shift.shiftLeg
