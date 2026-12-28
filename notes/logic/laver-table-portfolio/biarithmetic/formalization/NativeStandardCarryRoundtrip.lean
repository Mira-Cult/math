import Std
namespace NativeStandardCarryRoundtrip
open Classical
noncomputable section
def carry (S : Nat→Prop) (i : Nat) := ∀ j<i,S j
def borrow (S : Nat→Prop) (i : Nat) := ∀ j<i,¬S j
def addOne (S : Nat→Prop) (i : Nat) := S i ↔ ¬carry S i
def subOne (S : Nat→Prop) (i : Nat) := S i ↔ ¬borrow S i
theorem carrySucc (S : Nat→Prop) (i : Nat) :
    carry S (i+1)↔carry S i ∧ S i := by
  constructor
  · intro h;exact ⟨fun j hj=>h j (by omega),h i (by omega)⟩
  · rintro ⟨h,hi⟩ j hj
    by_cases e:j=i
    · simpa [e] using hi
    · exact h j (by omega)
theorem borrowSucc (S : Nat→Prop) (i : Nat) :
    borrow S (i+1)↔borrow S i ∧ ¬S i := carrySucc (fun n => ¬S n) i
theorem borrowAdd (S : Nat→Prop) (i : Nat) : borrow (addOne S) i↔carry S i := by
  induction i with
  | zero=>simp [borrow,carry]
  | succ i ih=>
    rw [borrowSucc,carrySucc,ih]
    unfold addOne
    by_cases h:carry S i <;> simp [h]
theorem carrySub (S : Nat→Prop) (i : Nat) : carry (subOne S) i↔borrow S i := by
  induction i with
  | zero=>simp [borrow,carry]
  | succ i ih=>
    rw [carrySucc,borrowSucc,ih]
    unfold subOne
    by_cases h:borrow S i <;> simp [h]
theorem subAdd (S : Nat→Prop) : subOne (addOne S)=S := by
  funext i;apply propext
  unfold subOne
  rw [borrowAdd]
  unfold addOne
  by_cases h:carry S i <;> simp [h]
theorem addSub (S : Nat→Prop) : addOne (subOne S)=S := by
  funext i;apply propext
  unfold addOne
  rw [carrySub]
  unfold subOne
  by_cases h:borrow S i <;> simp [h]
theorem allOnesToZero : addOne (fun _=>True)=(fun _=>False) := by
  funext i;apply propext;simp [addOne,carry]
theorem zeroToOne : addOne (fun _=>False)=(fun i=>i=0) := by
  funext i;apply propext
  cases i with
  | zero=>simp [addOne,carry]
  | succ i=>
    simp [addOne,carry]
    exact ⟨0,Nat.zero_lt_succ i⟩
-- Exact raw-digit and mask bijections from the ordinary interpretation give this schema.
variable {L : Type}
def compositeGraph (member raw : L→Nat→Prop) (x y : L) := ∀ i,member y i↔raw x i
theorem compositeExistsUnique (member raw : L→Nat→Prop)
    (memInj : Function.Injective member) (memSurj : Function.Surjective member)
    (rawInj : Function.Injective raw) (rawSurj : Function.Surjective raw) :
    (∀ x,∃ y,compositeGraph member raw x y ∧ ∀ z, compositeGraph member raw x z → z=y) ∧
    (∀ y,∃ x,compositeGraph member raw x y ∧ ∀ z,compositeGraph member raw z y → z=x) := by
  constructor
  · intro x;obtain ⟨y,e⟩:=memSurj (raw x)
    refine ⟨y,fun i=>Iff.of_eq (congrFun e i),?_⟩
    intro z h;apply memInj
    funext i;apply propext
    exact (h i).trans ((Iff.of_eq (congrFun e i)).symm)
  · intro y;obtain ⟨x,e⟩:=rawSurj (member y)
    refine ⟨x,fun i=>(Iff.of_eq (congrFun e i)).symm,?_⟩
    intro z h;apply rawInj
    funext i;apply propext
    exact (h i).symm.trans (Iff.of_eq (congrFun e i)).symm
#print axioms subAdd
#print axioms addSub
#print axioms allOnesToZero
#print axioms compositeExistsUnique
end
end NativeStandardCarryRoundtrip
