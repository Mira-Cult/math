import ArithmeticCoding.LeastReceipt
set_option autoImplicit false
namespace Aperture.Code
open Bridge

/-- Certified search states for unbounded minimization of a decidable
numerical predicate. A success witness is a proof, not a bound passed
to the executable loop. -/
abbrev SearchState (p : Nat→Bool) := {n : Nat // ∃ k, n≤k ∧ p k=true}

def SearchEdge (p : Nat→Bool) (x y : SearchState p) : Prop :=
  x.val=y.val+1 ∧ p y.val=false

theorem searchAccess (p : Nat→Bool) (n : Nat) (x : SearchState p)
    (h : p (x.val+n)=true) : Acc (SearchEdge p) x := by
  induction n generalizing x with
  | zero =>
    constructor
    rintro y ⟨e,he⟩
    simp at h
    rw [h] at he
    contradiction
  | succ n ih =>
    constructor
    rintro y ⟨e,he⟩
    apply ih y
    have eq : y.val+n=x.val+(n+1) := by omega
    exact eq.symm ▸ h

theorem searchWF (p : Nat→Bool) : WellFounded (SearchEdge p) := by
  constructor
  intro x
  obtain ⟨k,hk,h⟩ := x.property
  exact searchAccess p (k-x.val) x (by rwa [Nat.add_sub_of_le hk])

def nextSearch (p : Nat→Bool) (x : SearchState p) (h : p x.val=false) : SearchState p :=
  ⟨x.val+1,by
    obtain ⟨k,hk,he⟩ := x.property
    have hn : k≠x.val := fun e=>by rw [e,h] at he;contradiction
    exact ⟨k,by omega,he⟩⟩

/-- Executable unbounded search. Termination is justified by the
supplied existence proof, not by a noncomputable witness chosen to
bound the actual loop. -/
theorem boolFalseOfNotTrue {b : Bool} (h : ¬b=true) : b=false := by cases b <;> simp_all

def certifiedScan (p : Nat→Bool) : SearchState p → Nat :=
  (searchWF p).fix fun x rec=>
    if h : p x.val=true then x.val else
      rec (nextSearch p x (boolFalseOfNotTrue h)) ⟨rfl,boolFalseOfNotTrue h⟩

theorem certifiedScanStep (p : Nat→Bool) (x : SearchState p) :
    certifiedScan p x=
      if h : p x.val=true then x.val else certifiedScan p (nextSearch p x (boolFalseOfNotTrue h)) := by
  unfold certifiedScan
  rw [WellFounded.fix_eq]

theorem certifiedScanCorrect (p : Nat→Bool) (x : SearchState p) :
    x.val≤certifiedScan p x ∧ p (certifiedScan p x)=true ∧
      ∀ k,x.val≤k→k<certifiedScan p x→p k=false := by
  induction x using (searchWF p).induction with
  | h x ih =>
    rw [certifiedScanStep]
    by_cases h : p x.val=true
    · simp [h];omega
    · have hv : p x.val=false := boolFalseOfNotTrue h
      simp only [dite_eq_right h]
      let y:=nextSearch p x hv
      obtain ⟨h₁,h₂,h₃⟩ := ih y ⟨rfl,hv⟩
      refine ⟨by exact Nat.le_trans (Nat.le_succ _) h₁,h₂,?_⟩
      intro k hk hlt
      by_cases e:k=x.val
      · exact e.symm ▸ hv
      · exact h₃ k (by change x.val+1≤k;omega) hlt

def leastSearch (p : Nat→Bool) (h : ∃ n,p n=true) : Nat :=
  certifiedScan p ⟨0,by obtain ⟨n,hn⟩:=h;exact ⟨n,Nat.zero_le _,hn⟩⟩

theorem leastSearchCorrect (p : Nat→Bool) (h : ∃ n,p n=true) :
    p (leastSearch p h)=true ∧ ∀ k<leastSearch p h,p k=false := by
  obtain ⟨_,h₁,h₂⟩ := certifiedScanCorrect p ⟨0,by obtain ⟨k,hk⟩:=h;exact ⟨k,Nat.zero_le _,hk⟩⟩
  exact ⟨h₁,fun k hk=>h₂ k (Nat.zero_le _) hk⟩

def leastReceiptSearch (p : PR 2) (q : Nat) (h : ∃ n,test p n q=1) : Nat :=
  leastSearch (fun n=>test p n q==1) (by simpa using h)

theorem leastReceiptSearchExact (p : PR 2) (q : Nat) (h : ∃ n,test p n q=1) :
    test (leastAccept p) (leastReceiptSearch p q h) q=1 := by
  have c := leastSearchCorrect (fun n=>test p n q==1) (show ∃ n,(test p n q==1)=true from by simpa using h)
  change (test p (leastReceiptSearch p q h) q==1)=true ∧
    ∀ k<leastReceiptSearch p q h,(test p k q==1)=false at c
  rw [leastAcceptExact]
  exact ⟨by simpa using c.1,fun k hk=>by simpa using c.2 k hk⟩

#print axioms leastReceiptSearchExact
#eval leastReceiptSearch (eqIf (.proj 0) (.proj 1) (constant 1) .zero : PR 2) 17 ⟨17,by decide⟩
end Aperture.Code