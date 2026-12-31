import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinBoundedPR
set_option autoImplicit false
namespace FiniteOrderAnalysis.HenkinBoundedPR
open Aperture.Bridge Aperture.Code
variable {n : Nat}

def hostVal (p : PR (n+1)) (i : Nat) (args : Fin n→Nat) := p.eval (cons i args)
def hostAll (p : PR (n+1)) (i : Nat) (args : Fin n→Nat) := hostVal (allBeforePR p) i args

theorem hostAllZero (p : PR (n+1)) (args : Fin n→Nat) : hostAll p 0 args=1 := rfl

theorem hostAllSucc (p : PR (n+1)) (i : Nat) (args : Fin n→Nat) :
    hostAll p (i+1) args=
      if hostAll p i args=0 then 0 else if hostVal p i args=1 then 1 else 0 := by
  change (allStep p).eval (cons (hostAll p i args) (cons i args))=_
  unfold allStep
  rw [runChoose,runEq]
  have eq : (fun j : Fin (n+1) => (PR.proj j.succ).eval (cons (hostAll p i args) (cons i args)))=cons i args := by
    funext j;rfl
  simp only [PR.eval,cons,Fin.cases_zero,runInc]
  change (if hostAll p i args=0 then 0 else if p.eval (fun j=>_) =1 then 1 else 0)=_
  congr 1

theorem hostAllExact (p : PR (n+1)) (args : Fin n→Nat) : ∀ i,
    (hostAll p i args=0∨hostAll p i args=1)∧
    (hostAll p i args=1↔∀ j,j<i→hostVal p j args=1) := by
  intro i
  induction i with
  | zero=>simp [hostAllZero]
  | succ i ih=>
    rw [hostAllSucc]
    have e : (if hostAll p i args=0 then 0 else if hostVal p i args=1 then 1 else 0)=1↔
        hostAll p i args=1∧hostVal p i args=1 := by
      rcases ih.1 with h|h <;> by_cases e:hostVal p i args=1 <;> simp [h,e]
    refine ⟨?_,?_⟩
    · by_cases h:hostAll p i args=0 <;> by_cases g:hostVal p i args=1 <;> simp [h,g]
    · rw [e,ih.2]
      constructor
      · intro h j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l|r
        · exact h.1 j l
        · exact r.symm ▸ h.2
      · intro h
        exact ⟨fun j hj=>h _ (Nat.lt_succ_of_lt hj),h _ (Nat.lt_succ_self _)⟩
#print axioms hostAllExact
end FiniteOrderAnalysis.HenkinBoundedPR
