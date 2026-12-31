import ArithmeticCoding.ReceiptGuard
set_option autoImplicit false
namespace Aperture.Code
open Bridge

/-- Literal bounded scan of the preceding candidate codes. The first
argument is the exclusive bound, the second is an arbitrary input. -/
def earlierAccept (p : PR 2) : PR 2 :=
  .recN .zero (chooseZero (.proj 0)
    (eqIf (two p (.proj 1) (.proj 2)) (constant 1) (constant 1) .zero)
    (constant 1))

theorem earlierAcceptExact (p : PR 2) (n q : Nat) :
    test (earlierAccept p) n q=if ∃ k<n,test p k q=1 then 1 else 0 := by
  classical
  induction n with
  | zero => have h:test (earlierAccept p) 0 q=0:=rfl; rw [h]; simp
  | succ n ih =>
    change (chooseZero (.proj 0) (eqIf (two p (.proj 1) (.proj 2)) (constant 1) (constant 1) .zero)
      (constant 1) : PR 3).eval (cons (test (earlierAccept p) n q) (cons n (cons q Fin.elim0)))=_
    simp only [runChoose,runEq,runTwo,runConstant]
    change (if test (earlierAccept p) n q=0 then if test p n q=1 then 1 else 0 else 1)=_
    rw [ih]
    change (if (if ∃ k<n,test p k q=1 then 1 else 0)=0 then
      if test p n q=1 then 1 else 0 else 1)=_
    have h : (∃ k<n+1,test p k q=1) ↔ (∃ k<n,test p k q=1) ∨ test p n q=1 := by
      constructor
      · rintro ⟨k,hk,he⟩
        by_cases e:k=n
        · exact .inr (e ▸ he)
        · exact .inl ⟨k,by omega,he⟩
      · rintro (⟨k,hk,hv⟩|hv)
        · exact ⟨k,by omega,hv⟩
        · exact ⟨n,by omega,hv⟩
    simp only [h]
    by_cases hn:∃ k<n,test p k q=1 <;> by_cases he:test p n q=1 <;> simp [hn,he]

def leastAccept (p : PR 2) : PR 2 :=
  eqIf p (constant 1) (chooseZero (earlierAccept p) (constant 1) .zero) .zero

theorem leastAcceptExact (p : PR 2) (n q : Nat) :
    test (leastAccept p) n q=1 ↔ test p n q=1 ∧ ∀ k<n,test p k q≠1 := by
  classical
  unfold leastAccept test
  rw [runEq,runConstant,runChoose,runConstant]
  change (if test p n q=1 then if test (earlierAccept p) n q=0 then 1 else 0 else 0)=1 ↔ test p n q=1 ∧ ∀ k<n,test p k q≠1
  rw [earlierAcceptExact]
  by_cases h:test p n q=1 <;> by_cases e:∃ k<n,test p k q=1 <;> simp_all

theorem leastAcceptUnique {p : PR 2} {n m q : Nat}
    (h : test (leastAccept p) n q=1) (g : test (leastAccept p) m q=1) : n=m := by
  rw [leastAcceptExact] at h g
  by_cases hn : n<m
  · exact False.elim (g.2 n hn h.1)
  · by_cases hm : m<n
    · exact False.elim (h.2 m hm g.1)
    · omega

theorem leastAcceptExists (p : PR 2) (q : Nat) (h : ∃ n,test p n q=1) :
    ∃ n, test (leastAccept p) n q=1 := by
  classical
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ k<n,test p k q=1
    · obtain ⟨k,hk,he⟩ := h
      exact ih k hk he
    · refine ⟨n,(leastAcceptExact _ _ _).mpr ⟨hn,?_⟩⟩
      intro k hk he
      exact h ⟨k,hk,he⟩

#print axioms leastAcceptExact
#print axioms leastAcceptUnique
#print axioms leastAcceptExists
end Aperture.Code