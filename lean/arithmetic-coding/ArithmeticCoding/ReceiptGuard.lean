import ArithmeticCoding.IndexedCourse
import ArithmeticCoding.Numeric
set_option autoImplicit false
namespace Aperture.Code
open Bridge KB Batch

/-- A finite Boolean local receipt guard over primitive-recursive
projections of its current numeric record. Previously admitted
certificates may be queried only at strictly earlier keys. -/
inductive ReceiptGuard where
  | yes | no
  | equal (a b : PR 1)
  | less (a b : PR 1)
  | prior (key : PR 1)
  | both (a b : ReceiptGuard)
  | either (a b : ReceiptGuard)

def ReceiptGuard.holds (n state : Nat) : ReceiptGuard → Prop
  | .yes=>True
  | .no=>False
  | .equal a b=>unary a n=unary b n
  | .less a b=>unary a n<unary b n
  | .prior k=>unary k n<n ∧ ((unpack state)[n-1-unary k n]?).getD 0≠0
  | .both a b=>a.holds n state ∧ b.holds n state
  | .either a b=>a.holds n state ∨ b.holds n state

noncomputable instance ReceiptGuard.holdsDec (n state : Nat) (g : ReceiptGuard) : Decidable (g.holds n state) := Classical.propDecidable _

def ReceiptGuard.compile : ReceiptGuard → PR 2
  | .yes=>constant 1
  | .no=>.zero
  | .equal a b=>eqIf (one a (.proj 0)) (one b (.proj 0)) (constant 1) .zero
  | .less a b=>ltIf (one a (.proj 0)) (one b (.proj 0)) (constant 1) .zero
  | .prior k=>
    let key := one k (.proj 0)
    ltIf key (.proj 0) (chooseZero (lookupPrev (.proj 1) (.proj 0) key) .zero (constant 1)) .zero
  | .both a b=>chooseZero a.compile .zero b.compile
  | .either a b=>chooseZero a.compile b.compile (constant 1)

theorem ReceiptGuard.compileExact (g : ReceiptGuard) (n state : Nat) :
    test g.compile n state=if g.holds n state then 1 else 0 := by
  induction g with
  | yes=> simp [ReceiptGuard.compile,ReceiptGuard.holds,test,runConstant]
  | no=>simp [ReceiptGuard.compile,ReceiptGuard.holds,test,PR.eval]
  | equal a b =>
    unfold test ReceiptGuard.compile ReceiptGuard.holds
    rw [runEq,runOne,runOne,runConstant]
    rfl
  | less a b =>
    unfold test ReceiptGuard.compile ReceiptGuard.holds
    rw [runLt,runOne,runOne,runConstant]
    rfl
  | prior k =>
    unfold test ReceiptGuard.compile ReceiptGuard.holds
    rw [runLt,runOne,runChoose,lookupPrevExact,runConstant,runOne]
    change (if unary k n<n then if ((unpack state)[n-1-unary k n]?).getD 0=0 then 0 else 1 else 0)=_
    by_cases h₁:unary k n<n <;> by_cases h₂:((unpack state)[n-1-unary k n]?).getD 0=0 <;> simp [h₁,h₂]
  | both a b ia ib =>
    change (chooseZero a.compile .zero b.compile).eval (cons n (cons state Fin.elim0)) = _
    rw [runChoose]
    change (if test a.compile n state=0 then 0 else test b.compile n state)=_
    rw [ia,ib]
    simp only [ReceiptGuard.holds]
    by_cases h₁:a.holds n state <;> by_cases h₂:b.holds n state <;> simp [h₁,h₂]
  | either a b ia ib =>
    change (chooseZero a.compile b.compile (constant 1)).eval (cons n (cons state Fin.elim0)) = _
    rw [runChoose,runConstant]
    change (if test a.compile n state=0 then test b.compile n state else 1)=_
    rw [ia,ib]
    simp only [ReceiptGuard.holds]
    by_cases h₁:a.holds n state <;> by_cases h₂:b.holds n state <;> simp [h₁,h₂]

def ReceiptGuard.accepts (g : ReceiptGuard) : PR 1 := coursePR g.compile

theorem ReceiptGuard.acceptsExact (g : ReceiptGuard) (n : Nat) :
    unary g.accepts n=if g.holds n (pack (valueTable g.compile n)) then 1 else 0 := by
  rw [ReceiptGuard.accepts,coursePRExact,ReceiptGuard.compileExact]

def ReceiptGuard.sat (P : Nat→Prop) (n : Nat) : ReceiptGuard → Prop
  | .yes=>True
  | .no=>False
  | .equal a b=>unary a n=unary b n
  | .less a b=>unary a n<unary b n
  | .prior k=>unary k n<n ∧ P (unary k n)
  | .both a b=>a.sat P n ∧ b.sat P n
  | .either a b=>a.sat P n ∨ b.sat P n

theorem ReceiptGuard.acceptsBit (g : ReceiptGuard) (n : Nat) :
    unary g.accepts n=0 ∨ unary g.accepts n=1 := by
  rw [g.acceptsExact]
  split <;> simp

theorem ReceiptGuard.holdsSat (g h : ReceiptGuard) (n : Nat) :
    h.holds n (pack (valueTable g.compile n)) ↔ h.sat (fun k=>unary g.accepts k=1) n := by
  induction h with
  | yes | no | equal | less=>rfl
  | prior k =>
    simp only [ReceiptGuard.holds,ReceiptGuard.sat]
    by_cases hk : unary k n<n
    · simp only [hk,true_and,unpack_pack,valueTableLookup _ _ _ hk]
      rw [←coursePRExact]
      have hbit := g.acceptsBit (unary k n)
      change unary g.accepts (unary k n)≠0 ↔ unary g.accepts (unary k n)=1
      rcases hbit with e|e <;> simp [e]
    · simp [hk]
  | both a b ia ib=>simp only [ReceiptGuard.holds,ReceiptGuard.sat,ia,ib]
  | either a b ia ib=>simp only [ReceiptGuard.holds,ReceiptGuard.sat,ia,ib]

theorem ReceiptGuard.acceptsLocal (g : ReceiptGuard) (n : Nat) :
    unary g.accepts n=1 ↔ g.sat (fun k=>unary g.accepts k=1) n := by
  rw [g.acceptsExact]
  have h := g.holdsSat g n
  split <;> simp_all

#print axioms ReceiptGuard.acceptsLocal
#print axioms ReceiptGuard.acceptsExact
end Aperture.Code