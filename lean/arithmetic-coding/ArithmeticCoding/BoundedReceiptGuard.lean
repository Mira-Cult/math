import ArithmeticCoding.ReceiptGuard
import ArithmeticCoding.ParametricCourse

/-! Bounded universal checks in finite numerical receipt trees. The
owner index of a prior lookup stays fixed under bounded binders. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.Code
open Bridge Batch KB

def everyPR (p : PR 2) : PR 2 :=
  .recN (constant 1) (chooseZero (.proj 0) .zero
    (eqIf (two p (.proj 1) (.proj 2)) (constant 1) (constant 1) .zero))

private theorem everyZero (p : PR 2) (a : Nat) : test (everyPR p) 0 a=1 := by rfl

private theorem everySucc (p : PR 2) (n a : Nat) : test (everyPR p) (n+1) a=
    if test (everyPR p) n a=0 then 0 else if test p n a=1 then 1 else 0 := by
  change ((chooseZero (.proj 0) .zero
    (eqIf (two p (.proj 1) (.proj 2)) (constant 1) (constant 1) .zero)) : PR 3).eval
      (cons (test (everyPR p) n a) (cons n (cons a Fin.elim0))) = _
  simp only [runChoose,runEq,runTwo,runConstant]
  rfl

theorem everyBit (p : PR 2) (n a : Nat) : test (everyPR p) n a=0 ∨ test (everyPR p) n a=1 := by
  cases n with
  | zero => exact .inr (everyZero p a)
  | succ n => rw [everySucc];split <;> simp_all; exact (Classical.em _).symm

theorem everyExact (p : PR 2) (n a : Nat) :
    test (everyPR p) n a=1 ↔ ∀ i<n,test p i a=1 := by
  induction n with
  | zero => simp [everyZero]
  | succ n ih =>
    rw [everySucc,show (∀ i<n+1,test p i a=1) ↔ (∀ i<n,test p i a=1) ∧ test p n a=1 from by
      constructor
      · intro h; exact ⟨fun i hi=>h i (Nat.lt_succ_of_lt hi),h n (Nat.lt_succ_self _)⟩
      · rintro ⟨h,hn⟩ i hi
        by_cases e:i=n
        · simpa [e] using hn
        · exact h i (by omega),←ih]
    rcases everyBit p n a with e|e <;> simp [e]

inductive BoundedReceiptGuard where
  | yes | no
  | equal (a b : PR 1)
  | less (a b : PR 1)
  | prior (key : PR 1)
  | both (a b : BoundedReceiptGuard)
  | either (a b : BoundedReceiptGuard)
  | all (bound : PR 1) (body : BoundedReceiptGuard)

namespace BoundedReceiptGuard

def holds (P : Nat→Prop) (owner : PR 1) (n : Nat) : BoundedReceiptGuard→Prop
  | .yes => True
  | .no => False
  | .equal a b => unary a n=unary b n
  | .less a b => unary a n<unary b n
  | .prior k => unary k n<unary owner n ∧ P (unary k n)
  | .both a b => holds P owner n a ∧ holds P owner n b
  | .either a b => holds P owner n a ∨ holds P owner n b
  | .all b g => ∀ i<unary b n,holds P (one owner second) (encode i n) g

def compile (owner : PR 1) : BoundedReceiptGuard→PR 2
  | .yes => constant 1
  | .no => .zero
  | .equal a b => eqIf (one a (.proj 0)) (one b (.proj 0)) (constant 1) .zero
  | .less a b => ltIf (one a (.proj 0)) (one b (.proj 0)) (constant 1) .zero
  | .prior k =>
    let i := one owner (.proj 0 : PR 2)
    let j := one k (.proj 0 : PR 2)
    ltIf j i (chooseZero (lookupPrev (.proj 1) i j) .zero (constant 1)) .zero
  | .both a b => chooseZero (compile owner a) .zero (compile owner b)
  | .either a b => chooseZero (compile owner a) (compile owner b) (constant 1)
  | .all b g =>
    let f := compile (one owner second) g
    let p := two f (pair (.proj (0:Fin 2)) (one first (.proj 1))) (one second (.proj 1))
    two (everyPR p) (one b (.proj 0)) (pair (.proj 0) (.proj 1))

private theorem binderExact (f : PR 2) (i n s : Nat) :
    test (two f (pair (.proj 0) (one first (.proj 1))) (one second (.proj 1))) i (encode n s)=
      test f (encode i n) s := by
  unfold test
  simp only [runTwo,runPair,runOne,runFirst,runSecond]
  change test f (encode i (decode (encode n s)).1) (decode (encode n s)).2 = _
  rw [decoded]
  rfl

theorem compileExact (g : BoundedReceiptGuard) (owner : PR 1) (n state : Nat) :
    test (compile owner g) n state =
      open Classical in if g.holds (fun j=>((unpack state)[unary owner n-1-j]?).getD 0≠0) owner n then 1 else 0 := by
  classical
  induction g generalizing owner n with
  | yes => simp [compile,holds,test,runConstant]
  | no => simp [compile,holds,test,PR.eval]
  | equal a b => unfold compile holds test;rw [runEq,runOne,runOne,runConstant];rfl
  | less a b => unfold compile holds test;rw [runLt,runOne,runOne,runConstant];rfl
  | prior k =>
    unfold compile holds test
    rw [runLt,runOne,runOne,runChoose,lookupPrevExact,runConstant,runOne,runOne]
    change (if unary k n<unary owner n then if ((unpack state)[unary owner n-1-unary k n]?).getD 0=0 then 0 else 1 else 0)=_
    by_cases h₁:unary k n<unary owner n <;> by_cases h₂:((unpack state)[unary owner n-1-unary k n]?).getD 0=0 <;> simp [h₁,h₂]
  | both a b ia ib =>
    change (chooseZero (compile owner a) .zero (compile owner b)).eval (cons n (cons state Fin.elim0)) = _
    rw [runChoose]
    change (if test (compile owner a) n state=0 then 0 else test (compile owner b) n state)=_
    rw [ia,ib]
    simp only [holds]
    by_cases h₁:a.holds (fun j=>((unpack state)[unary owner n-1-j]?).getD 0≠0) owner n <;> by_cases h₂:b.holds (fun j=>((unpack state)[unary owner n-1-j]?).getD 0≠0) owner n <;> simp [h₁,h₂]
  | either a b ia ib =>
    change (chooseZero (compile owner a) (compile owner b) (constant 1)).eval (cons n (cons state Fin.elim0)) = _
    rw [runChoose,runConstant]
    change (if test (compile owner a) n state=0 then test (compile owner b) n state else 1)=_
    rw [ia,ib]
    simp only [holds]
    by_cases h₁:a.holds (fun j=>((unpack state)[unary owner n-1-j]?).getD 0≠0) owner n <;> by_cases h₂:b.holds (fun j=>((unpack state)[unary owner n-1-j]?).getD 0≠0) owner n <;> simp [h₁,h₂]
  | all b g ih =>
    unfold compile test
    rw [runTwo,runOne,runPair]
    let p := two (compile (one owner second) g) (pair (.proj (0:Fin 2)) (one first (.proj 1))) (one second (.proj 1))
    change test (everyPR p) (unary b n) (encode n state)=_
    have e : (∀ i<unary b n,test p i (encode n state)=1) ↔
        ∀ i<unary b n,g.holds (fun j=>((unpack state)[unary owner n-1-j]?).getD 0≠0) (one owner second) (encode i n) := by
      apply forall_congr';intro i
      apply imp_congr_right;intro _
      rw [binderExact,ih]
      have h : unary (one owner second) (encode i n)=unary owner n := by
        unfold unary;rw [runOne];change unary owner (unary second (encode i n)) = _;rw [runSecond,decoded];rfl
      simp [h]
    rw [←everyExact] at e
    rcases everyBit p (unary b n) (encode n state) with hb|hb
    · have ne : ¬(∀ i<unary b n,g.holds (fun j=>((unpack state)[unary owner n-1-j]?).getD 0≠0) (one owner second) (encode i n)) := fun hh=>by have := e.mpr hh; omega
      have hn : ¬(all b g).holds (fun j=>((unpack state)[unary owner n-1-j]?).getD 0≠0) owner n := ne
      rw [hb,ite_eq_right hn]
    · have he : (all b g).holds (fun j=>((unpack state)[unary owner n-1-j]?).getD 0≠0) owner n := e.mp hb
      rw [hb,ite_eq_left he]

def accepts (g : BoundedReceiptGuard) : PR 1 := coursePR (compile (.proj 0) g)

theorem acceptsBit (g : BoundedReceiptGuard) (n : Nat) : unary g.accepts n=0 ∨ unary g.accepts n=1 := by
  rw [accepts,coursePRExact,compileExact];split <;> simp

private theorem holdsCongr (g : BoundedReceiptGuard) (P Q : Nat→Prop) (owner : PR 1) (n : Nat)
    (h : ∀ j<unary owner n,P j ↔ Q j) : g.holds P owner n ↔ g.holds Q owner n := by
  induction g generalizing owner n with
  | yes | no | equal | less => rfl
  | prior k => simp only [holds];exact and_congr_right (h _)
  | both a b ia ib => exact and_congr (ia _ _ h) (ib _ _ h)
  | either a b ia ib => exact or_congr (ia _ _ h) (ib _ _ h)
  | all b g ih =>
    simp only [holds]
    apply forall_congr';intro i
    apply imp_congr_right;intro _
    apply ih
    have e : unary (one owner second) (encode i n)=unary owner n := by
      unfold unary;rw [runOne];change unary owner (unary second (encode i n)) = _;rw [runSecond,decoded];rfl
    rwa [e]

theorem acceptsLocal (g : BoundedReceiptGuard) (n : Nat) :
    unary g.accepts n=1 ↔ g.holds (fun j=>unary g.accepts j=1) (.proj 0) n := by
  classical
  rw [accepts,coursePRExact,compileExact]
  have h := holdsCongr g (fun j=>((unpack (pack (valueTable (compile (.proj 0) g) n)))[n-1-j]?).getD 0≠0)
    (fun j=>unary g.accepts j=1) (.proj 0) n (by
      intro j hj
      change j<n at hj
      rw [unpack_pack,valueTableLookup _ _ _ hj,←coursePRExact]
      change unary g.accepts j≠0 ↔ unary g.accepts j=1
      rcases g.acceptsBit j with e|e <;> simp [e])
  change (if g.holds (fun j=>((unpack (pack (valueTable (compile (.proj 0) g) n)))[n-1-j]?).getD 0≠0) (.proj 0) n then 1 else 0)=1 ↔ g.holds (fun j=>unary g.accepts j=1) (.proj 0) n
  rw [h]
  split <;> simp_all

#print axioms acceptsLocal
end BoundedReceiptGuard
end Aperture.Code
