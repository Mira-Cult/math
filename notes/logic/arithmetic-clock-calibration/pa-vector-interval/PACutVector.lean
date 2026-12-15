import PAEncode
import PAAnchorRows
/-! Finite PA(P) certificates, as data, for every infinite CNF cut.
The resulting PR order has field all of Nat, with no invalid prefix. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib.Section

open BeeperPA.Ordinal Aperture.Bridge Aperture.Code Chart Powers Remap

def numeral : Nat → PR 1
  | 0 => .zero
  | n+1 => inc (numeral n)

theorem value (n x : Nat) : unary (numeral n) x = n := by
  induction n with
  | zero => rfl
  | succ n h => exact congrArg Nat.succ h

variable (a : E0)

def level := height a.val + 1

def checkpoint := locate (level a) a.val

theorem position : mark (level a) (checkpoint a) = a :=
  recovered _ _ (E0.lt_trans (covers a) (upTau _))

def testBelow : PR 1 := two (program (level a)) (.proj 0) (numeral (checkpoint a))

theorem below (x : Nat) : unary (testBelow a) x ≠ 0 ↔ mark (level a) x < a := by
  unfold unary testBelow
  rw [runTwo]
  change Code.Old (program (level a)) x (unary (numeral (checkpoint a)) x) ↔ _
  rw [value,(sheet _).order]
  change mark (level a) x < mark (level a) (checkpoint a) ↔ _
  rw [position]

def route := Rows.image (testBelow a)
def indexAt (i : Nat) := unary (route a) i
def edge := Pull.edge (Pull.connect (route a) (stage (level a)))
def code := Pull.compare (route a) (program (level a))

def prove : Cert (TI (edge a)) :=
  Pull.certificateFor (route a) (stage (level a))

theorem measure (ρ : Env) : (edge a).holds ρ ↔ test (code a) (ρ 0) (ρ 1) = 1 := by
  rw [edge, Pull.equivalent, code, Pull.runs, Pull.relate]
  change test (program (level a)) (indexAt a (ρ 0)) (indexAt a (ρ 1)) ≠ 0 ↔
      test (program (level a)) (indexAt a (ρ 0)) (indexAt a (ρ 1)) = 1
  rcases binary (level a) (indexAt a (ρ 0)) (indexAt a (ρ 1)) with h|h <;> simp [h]

theorem accepts : Source (code a) := by
  let s := Pull.inverse (route a) (stage (level a)) (Rows.injective _)
  exact ⟨s.law,fun i j => by rw [code,Pull.runs];exact binary _ _ _,s.e,s.named,s.agree,
    certificate.mp ⟨prove a⟩⟩

def rank (i : Nat) := mark (level a) (indexAt a i)

theorem ordered (i j : Nat) : Code.Old (code a) i j ↔ rank a i < rank a j :=
  (Pull.relate ..).trans ((sheet _).order _ _)

theorem ontop (e : E0) (l : e < a) : ∃ i, rank a i = e := by
  have w : e < E0.tau (level a + 2) :=
    E0.lt_trans l (E0.lt_trans (covers _) (upTau _))
  let j := locate (level a) e.val
  have e' : mark (level a) j = e := recovered _ _ w
  have p := (below a j).mpr (e'.symm ▸ l)
  obtain ⟨i,h⟩ := Rows.hits (testBelow a) j p
  exact ⟨i,(congrArg (mark (level a)) h).trans e'⟩

theorem inside (h : E0.omega ≤ a) (i : Nat) : rank a i < a := by
  have yes (j : Nat) : unary (testBelow a) (Rows.slot j) ≠ 0 := by
    apply (below a _).mpr
    rw [level,Rows.slot,finiteLabel]
    have t : mono 0 j < E0.omega := first.bound j
    rcases E0.le_iff_lt_or_eq.mp h with u|u
    · exact E0.lt_trans t u
    · rwa [← u]
  exact (below a _).mp (Rows.lands _ yes i)

def exactCut (h : E0.omega ≤ a) : Sheet (code a) a where
  label := rank a
  bound := inside a h
  onto := ontop a
  order := ordered a

theorem calibrated (h : E0.omega ≤ a) :
    Derives (TI (edge a)) ∧
    Source (code a) ∧
    (∀ ρ : Env, (edge a).holds ρ ↔ test (code a) (ρ 0) (ρ 1) = 1) ∧
    (∀ i j, test (code a) i j = 1 ↔ rank a i < rank a j) ∧
    (∀ i, rank a i < a) ∧
    (∀ e : E0, e < a → ∃ i, rank a i = e) ∧
    (∀ i j, rank a i = rank a j → i=j) := by
  refine ⟨certificate.mp ⟨prove a⟩,accepts a,measure a,?_,inside a h,ontop a,
    fun _ _ w => sameLabel (accepts a).1 (exactCut a h) w⟩
  intro i j
  rw [← ordered]
  unfold Code.Old
  rcases (accepts a).2.1 i j with l|l <;> simp [l]

#print axioms prove
#print axioms measure
#print axioms exactCut
#print axioms calibrated

end PALogic.Spec.PA.Unary.Fib.Section
