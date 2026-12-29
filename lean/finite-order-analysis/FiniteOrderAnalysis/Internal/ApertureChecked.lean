import FiniteOrderAnalysis.Internal.ApertureSound

namespace Aperture.Model
open Z3Source Bridge

-- Formula.holds is the small arithmetic interpretation from the PR
-- representation proof. Only assert agreement on the generated grammar.
def Agree (a : Fm) := ∀ ρ : Env, holds ρ a ↔ Formula.holds (ρ .nat) (ρ .real) a

variable {a b : Fm}

theorem eqN (x y : NumTm) : Agree (.eqN x y) := fun _ => Iff.rfl
theorem memN (t : NumTm) (i : Nat) : Agree (.memN t i) := fun _ => Iff.rfl
theorem graphAgree (x y : NumTm) : Agree (graph x y) := memN _ _
theorem both (x : Agree a) (y : Agree b) : Agree (.and a b) := fun ρ => and_congr (x ρ) (y ρ)
theorem impl (x : Agree a) (y : Agree b) : Agree (.imp a b) := fun ρ => imp_congr (x ρ) (y ρ)
theorem negate (x : Agree a) : Agree (.neg a) := fun ρ => not_congr (x ρ)

theorem boundNum (h : Agree a) (ρ : Env) (x : Nat) :
    holds (bind ρ .nat x) a ↔ Formula.holds (Formula.push x (ρ .nat)) (ρ .real) a := by
  rw [h,front]
  rfl

theorem allN (h : Agree a) : Agree (.all .nat a) := fun ρ => forall_congr' (boundNum h ρ)
theorem exN (h : Agree a) : Agree (.ex .nat a) := fun ρ => exists_congr (boundNum h ρ)

theorem allReal (h : Agree a) : Agree (.all .real a) := by
  intro ρ
  rw [holds,Formula.holds]
  apply forall_congr'
  intro X
  rw [h,front]
  rfl

theorem vec {n : Nat} (h : Agree a) : Agree (Formula.exVec n a) := by
  induction n generalizing a with
  | zero => exact h
  | succ n ih => exact ih (exN h)

theorem conj {n : Nat} (f : Fin n → Fm) (h : ∀ i, Agree (f i)) :
    Agree (Formula.conjunction n f) := by
  induction n with
  | zero => exact fun _ => Iff.rfl
  | succ n ih => exact both (h 0) (ih _ fun i => h i.succ)

theorem represent {n} (p : PR n) (xs : Formula.Terms n) (y : NumTm) :
    Agree (Formula.represent p xs y) := by
  induction p generalizing y with
  | zero | succ | proj => exact eqN _ _
  | comp f gs ih jh =>
    rw [Formula.represent]
    apply vec
    apply both
    · apply conj
      intro i
      exact jh i _ _
    · exact ih _ _
  | recN b f ih jh =>
    rw [Formula.represent]
    apply allReal
    apply impl
    · apply both
      · exact allN (impl (ih _ _) (graphAgree _ _))
      · exact allN (allN (allN (impl (both (graphAgree _ _) (jh _ _)) (graphAgree _ _))))
    · exact graphAgree _ _

theorem woAgree (p : PR 2) : Agree (WO (Formula.formula p)) := by
  apply allReal
  apply impl
  · exact both (allN (exN (graphAgree _ _)))
      (allN (allN (allN (impl (both (graphAgree _ _) (graphAgree _ _)) (eqN _ _)))))
  · exact exN (exN (exN (both (graphAgree _ _) (both (graphAgree _ _)
      (negate (represent _ _ _))))))

def initial : Env := fun s _ => empty s

theorem fails (i : Input Formula.formula) (g : Nat → Nat) :
    ∃ m, test i.code (g (m+1)) (g m) ≠ 1 := by
  have h := (woAgree i.code initial).mp (singleton i.checked initial)
  exact (Formula.wellOrderFormula _ _ _).mp h g

theorem checkedWF (i : Input Formula.formula) :
    WellFounded (fun y x => test i.code y x = 1) := by
  let R := fun y x => test i.code y x = 1
  let Bad := {x // ¬ Acc R x}
  have prev (x : Bad) : ∃ y : Bad, R y.val x.val := by
    apply Classical.byContradiction
    intro impossible
    apply x.property
    constructor
    intro y hy
    exact Classical.byContradiction fun hn => impossible ⟨⟨y,hn⟩,hy⟩
  constructor
  intro x
  apply Classical.byContradiction
  intro bad
  let orbit : Nat → Bad := Nat.rec ⟨x,bad⟩ fun _ b => Classical.choose (prev b)
  obtain ⟨m,fail⟩ := fails i (fun n => (orbit n).val)
  exact fail (Classical.choose_spec (prev (orbit m)))

#print axioms woAgree
#print axioms fails
#print axioms checkedWF
end Aperture.Model
