import GradedClocks.Internal.ApertureTierSource

/-! Every family application in a direct stock formula, including guard
and extensionality methods, receives a named argument. -/
namespace Aperture.Tier.Source
open Z3Source

theorem stNext (j i : Nat) : stT (j+1) i = allT j (sty (point j i 0)) := rfl
theorem gdNext (j i : Nat) : gdT (j+1) i = allT j (allT j
    (fn (eqT j 1 0) (biT (point j i 1) (point j i 0)))) := rfl
theorem eqNext (j i l : Nat) :
    eqT (j+1) i l = allT j (biT (point j i 0) (point j l 0)) := rfl

theorem pointRename (r : Rename) (j f i : Nat) :
    rename r (point j f i) = point j (r (j+1) f) (r j i) := by
  rw [point,rename,Alias.renamed]

structure Natural (j : Nat) : Prop where
  st : ∀ r i, rename r (stT j i) = stT j (r j i)
  gd : ∀ r i, rename r (gdT j i) = gdT j (r j i)
  eq : ∀ r i l, rename r (eqT j i l) = eqT j (r j i) (r j l)

theorem Natural.each {j} (ok : Natural j) (r : Rename) (a : Ty) :
    rename r (allT j a) = allT j (rename (lift r j) a) := by
  change rename r (.all j (fn (stT j 0) (fn (gdT j 0) a))) = _
  rw [rename,rename,rename,ok.st,ok.gd]
  have z : lift r j j 0 = 0 := by simp [lift,up]
  rw [z]; rfl

theorem natural (j : Nat) : Natural j := by
  induction j with
  | zero => constructor <;> intros <;> rfl
  | succ j ih =>
    constructor
    · intro r i
      rw [stNext,stNext,ih.each]
      simp only [sty,jt,fn,N,rename,point,Alias.renamed]
      simp [lift,up,-Nat.left_eq_add,show j ≠ j+1 by omega]
    · intro r i
      rw [gdNext,gdNext,ih.each,ih.each]
      simp only [biT,andT,fn,N,rename,point,Alias.renamed,ih.eq]
      simp [lift,up,-Nat.left_eq_add,show j ≠ j+1 by omega]
    · intro r i l
      rw [eqNext,eqNext,ih.each]
      simp only [biT,andT,fn,N,rename,point,Alias.renamed]
      simp [lift,up,-Nat.left_eq_add,show j ≠ j+1 by omega]

inductive Plain : Ty → Prop where
  | ground : Plain .ground
  | var (i) : Plain (.var i)
  | arr {a b} : Plain a → Plain b → Plain (fn a b)
  | all {a} (j) : Plain a → Plain (.all j a)
  | atom (j f i) : Plain (point j f i)

namespace Plain
variable {a b : Ty}

theorem direct (h : Plain a) (j c : Nat) : Alias.direct j c a = true := by
  induction h generalizing c with
  | ground | var => rfl
  | arr _ _ l r => simp [Alias.direct,l,r]
  | all _ _ ih => rw [Alias.direct,ih]
  | atom j f i => exact Alias.simple j f i

theorem mapped (h : Plain a) (r : Rename) : Plain (rename r a) := by
  induction h generalizing r with
  | ground => exact .ground
  | var i => exact .var _
  | arr _ _ l q => exact .arr (l _) (q _)
  | all _ _ ih => exact .all _ (ih _)
  | atom j f i => rw [pointRename]; exact .atom _ _ _

theorem cont (h : Plain a) : Plain (jt a) := .arr (.arr h .ground) .ground
theorem stable (h : Plain a) : Plain (sty a) := .arr h.cont h
theorem pair (h : Plain a) (k : Plain b) : Plain (andT a b) :=
  .arr (.arr h (.arr k .ground)) .ground
theorem change (h : Plain a) (k : Plain b) : Plain (biT a b) :=
  pair (.arr h k) (.arr k h)

end Plain

structure Simple (j : Nat) : Prop where
  st : ∀ i, Plain (stT j i)
  gd : ∀ i, Plain (gdT j i)
  eq : ∀ i l, Plain (eqT j i l)

theorem Simple.each {j} (ok : Simple j) {a} (h : Plain a) : Plain (allT j a) :=
  .all _ (.arr (ok.st _) (.arr (ok.gd _) h))

theorem simple (j : Nat) : Simple j := by
  induction j with
  | zero =>
    refine ⟨fun i => .arr .ground (.stable (.var i)),?_,fun i l =>
      .arr .ground (.change (.var i) (.var l))⟩
    exact fun i => .arr .ground (.arr .ground (.arr (.cont .ground) (.change (.var i) (.var i))))
  | succ j ih =>
    constructor
    · intro i; rw [stNext]; exact ih.each (.stable (.atom _ _ _))
    · intro i; rw [gdNext]
      exact ih.each (ih.each (.arr (ih.eq _ _) (.change (.atom _ _ _) (.atom _ _ _))))
    · intro i l; rw [eqNext]; exact ih.each (.change (.atom _ _ _) (.atom _ _ _))

theorem plainUniversal (s : SortTy) {a : Ty} (ha : Plain a) : Plain (universalT s a) := by
  cases s
  · exact .arr .ground ha
  · exact (simple _).each ha

theorem plain (a : Fm) : Plain (ty a) := by
  induction a with
  | bot => exact .ground
  | eq s x y =>
    rw [ty]; cases x <;> cases y <;> cases s <;> simp only [eqTy]
    all_goals first | exact .ground | exact .cont .ground | split; exact (simple _).eq _ _; exact .ground
  | mem s x y =>
    rw [ty]; cases x <;> cases y <;> cases s <;> simp only [memTy]
    all_goals first | exact .ground | split <;> first | exact .atom _ _ _ | exact .var _ | exact .ground
  | neg _ ih => exact .arr ih .ground
  | imp _ _ l r => exact .arr l r
  | and _ _ l r => exact .pair l r
  | or _ _ l r => exact .arr (.arr l .ground) (.arr (.arr r .ground) .ground)
  | all s _ ih => exact plainUniversal s ih
  | ex s _ ih => exact .arr (plainUniversal s (.arr ih .ground)) .ground


theorem direct (j c : Nat) (a : Fm) : Alias.direct j c (ty a) = true :=
  (plain a).direct _ _

/-- This is the full request for an arbitrary substitution in a direct
formula, not just the named specialization rule. -/
theorem simpleBudget (j c : Nat) (x : Ty) (a : Fm) :
    Scan.scan j c x (ty a) = Scan.cost j c x (ty a) ∧
      Scan.scan j c x (ty a) ≤ max (Scan.ht x) (Scan.ht (ty a) + (Scan.ht x - 5*j)) :=
  ⟨Alias.noHidden (direct j c a) _,Alias.directBound (direct j c a) _⟩

end Aperture.Tier.Source
