import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.NamedAt

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace L2Logic.ACA0.Context
open L2Logic.L2
open PALogic.Spec.PA (Term)
open Aperture.Bridge

theorem legacyExVecSafe (lo m x : Nat) (t : Term) (p : Form)
    (hx : x<lo) (ht : ∀ v∈t.vars,v<lo) (h : SafeSubst0 x t p) :
    SafeSubst0 x t (legacyExVec lo m p) := by
  induction m generalizing lo p with
  | zero=>exact h
  | succ m ih=>
    rw [legacyExVec]
    apply ih (lo+1) _ (by omega) (by intro v hv;have := ht v hv;omega)
    right
    exact ⟨fun e=>by have :=ht lo e;omega,h⟩

theorem legacyConjSafe {m : Nat} (f : Fin m→Form) (x : Nat) (t : Term)
    (h : ∀ i, SafeSubst0 x t (f i)) : SafeSubst0 x t (legacyConjunction m f) := by
  induction m with
  | zero=>trivial
  | succ m ih=>exact ⟨h 0,ih _ (fun i=>h i.succ)⟩

theorem legacyRepAtSafe {n : Nat} (p : PR n) (lo X x : Nat) (t : Term)
    (xs : Fin n→Term) (y : Term) (hx : x<lo) (ht : ∀ v∈t.vars,v<lo) :
    SafeSubst0 x t (legacyRepAt lo X p xs y) := by
  induction p generalizing lo X y with
  | zero | succ | proj=>trivial
  | @comp n m f gs ih jh=>
    apply legacyExVecSafe _ _ _ _ _ hx ht
    exact ⟨legacyConjSafe _ _ _ (fun i=>jh i _ _ _ _ (by omega) (by intro v hv;have :=ht v hv;omega)),
      ih _ _ _ _ (by omega) (by intro v hv;have :=ht v hv;omega)⟩
  | @recN k b s ih jh=>
    have fresh (i : Nat) (hi : lo≤i) : i∉t.vars := by intro h;have :=ht i h;omega
    change SafeSubst0 x t (.imp (.and _ _) _)
    constructor
    · constructor
      · right
        exact ⟨fresh lo (by omega),⟨ih _ _ _ _ (by omega) (by intro v hv;have :=ht v hv;omega),trivial⟩⟩
      · right
        refine ⟨fresh lo (by omega),Or.inr ⟨fresh (lo+1) (by omega),Or.inr ⟨fresh (lo+2) (by omega),?_⟩⟩⟩
        exact ⟨⟨trivial,jh _ _ _ _ (by omega) (by intro v hv;have :=ht v hv;omega)⟩,trivial⟩
    · trivial

theorem legacyExVecFreeNum (lo m v : Nat) (p : Form) :
    v∈(legacyExVec lo m p).freeNumVars ↔ v∈p.freeNumVars ∧ (v<lo ∨ lo+m≤v) := by
  induction m generalizing lo p with
  | zero=>simp [legacyExVec];omega
  | succ m ih=>
    rw [legacyExVec,ih]
    simp only [Form.ex0,Form.freeNumVars,List.mem_filter,Bool.and_eq_true,bne_iff_ne]
    constructor
    · rintro ⟨⟨h,hne⟩,b⟩
      exact ⟨h,by omega⟩
    · rintro ⟨h,b⟩
      exact ⟨⟨h,by omega⟩,by omega⟩

theorem legacyConjFreeNum {m : Nat} (f : Fin m→Form) (v : Nat) :
    v∈(legacyConjunction m f).freeNumVars ↔ ∃ i, v∈(f i).freeNumVars := by
  induction m with
  | zero=>simp [legacyConjunction,Form.bot,Form.freeNumVars,Term.vars]
  | succ m ih=>
    simp only [legacyConjunction,Form.and,Form.freeNumVars,List.mem_append,ih]
    constructor
    · rintro (h|⟨i,h⟩)
      · exact ⟨0,h⟩
      · exact ⟨i.succ,h⟩
    · rintro ⟨i,h⟩
      cases i using Fin.cases with
      | zero=>exact Or.inl h
      | succ i=>exact Or.inr ⟨i,h⟩

theorem legacyRepAtFreeNumBound {n : Nat} (p : PR n) (lo X : Nat) (xs : Fin n→Term) (y : Term)
    (hxs : ∀ i v, v∈(xs i).vars→v<lo) (hy : ∀ v, v∈y.vars→v<lo)
    (v : Nat) (hv : v∈(legacyRepAt lo X p xs y).freeNumVars) : v<lo := by
  induction p generalizing lo X y with
  | zero=>exact hy _ (by simpa [legacyRepAt,Form.freeNumVars,Term.vars] using hv)
  | succ=>
    simp only [legacyRepAt,Form.freeNumVars,List.mem_append,Term.vars] at hv
    exact hv.elim (hy _) (hxs 0 _)
  | proj i=>
    simp only [legacyRepAt,Form.freeNumVars,List.mem_append] at hv
    exact hv.elim (hy _) (hxs i _)
  | @comp n m f gs ih jh=>
    rw [legacyRepAt,legacyExVecFreeNum] at hv
    have hl : v<lo+m := by
      rcases hv.1 with h
      simp only [Form.and,Form.freeNumVars,List.mem_append,legacyConjFreeNum] at h
      rcases h with ⟨i,e⟩|e
      · exact jh i (lo+m) X _ _ (fun j v hv=>by have :=hxs j v hv;omega)
          (fun v hv=>by simp [Term.vars] at hv;omega) e
      · exact ih (lo+m) X _ _ (fun j v hv=>by simp [Term.vars] at hv;omega)
          (fun v hv=>by have :=hy v hv;omega) e
    exact hv.2.resolve_right (by omega)
  | @recN k b s ih jh=>
    simp only [legacyRepAt,Form.and,Form.freeNumVars,List.mem_append,List.mem_filter,bne_iff_ne,
      squarePair,Term.vars] at hv
    rcases hv with (base|step)|final
    · have h : v<lo+1 := by
        rcases base.1 with h|h
        · exact ih (lo+1) (X+1) _ _ (fun j v hv=>by have :=hxs j.succ v hv;omega)
            (fun v hv=>by simp [Term.vars] at hv;omega) h
        · simp_all
      omega
    · have h : v<lo+3 := by
        rcases step.1.1.1 with (h|h)|h
        · simp_all
        · exact jh (lo+3) (X+1) _ _
            (fun j v hv=>by
              cases j using Fin.cases with
              | zero=>simp [Term.vars] at hv;omega
              | succ j=>cases j using Fin.cases with
                | zero=>change v ∈ (Term.var lo).vars at hv; simp [Term.vars] at hv;omega
                | succ j=>have :=hxs j.succ v hv;omega)
            (fun v hv=>by simp [Term.vars] at hv;omega) h
        · simp_all
      omega
    · by_cases h : v<lo
      · exact h
      · have hx0 : v∉(xs 0).vars := fun e=>h (hxs 0 v e)
        have hy0 : v∉y.vars := fun e=>h (hy v e)
        simp [hx0,hy0] at final

#print axioms legacyRepAtSafe
#print axioms legacyRepAtFreeNumBound
end L2Logic.ACA0.Context

