import ParameterFreeReaders.BuchholzTransformPaths

namespace ParameterFreeReaders.Buchholz

theorem countableHead {i : Nat} {a t : Term} (h : LT (.cons i a t) (D 1 .zero)) : i=0 := by
  change LT (.cons i a t) (.cons 1 .zero .zero) at h
  cases h with
  | index hi => omega
  | arg ha => cases ha
  | tail ht => cases ht

theorem countableTail {i : Nat} {a t : Term}
    (h : LT (.cons i a t) (D 1 .zero)) (hl : Legal (.cons i a t)) :
    LT t (D 1 .zero) := by
  have hi := countableHead h
  subst i
  cases t with
  | zero => exact .zero
  | cons j b u =>
    have hh : headLE 0 a (.cons j b u) := hl.2.2.2
    rcases hh with h|⟨h,_⟩
    · omega
    · subst j
      exact .index (by omega)

theorem countableDomain {t : Term} (ht : Legal t) (hc : LT t (D 1 .zero)) :
    ∀ μ, fundDomain t≠.high μ := by
  induction t with
  | zero => intro μ h; cases h
  | cons i a t ia it =>
    intro μ hh
    have hi := countableHead hc
    subst i
    cases t with
    | cons j b u =>
      rw [fundDomain] at hh
      exact it ht.2.1 (countableTail hc ht) μ hh
    | zero =>
      cases a with
      | zero => cases hh
      | cons j b u =>
        rw [fundDomain] at hh
        cases hd : fundDomain (.cons j b u) <;> simp [FundDomain.collapse,hd] at hh

/-- Every actual branch out of a legal countable term has a numerical
index. This uses only legal top-level list order, no branch preservation. -/
theorem countableBranchNumeric {t : Term} (hl : Legal t) (hc : LT t (D 1 .zero))
    (z : FundIndex) (hz : (fundDomain t).admits z) : ∃ n,z=.num n := by
  cases hd : fundDomain t with
  | empty => rw [hd] at hz; cases hz
  | high μ => exact False.elim (countableDomain hl hc μ hd)
  | successor | numeric =>
    rw [hd] at hz
    cases z with
    | num n => exact ⟨n,rfl⟩
    | high u => cases hz

theorem RestrictedPath.strictOfNonempty {t u : Term} (p : RestrictedPath t u)
    (h : p.indices≠[]) : LT u t := by
  induction p with
  | same t => exact False.elim (h rfl)
  | step s p ih =>
    cases p with
    | same v => exact s.strict
    | step s' p' => exact trans (ih (by simp [RestrictedPath.indices])) s.strict

#print axioms countableBranchNumeric
#print axioms RestrictedPath.strictOfNonempty

end ParameterFreeReaders.Buchholz
