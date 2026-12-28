import PRALogic.TermModel

/-!
Term-model completeness for free-variable quantifier-free PRA. In the
countermodel every parameter has a term name. Reification therefore covers
all eligible induction formulas, including nonstandard parameters.
-/
namespace Aperture.PRA.Object
open Bridge

namespace Stage
variable {A : Theory} (s : Stage A)

theorem quoteTerm {f : s.World → s.World} (h : Term f) :
    ∃ t : Tm, ∀ x, t.val (extend x s.names) = f x := by
  induction h with
  | arg => exact ⟨.var 0,fun _ => rfl⟩
  | par x =>
    refine ⟨(s.repr x).sub (fun i => .var (i+1)),?_⟩
    intro u
    rw [Tm.valSub]
    exact (s.value _).trans (s.markRepr _)
  | call g _ ih =>
    refine ⟨.op g (fun i => Classical.choose (ih i)),?_⟩
    intro x
    rw [Tm.val]
    exact congrArg (eval g) (funext fun i => Classical.choose_spec (ih i) x)

theorem quoteFormula {p : s.World → Prop} (h : QF p) :
    ∃ a : Fm, ∀ x, a.holds (extend x s.names) ↔ p x := by
  induction h with
  | eq ht hu =>
    obtain ⟨t,e⟩ := s.quoteTerm ht
    obtain ⟨u,f⟩ := s.quoteTerm hu
    exact ⟨.eq t u,fun x => by rw [Fm.holds,e,f]⟩
  | bot => exact ⟨.bot,fun _ => Iff.rfl⟩
  | imp _ _ ih jh =>
    obtain ⟨p,e⟩ := ih
    obtain ⟨q,f⟩ := jh
    exact ⟨.imp p q,fun x => by rw [Fm.holds,e,f]⟩
  | conj _ _ ih jh =>
    obtain ⟨p,e⟩ := ih
    obtain ⟨q,f⟩ := jh
    exact ⟨.conj p q,fun x => by rw [Fm.holdsConj,e,f]⟩
  | disj _ _ ih jh =>
    obtain ⟨p,e⟩ := ih
    obtain ⟨q,f⟩ := jh
    exact ⟨.disj p q,fun x => by rw [Fm.holdsDisj,e,f]⟩

instance model : Model s.World where
  induction p h base step y := by
    obtain ⟨a,e⟩ := s.quoteFormula h
    have eq (t : Tm) : s.Has (a.plug t) ↔ p (s.mark t) := by
      rw [← s.truth,Fm.holdsPlug,s.value,e]
    obtain ⟨t,rfl⟩ := s.marked y
    refine (eq _).mp (s.sufficient a t ?_ ?_)
    · rw [eq,s.markZero]; exact base
    · intro i hi; rw [eq,s.markSucc]; exact step _ ((eq _).mp hi)

theorem inhabitedContext : Assume s.names s.context := by
  intro q h
  exact (s.truth q).mpr ⟨0,.hyp h⟩

end Stage

variable {A : Theory} {Γ : List Fm} {p : Fm}

/-- All models, including the quotient of *open* terms, not just ℕ. -/
def Consequence (A : Theory) (Γ : List Fm) (p : Fm) :=
  ∀ (M : Type) [Ops M] [Model M], Satisfies M A →
    ∀ ν : Nat → M, Assume ν Γ → p.holds ν

theorem complete (h : Consequence A Γ p) : Derives A Γ p := by
  by_cases e : Consistent A (p.neg::Γ)
  · let s : Stage A := ⟨_,e⟩
    have g : Assume s.names Γ :=
      fun q t => s.inhabitedContext q (List.mem_cons_of_mem _ t)
    have bad := s.inhabitedContext p.neg (List.mem_cons_self ..)
    exact False.elim (((p.holdsNeg _).mp bad) (h s.World s.satisfies s.names g))
  · exact .classical (Classical.byContradiction e)

theorem characterization : Derives A Γ p ↔ Consequence A Γ p :=
  ⟨fun d _ _ _ => sound d, complete⟩

/-- Discharge universal local rules only when each is itself derivable
    in the target theory, with no open contextual assumptions. -/
theorem discharge {B : Theory} (h : ∀ a, A a → Derives B [] a)
    (d : Derives A Γ p) : Derives B Γ p := by
  apply complete
  intro M o m b ν g
  have a : Satisfies M A := fun f e μ =>
    sound (h _ e) b μ (fun _ t => False.elim (List.not_mem_nil t))
  exact sound d a ν g

#print axioms Stage.model
#print axioms complete
#print axioms discharge
end Aperture.PRA.Object
