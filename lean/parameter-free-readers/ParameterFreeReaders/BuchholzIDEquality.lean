import ParameterFreeReaders.BuchholzIDStandard

namespace ParameterFreeReaders.Buchholz.ID

def arithmeticFalse (truth : Nat → List Nat → Bool) (env : Nat → Nat) : Formula → Prop
  | .arith s args b => truth s (args.map (NTerm.eval env))≠b
  | _ => False

def EqualUnder (truth : Nat → List Nat → Bool) (Γ : Sequent) (f g : Nat → NTerm) : Prop :=
  ∀ env, (∀ p∈Γ,arithmeticFalse truth env p) → ∀ i,(f i).eval env=(g i).eval env

theorem NTerm.evalRename (t : NTerm) (r : Nat → Nat) (env : Nat → Nat) :
    (t.rename r).eval env=t.eval (env ∘ r) := by cases t <;> rfl

theorem arithmeticFalseShift (truth : Nat → List Nat → Bool) (env : Nat → Nat)
    (p : Formula) (hp : p.arithmeticLiteral) :
    arithmeticFalse truth env (p.rename Nat.succ) ↔ arithmeticFalse truth (env ∘ Nat.succ) p := by
  cases p with
  | arith s args b =>
    simp [arithmeticFalse,Formula.rename,List.map_map,Function.comp_def,NTerm.evalRename]
  | _ => cases hp

theorem EqualUnder.lift {truth : Nat → List Nat → Bool} {Γ : Sequent} {f g : Nat → NTerm}
    (h : EqualUnder truth Γ f g) (hΓ : ∀ p∈Γ,p.arithmeticLiteral) :
    EqualUnder truth (Γ.map (Formula.rename Nat.succ)) (subLift f) (subLift g) := by
  intro env henv n
  cases n with
  | zero => rfl
  | succ n =>
    change ((f n).rename Nat.succ).eval env=((g n).rename Nat.succ).eval env
    rw [NTerm.evalRename,NTerm.evalRename]
    apply h
    intro p hp
    exact (arithmeticFalseShift _ _ _ (hΓ p hp)).mp
      (henv _ (List.mem_map.mpr ⟨p,hp,rfl⟩))

theorem arithmeticShiftClosed (Γ : Sequent) (hΓ : ∀ p∈Γ,p.arithmeticLiteral) :
    ∀ p∈Γ.map (Formula.rename Nat.succ),p.arithmeticLiteral := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have h := hΓ q hq
  cases q <;> first | trivial | cases h

/-- Atomic transport uses the genuine open literal axiom. After any
ground instantiation the two atoms are complementary when the
arithmetical side literals are false. -/
def StandardProof.atomicTransport {B : Bank} {truth : Nat → List Nat → Bool}
    (A : Formula) (ha : A.rank=0) (Γ : Sequent)
    (hΓ : ∀ p∈Γ,p.arithmeticLiteral) (f g : Nat → NTerm)
    (he : EqualUnder truth Γ f g) :
    StandardProof B truth ((A.subst f).neg::A.subst g::Γ) :=
  .openAxiom _ (by
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl|rfl|hp
    · simp [Formula.rank_neg,Formula.rank_subst,ha]
    · simp [Formula.rank_subst,ha]
    · have hh := hΓ p hp
      cases p <;> first | rfl | cases hh)
    (by
      intro env
      classical
      by_cases h : ∀ p∈Γ,arithmeticFalse truth env p
      · apply Or.inl
        let a := (A.subst f).subst (groundSub env)
        have heq : a=(A.subst g).subst (groundSub env) := by
          dsimp [a]
          rw [Formula.groundAfter,Formula.groundAfter]
          congr 1
          funext n
          exact congrArg NTerm.num (he env h n)
        refine ⟨a,List.mem_map.mpr ⟨A.subst g,by simp,heq.symm⟩,?_,?_⟩
        · apply List.mem_map.mpr
          exact ⟨(A.subst f).neg,by simp,Formula.neg_subst _ _⟩
        · simp [a,Formula.rank_subst,ha]
      · apply Or.inr
        have hw : ∃ p∈Γ,¬arithmeticFalse truth env p := by
          by_cases hh : ∃ p,p∈Γ ∧ ¬arithmeticFalse truth env p
          · exact hh
          · exfalso
            apply h
            intro p hp
            by_cases hne : arithmeticFalse truth env p
            · exact hne
            · exact False.elim (hh ⟨p,hp,hne⟩)
        obtain ⟨p,hp,hp'⟩ := hw
        have hh := hΓ p hp
        cases p with
        | arith s args b =>
          exact ⟨s,args,b,by simp [hp],by simpa [arithmeticFalse] using hp'⟩
        | _ => cases hh)

/-- Transport through a complete NNF formula is structural ordinary
logical derivation. Equality is a special case of EqualUnder. -/
def StandardProof.transport {B : Bank} {truth : Nat → List Nat → Bool}
    (A : Formula) (Γ : Sequent) (hΓ : ∀ p∈Γ,p.arithmeticLiteral)
    (f g : Nat → NTerm) (he : EqualUnder truth Γ f g) :
    StandardProof B truth ((A.subst f).neg::A.subst g::Γ) :=
  match A with
  | .arith s args b => atomicTransport (.arith s args b) rfl Γ hΓ f g he
  | .row i t b => atomicTransport (.row i t b) rfl Γ hΓ f g he
  | .conj a b =>
    let af := a.subst f
    let bt := b.subst f
    let au := a.subst g
    let bu := b.subst g
    let C := Formula.disj af.neg bt.neg
    let da := StandardProof.transport a Γ hΓ f g he
    let db := StandardProof.transport b Γ hΓ f g he
    let la := StandardProof.disj (au::Γ) af.neg bt.neg false da
    let lb := StandardProof.disj (bu::Γ) af.neg bt.neg true db
    let la' := la.weaken (Δ:=au::C::Γ) (by
      intro p hp; simp only [List.mem_cons] at hp ⊢
      rcases hp with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h))
    let lb' := lb.weaken (Δ:=bu::C::Γ) (by
      intro p hp; simp only [List.mem_cons] at hp ⊢
      rcases hp with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h))
    (StandardProof.conj (C::Γ) au bu la' lb').weaken (by
      intro p hp; simp only [List.mem_cons] at hp ⊢
      rcases hp with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h))
  | .disj a b =>
    let af := a.subst f
    let bt := b.subst f
    let au := a.subst g
    let bu := b.subst g
    let C := Formula.disj au bu
    let da := StandardProof.transport a Γ hΓ f g he
    let db := StandardProof.transport b Γ hΓ f g he
    let da' := da.weaken (Δ:=au::af.neg::Γ) (by
      intro p hp; simp only [List.mem_cons] at hp ⊢
      rcases hp with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h))
    let db' := db.weaken (Δ:=bu::bt.neg::Γ) (by
      intro p hp; simp only [List.mem_cons] at hp ⊢
      rcases hp with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h))
    let la := StandardProof.disj (af.neg::Γ) au bu false da'
    let lb := StandardProof.disj (bt.neg::Γ) au bu true db'
    let la' := la.weaken (Δ:=af.neg::C::Γ) (by
      intro p hp; simp only [List.mem_cons] at hp ⊢
      rcases hp with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h))
    let lb' := lb.weaken (Δ:=bt.neg::C::Γ) (by
      intro p hp; simp only [List.mem_cons] at hp ⊢
      rcases hp with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h))
    StandardProof.conj (C::Γ) af.neg bt.neg la' lb'
  | .all a =>
    let af := a.subst (subLift f)
    let au := a.subst (subLift g)
    let Δ := Γ.map (Formula.rename Nat.succ)
    let hd := StandardProof.transport a Δ (arithmeticShiftClosed Γ hΓ)
      (subLift f) (subLift g) (he.lift hΓ)
    let hd' : StandardProof B truth (af.neg.shiftParams.at (.var 0)::au::Δ) := by
      rw [Formula.shiftParams_at_var]
      exact hd
    let exd := StandardProof.ex (au::Δ) af.neg.shiftParams (.var 0) hd'
    let exd' := exd.weaken (Δ:=au::Formula.ex af.neg.shiftParams::Δ) (by
      intro p hp; simp only [List.mem_cons] at hp ⊢
      rcases hp with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h))
    let ud := StandardProof.all (.ex af.neg::Γ) au exd'
    ud.weaken (by
      intro p hp; simp only [List.mem_cons] at hp ⊢
      rcases hp with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h))
  | .ex a =>
    let af := a.subst (subLift f)
    let au := a.subst (subLift g)
    let Δ := Γ.map (Formula.rename Nat.succ)
    let hd := StandardProof.transport a Δ (arithmeticShiftClosed Γ hΓ)
      (subLift f) (subLift g) (he.lift hΓ)
    let hd' := hd.weaken (Δ:=au::af.neg::Δ) (by
      intro p hp; simp only [List.mem_cons] at hp ⊢
      rcases hp with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h))
    let hd'' : StandardProof B truth (au.shiftParams.at (.var 0)::af.neg::Δ) := by
      rw [Formula.shiftParams_at_var]
      exact hd'
    let exd := StandardProof.ex (af.neg::Δ) au.shiftParams (.var 0) hd''
    let exd' := exd.weaken (Δ:=af.neg::Formula.ex au.shiftParams::Δ) (by
      intro p hp; simp only [List.mem_cons] at hp ⊢
      rcases hp with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h))
    StandardProof.all (.ex au::Γ) af.neg exd'

/-- Ordinary equality substitution af an arbitrary NNF formula,
derived using actual finite source rules and the arithmetic equality
relation, rather than treating row predicates as extensional by fiat. -/
def StandardProof.equalityTransport {B : Bank} {truth : Nat → List Nat → Bool}
    (eqSymbol : Nat) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y)
    (A : Formula) (t u : NTerm) :
    StandardProof B truth [(A.at t).neg,A.at u,.arith eqSymbol [t,u] false] :=
  transport A [.arith eqSymbol [t,u] false] (by intro p hp; have he := List.mem_singleton.mp hp; subst p; trivial)
    (argSub t) (argSub u) (by
      intro env henv n
      have h : arithmeticFalse truth env (.arith eqSymbol [t,u] false) := henv _ (by simp)
      change truth eqSymbol [t.eval env,u.eval env]≠false at h
      have ht : truth eqSymbol [t.eval env,u.eval env]=true := by
        cases he : truth eqSymbol [t.eval env,u.eval env] <;> simp_all
      have he := (hEq _ _).mp ht
      cases n with
      | zero => exact he
      | succ n => rfl)

#print axioms StandardProof.transport
#print axioms StandardProof.equalityTransport

end ParameterFreeReaders.Buchholz.ID
