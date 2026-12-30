import ArithmeticSemantics.Diagram.Colimit

/-! One countable term-name diagram at level k. Parameters are the free
indices of the stock syntax. Quantification uses *all* correctly sorted
terms, not only the standard numerals or the terms in one finite stage.
Equality is the model's predicate, not literal syntactic equality. -/
namespace Z3Source.Diagram

structure Henkin (k : Nat) where
  truth : Fm → Prop
  laws : ∀ {c : Ctx}, c.length = k → Logic c truth
  forallLaw : ∀ {c : Ctx} {s x}, c.length = k → c.allows s = true → Fm.wf (c.push s) x = true →
    (truth (.all s x) ↔ ∀ u : Tm, u.ty = s → truth (x.subst s 0 u))
  existsLaw : ∀ {c : Ctx} {s x}, c.length = k → c.allows s = true → Fm.wf (c.push s) x = true →
    (truth (.ex s x) ↔ ∃ u : Tm, u.ty = s ∧ truth (x.subst s 0 u))

variable {k : Nat} {m : Model k} {c : Ctx} {s : SortTy} {x : Fm}

namespace Stage
theorem allAtLimit (p : Stage m) (l : c.length = k) (a : c.allows s = true)
    (b : x.wf (c.push s) = true) :
    p.limit (.all s x) ↔ ∀ u : Tm, u.ty = s → p.limit (x.subst s 0 u) := by
  have h : (Fm.all s x).wf c = true := by simp [Fm.wf,a,b]
  constructor
  · intro y u e
    have g : s.level < k := l ▸ (of_decide_eq_true a : s.level < c.length)
    obtain ⟨n,f,d⟩ := p.commonRoom l h g e
    simp only [Fm.wf,Bool.and_eq_true] at f
    exact (p.holds (p.run n).len).inst f.1 f.2 d y
  · intro every
    obtain ⟨n,f,t⟩ := p.responds l h
    rw [p.atStage n f]
    have fn := (p.moves (Nat.le_succ n)).fmOK f
    simp only [Fm.wf,Bool.and_eq_true] at fn f
    apply Classical.byContradiction
    intro bad
    obtain ⟨u,d,w⟩ := t f.1 f.2 bad
    have r := sub_fm fn.2 fn.1 d (Nat.zero_le _)
    exact w ((p.atStage (n+1) r).mp (every u ((tm_has _ _ _).mp d).2))

theorem exAtLimit (p : Stage m) (l : c.length = k) (a : c.allows s = true)
    (b : x.wf (c.push s) = true) :
    p.limit (.ex s x) ↔ ∃ u : Tm, u.ty = s ∧ p.limit (x.subst s 0 u) := by
  have h : (Fm.ex s x).wf c = true := by simp [Fm.wf,a,b]
  constructor
  · intro y
    obtain ⟨n,f,t⟩ := p.responds l h
    rw [p.atStage n f] at y
    have fn := (p.moves (Nat.le_succ n)).fmOK f
    simp only [Fm.wf,Bool.and_eq_true] at fn f
    obtain ⟨u,d,w⟩ := t f.1 f.2 y
    exact ⟨u,((tm_has _ _ _).mp d).2,(p.atStage _ (sub_fm fn.2 fn.1 d (Nat.zero_le _))).mpr w⟩
  · rintro ⟨u,e,y⟩
    have g : s.level < k := l ▸ (of_decide_eq_true a : s.level < c.length)
    obtain ⟨n,f,d⟩ := p.commonRoom l h g e
    simp only [Fm.wf,Bool.and_eq_true] at f
    exact (p.holds (p.run n).len).pack f.1 f.2 d y

def model (p : Stage m) : Henkin k :=
  ⟨p.limit,p.holds,p.allAtLimit,p.exAtLimit⟩

end Stage

theorem henkin (h : x.wf (Ctx.empty k) = true)
    (v : ∀ M : Henkin k, M.truth x) :
    ∃ p : Pf, infer (Ctx.empty k) p = some ⟨[],[x]⟩ := by
  apply prove h
  intro m V e
  let p : Stage m := ⟨Ctx.empty k,V,e⟩
  have g := (p.atStage 0 h).mp (v p.model)
  change V (Ren.fm (Ren.rev (Ctx.empty k)) x) at g
  rwa [Ren.revEmpty h] at g

theorem countermodel (h : x.wf (Ctx.empty k) = true)
    (bad : ¬ ∃ p : Pf, infer (Ctx.empty k) p = some ⟨[],[x]⟩) :
    ∃ M : Henkin k, ¬ M.truth x :=
  Classical.not_forall.mp (fun v => bad (henkin h v))

#print axioms henkin
#print axioms countermodel
end Z3Source.Diagram

