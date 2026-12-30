import ArithmeticSemantics.Diagram.Renamed

/-! A stage has its relative de Bruijn table T. Its exposed table reads
absolute names: old names keep their values when a fresh one is added. -/
namespace Z3Source.Diagram
open Ren

variable {k : Nat} {m : Model k}

structure Stage (m : Model k) where
  ctx : Ctx
  T : Fm → Prop
  state : m.state ctx T

namespace Stage
variable {p q z : Stage m} {s : SortTy} {x : Fm}

def read (p : Stage m) (x : Fm) := p.T (fm (rev p.ctx) x)

theorem logic (p : Stage m) : Logic p.ctx p.read :=
  pull (m.laws p.state) (revGood p.ctx)

theorem len (p : Stage m) : p.ctx.length = k := m.ceiling p.state

theorem allows (p : Stage m) (s : SortTy) : p.ctx.allows s = true ↔ s.level < k := by
  simp [Ctx.allows,p.len]

structure Before (p q : Stage m) : Prop where
  grows : ∀ s, s.level < k → p.ctx.depth s ≤ q.ctx.depth s
  same : ∀ x, x.wf p.ctx = true → (p.read x ↔ q.read x)

theorem Before.stay (p : Stage m) : Before p p := ⟨fun _ _ => Nat.le_refl _,fun _ _ => Iff.rfl⟩

theorem Before.scope (a : Before p q) : Sound p.ctx q.ctx idMap :=
  ⟨p.len.trans q.len.symm,fun s g _ e => Nat.lt_of_lt_of_le e (a.grows s ((p.allows _).mp g))⟩

theorem Before.fmOK (a : Before p q) (e : x.wf p.ctx = true) : x.wf q.ctx = true := by
  have := a.scope.fmOK e; rwa [id_fm] at this

theorem Before.tmOK (a : Before p q) {t} (e : Tm.has p.ctx s t = true) : t.has q.ctx s = true := by
  have := a.scope.tmOK e; rwa [id_tm] at this

theorem Before.trans (a : Before p q) (b : Before q z) : Before p z :=
  ⟨fun s e => Nat.le_trans (a.grows s e) (b.grows s e),
    fun x e => (a.same x e).trans (b.same x (a.fmOK e))⟩

theorem extend {W} (h : m.state (p.ctx.push s) W) (a : Agrees p.ctx s p.T W) :
    Before p ⟨_,W,h⟩ := by
  constructor
  · intro t g
    change p.ctx.depth t ≤ (p.ctx.push s).depth t
    rw [depth ((p.allows t).mpr g)]; unfold under; split <;> omega
  · intro x e
    change p.T _ ↔ W (fm (rev (p.ctx.push s)) x)
    rw [revLift e]
    exact a _ ((revGood p.ctx).fmOK e)

theorem fresh (c : Ctx) (g : c.allows s = true) : (Tm.var s (c.depth s)).has (c.push s) s = true := by
  cases s <;> simp [tm_has,Tm.var,Tm.ty,Tm.wf,NumTm.wf,Ctx.allows_push,g,depth g,under]

theorem openEx (p : Stage m) (g : p.ctx.allows s = true) (b : x.wf (p.ctx.push s) = true)
    (h : p.read (.ex s x)) :
    ∃ q : Stage m, Before p q ∧ p.ctx.depth s < q.ctx.depth s ∧
      ∃ u : Tm, u.has q.ctx s = true ∧ q.read (x.subst s 0 u) := by
  obtain ⟨W,e,a,h'⟩ := m.witness p.state g (((revGood p.ctx).upward s).fmOK b) h
  refine ⟨⟨_,W,e⟩,extend e a,?_,Tm.var s (p.ctx.depth s),fresh _ g,?_⟩
  · change p.ctx.depth s < (p.ctx.push s).depth s
    simp [depth g,under]
  · change W (fm (rev (p.ctx.push s)) _)
    rwa [reopen b g]

theorem openAll (p : Stage m) (g : p.ctx.allows s = true) (b : x.wf (p.ctx.push s) = true)
    (h : ¬p.read (.all s x)) :
    ∃ q : Stage m, Before p q ∧ ∃ u : Tm, u.has q.ctx s = true ∧ ¬ q.read (x.subst s 0 u) := by
  obtain ⟨W,e,a,h'⟩ := m.challenge p.state g (((revGood p.ctx).upward s).fmOK b) h
  refine ⟨⟨_,W,e⟩,extend e a,Tm.var s (p.ctx.depth s),fresh _ g,?_⟩
  change ¬W (fm (rev (p.ctx.push s)) _)
  rwa [reopen b g]

theorem enlarge (p : Stage m) (g : s.level < k) :
    ∃ q : Stage m, Before p q ∧ p.ctx.depth s < q.ctx.depth s := by
  have a := (p.allows s).mpr g
  obtain ⟨x,b,h⟩ : ∃ x, Fm.wf (p.ctx.push s) x = true ∧ p.read (.ex s x) := by
    cases s with
    | nat =>
      have z : (Tm.num .zero).has p.ctx .nat = true := by simp [tm_has,Tm.ty,Tm.wf,NumTm.wf,a]
      have v : Fm.truth.wf (p.ctx.push .nat) = true := rfl
      exact ⟨.truth,v,p.logic.pack a v z ((p.logic.neg (x := .bot) rfl).2 p.logic.zero)⟩
    | set t =>
      exact ⟨specFormula t .bot,specFits a rfl,p.logic.comp a rfl⟩
  obtain ⟨q,l,r,_⟩ := p.openEx a b h
  exact ⟨q,l,r⟩

def Serves (p q : Stage m) : Fm → Prop
  | .ex s x => p.ctx.allows s = true → x.wf (p.ctx.push s) = true → p.read (.ex s x) →
      ∃ u : Tm, u.has q.ctx s = true ∧ q.read (x.subst s 0 u)
  | .all s x => p.ctx.allows s = true → x.wf (p.ctx.push s) = true → ¬p.read (.all s x) →
      ∃ u : Tm, u.has q.ctx s = true ∧ ¬q.read (x.subst s 0 u)
  | _ => True

theorem serve (p : Stage m) (x : Fm) : ∃ q, Before p q ∧ Serves p q x := by
  cases x with
  | ex s x =>
    by_cases e : p.ctx.allows s = true ∧ x.wf (p.ctx.push s) = true ∧ p.read (.ex s x)
    · obtain ⟨q,u,_,h⟩ := p.openEx e.1 e.2.1 e.2.2
      exact ⟨q,u,fun _ _ _ => h⟩
    · exact ⟨p,.stay _,fun a b h => (e ⟨a,b,h⟩).elim⟩
  | all s x =>
    by_cases e : p.ctx.allows s = true ∧ x.wf (p.ctx.push s) = true ∧ ¬p.read (.all s x)
    · obtain ⟨q,u,h⟩ := p.openAll e.1 e.2.1 e.2.2
      exact ⟨q,u,fun _ _ _ => h⟩
    · exact ⟨p,.stay _,fun a b h => (e ⟨a,b,h⟩).elim⟩
  | _ => exact ⟨p,.stay _,trivial⟩

end Stage
end Z3Source.Diagram

