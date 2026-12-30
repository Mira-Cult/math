import ArithmeticSemantics.Diagram.Chain

/-! A fair chain. Even dates serve a formula; odd dates grow one sort.
Each request is repeated arbitrarily late, so no explicit bound on the
first stage that contains all its free names is needed. -/
namespace Z3Source.Diagram.Stage
open Ren
variable {k i j : Nat} {m : Model k} {s : SortTy} {x : Fm}

def Job (n : Nat) (p q : Stage m) :=
  Before p q ∧
    (∀ r x, n = 2 * cp r (key x) → Serves p q x) ∧
    (∀ r (s : SortTy), n = 2 * cp r s.level + 1 → s.level < k → p.ctx.depth s < q.ctx.depth s)

theorem next (p : Stage m) (n : Nat) : ∃ q, Job n p q := by
  by_cases u : ∃ r x, n = 2 * cp r (key x)
  · obtain ⟨r,x,rfl⟩ := u
    obtain ⟨q,g,h⟩ := serve p x
    refine ⟨q,g,?_,fun _ _ e => False.elim (by omega)⟩
    intro a y e
    exact (key_inj x y (cp_eq.mp (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e)).2) ▸ h
  by_cases z : ∃ (r : Nat) (s : SortTy), n = 2 * cp r s.level + 1 ∧ s.level < k
  · obtain ⟨r,s,rfl,b⟩ := z
    obtain ⟨q,g,h⟩ := p.enlarge b
    refine ⟨q,g,fun a y e => (u ⟨a,y,e⟩).elim,?_⟩
    intro a t e _
    have f : s.level = t.level :=
      (cp_eq.mp (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.succ.inj e))).2
    exact SortTy.level_injective f ▸ h
  exact ⟨p,.stay _,fun a y e => (u ⟨a,y,e⟩).elim,fun a t e b => (z ⟨a,t,e,b⟩).elim⟩

noncomputable def run (p : Stage m) : Nat → Stage m
  | 0 => p
  | n+1 => Classical.choose (next (run p n) n)

theorem does (p : Stage m) (n : Nat) : Job n (run p n) (run p (n+1)) := by
  rw [run]
  exact Classical.choose_spec (next (run p n) n)

theorem moves (p : Stage m) (e : i ≤ j) : Before (run p i) (run p j) := by
  induction e with
  | refl => exact .stay _
  | @step n _ h => exact h.trans (does p n).1

theorem deep (p : Stage m) (g : s.level < k) (i : Nat) :
    ∃ n, i < (run p n).ctx.depth s := by
  have more (r : Nat) : ∃ n, (run p r).ctx.depth s < (run p n).ctx.depth s := by
    let t := 2 * cp r s.level + 1
    have u : r ≤ t := by have := cp_left r s.level; unfold t; omega
    exact ⟨t+1,Nat.lt_of_le_of_lt ((moves p u).grows s g) ((does p t).2.2 r s rfl g)⟩
  induction i with
  | zero => obtain ⟨n,h⟩ := more 0; exact ⟨n,Nat.lt_of_le_of_lt (Nat.zero_le _) h⟩
  | succ i ih =>
    obtain ⟨r,a⟩ := ih
    obtain ⟨n,b⟩ := more r
    exact ⟨n,Nat.lt_of_le_of_lt (Nat.succ_le_of_lt a) b⟩

theorem covers (p : Stage m) (c : Ctx) (g : c.length = k) :
    ∃ n, Sound c (run p n).ctx idMap := by
  have aux (i : Nat) (b : i ≤ k) :
      ∃ n, ∀ s : SortTy, s.level < i → c.depth s ≤ (run p n).ctx.depth s := by
    induction i with
    | zero => exact ⟨0,fun _ e => False.elim (by omega)⟩
    | succ i ih =>
      obtain ⟨u,h⟩ := ih (by omega)
      let t := SortTy.ofLevel i
      have e : t.level = i := SortTy.level_ofLevel _
      obtain ⟨v,f⟩ := p.deep (s := t) (by omega) (c.depth t)
      refine ⟨max u v,?_⟩
      intro s z
      by_cases a : s.level < i
      · exact Nat.le_trans (h s a) ((p.moves (Nat.le_max_left _ _)).grows s (by omega))
      · have eq : s = t := SortTy.level_injective (by omega)
        subst s
        exact Nat.le_trans (Nat.le_of_lt f) ((p.moves (Nat.le_max_right _ _)).grows t (by omega))
  obtain ⟨n,f⟩ := aux k (Nat.le_refl _)
  refine ⟨n,g.trans (p.run n).len.symm,?_⟩
  intro s a i e
  have h : s.level < k := g ▸ (of_decide_eq_true a : s.level < c.length)
  exact Nat.lt_of_lt_of_le e (f s h)

theorem numRoom (p : Stage m) (ok : SortTy.nat.level < k) (x : NumTm) :
    ∃ n, x.wf (p.run n).ctx = true := by
  have keep {i j} (h : i ≤ j) {u : NumTm} (e : u.wf (p.run i).ctx = true) :
      u.wf (p.run j).ctx = true := by
    have := (moves p h).scope.numOK e
    rwa [id_num] at this
  induction x with
  | zero => exact ⟨0,((p.run 0).allows _).mpr ok⟩
  | var i =>
    obtain ⟨n,t⟩ := p.deep ok i
    exact ⟨n,by simp [NumTm.wf,t,((p.run n).allows _).mpr ok]⟩
  | succ x h =>
    obtain ⟨i,e⟩ := h; exact ⟨i,e⟩
  | add x y l r | mul x y l r =>
    obtain ⟨i,e⟩ := l
    obtain ⟨j,f⟩ := r
    exact ⟨max i j,by simp [NumTm.wf,keep (Nat.le_max_left i j) e,keep (Nat.le_max_right i j) f]⟩

theorem room (p : Stage m) (g : s.level < k) {u : Tm} (e : u.ty = s) :
    ∃ n, u.has (p.run n).ctx s = true := by
  subst s
  cases u with
  | num x =>
    obtain ⟨n,a⟩ := p.numRoom g x
    exact ⟨n,(tm_has _ _ _).mpr ⟨a,rfl⟩⟩
  | setVar t i =>
    obtain ⟨n,a⟩ := p.deep g i
    change i < (p.run n).ctx.depth (.set t) at a
    change SortTy.level (.set t) < k at g
    exact ⟨n,by simp [tm_has,Tm.ty,Tm.wf,((p.run n).allows _).mpr g,a]⟩

end Z3Source.Diagram.Stage

