import ApertureDiagramAxioms

/-!
A family of classical truth diagrams at a fixed ceiling. Every positive
existence and negative universal can enlarge the context by *one* fresh
name, without changing any old truth value. The interface has no proof
checker, no syntactic consistency predicate and no choice axiom.
-/
namespace Z3Source.Diagram

def Agrees (c : Ctx) (s : SortTy) (V W : Fm → Prop) :=
  ∀ a, a.wf c = true → (V a ↔ W (a.lift s 0))

structure Logic (c : Ctx) (V : Fm → Prop) : Prop where
  zero : ¬ V .bot
  neg : ∀ {x}, Fm.wf c x = true → (V (.neg x) ↔ ¬V x)
  conj : ∀ {x y}, Fm.wf c x = true → Fm.wf c y = true → (V (.and x y) ↔ V x ∧ V y)
  disj : ∀ {x y}, Fm.wf c x = true → Fm.wf c y = true → (V (.or x y) ↔ V x ∨ V y)
  arr : ∀ {x y}, Fm.wf c x = true → Fm.wf c y = true → (V (.imp x y) ↔ (V x → V y))
  inst : ∀ {s x u}, c.allows s = true → Fm.wf (c.push s) x = true → Tm.has c s u = true →
    V (.all s x) → V (x.subst s 0 u)
  pack : ∀ {s x u}, c.allows s = true → Fm.wf (c.push s) x = true → Tm.has c s u = true →
    V (x.subst s 0 u) → V (.ex s x)
  eqR : ∀ {s u}, c.allows s = true → Tm.has c s u = true → V (.eq s u u)
  change : ∀ {s x u v}, c.allows s = true → Tm.has c s u = true → Tm.has c s v = true →
    Fm.wf (c.push s) x = true → V (.eq s u v) → V (x.subst s 0 u) → V (x.subst s 0 v)
  comp : ∀ {s x}, c.allows (.set s) = true → Fm.wf (c.push s) x = true → V (compFormula s x)
  ext : ∀ {s}, c.allows (.set s) = true → V (extFormula s)
  ind : ∀ {x}, c.allows .nat = true → Fm.wf (c.push .nat) x = true → V (indFormula x)
  pa : c.allows .nat = true → ∀ ax : PAAxiom, V ax.formula

structure Model (k : Nat) where
  state : Ctx → (Fm → Prop) → Prop
  ceiling : ∀ {c V}, state c V → c.length = k
  laws : ∀ {c V}, state c V → Logic c V
  witness : ∀ {c V s x}, state c V → c.allows s = true → Fm.wf (c.push s) x = true →
    V (.ex s x) → ∃ W, state (c.push s) W ∧ Agrees c s V W ∧ W x
  challenge : ∀ {c V s x}, state c V → c.allows s = true → Fm.wf (c.push s) x = true →
    ¬V (.all s x) → ∃ W, state (c.push s) W ∧ Agrees c s V W ∧ ¬W x

variable {k : Nat} {c : Ctx} {s : SortTy} {a : Fm} {xs ys : Signed}

theorem World.realize (w : World c) : Logic c w.yes :=
  ⟨w.zero,w.neg,w.conj,w.disj,w.arr,(fun _ _ e h => w.inst h e),w.pack,w.eqR,
    (fun _ _ _ b p => w.change p b),w.comp,w.ext,w.ind,w.pa⟩

theorem agree {p : World c} {q : World (c.push s)} (h : Later p q) :
    Agrees c s p.yes q.yes := by
  intro x e
  refine ⟨h.1 x,fun a => ?_⟩
  exact (p.total x e).resolve_right (fun n => q.apart a (h.2 x n))

def canonical (k : Nat) : Model k where
  state c V := c.length = k ∧ ∃ t : World c, t.yes = V
  ceiling h := h.1
  laws := by rintro c _ ⟨_,w,rfl⟩; exact w.realize
  witness := by
    rintro c _ s x ⟨eq,w,rfl⟩ _ _ h
    obtain ⟨q,p,f⟩ := witness w h
    exact ⟨q.yes,⟨by rw [Ctx.push_length,eq],q,rfl⟩,agree p,f⟩
  challenge := by
    rintro c _ s x ⟨eq,w,rfl⟩ g b h
    obtain ⟨q,p,f⟩ := challenge w (w.denial (x := .all s x) (by simp [Fm.wf,g,b]) h)
    exact ⟨q.yes,⟨by rw [Ctx.push_length,eq],q,rfl⟩,agree p,fun e => q.apart e f⟩

def Valid (c : Ctx) (xs ys : Signed) :=
  ∀ (m : Model c.length) (V : Fm → Prop), m.state c V →
    All V xs → All (fun a => ¬V a) ys → False

theorem complete (h : Fits c xs) (g : Fits c ys) (v : Valid c xs ys) : Der c xs ys := by
  apply Classical.byContradiction
  intro n
  obtain ⟨w,x,y⟩ := counter n h g
  exact v (canonical c.length) w.yes ⟨rfl,w,rfl⟩ x (fun a m t => w.apart t (y a m))

theorem prove (h : a.wf (Ctx.empty k) = true)
    (v : ∀ (m : Model k) (V : Fm → Prop), m.state (Ctx.empty k) V → V a) :
    ∃ p : Pf, infer (Ctx.empty k) p = some ⟨[],[a]⟩ := by
  apply complete (xs := []) (ys := [a]) (c := Ctx.empty k)
    (by simp [Fits]) (by simp [Fits,h])
  unfold Valid
  rw [show (Ctx.empty k).length = k by simp [Ctx.empty]]
  exact fun m V e _ n => n _ (by simp) (v m V e)

#print axioms complete
#print axioms prove
end Z3Source.Diagram
