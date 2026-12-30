import ArithmeticSemantics.Diagram.Book

import ArithmeticSemantics.Diagram.Scope

/-! Consolidated maximal-world semantics, truth laws, axiom schema truth, and diagram model. Existing declarations and proof bodies are retained. -/

/-! Henkin steps: copy *all* old truths to a new eigencontext.
Only finite lists are pulled back when refuting a bad extension. -/
namespace Z3Source.Diagram
variable {c : Ctx} {s : SortTy} {x : Fm} {u : Tm} {l : Signed} {P : Fm → Prop}

def image (P : Fm → Prop) (s : SortTy) (x : Fm) :=
  ∃ a, P a ∧ Fm.lift s 0 a = x

theorem imageWf (h : ∀ a, P a → a.wf c = true) :
    ∀ a, image P s a → a.wf (c.push s) = true := by
  rintro _ ⟨a,m,rfl⟩
  exact lift_fm (h a m) _ _

theorem preimage (h : All (image P s) l) : ∃ L, All P L ∧ L.map (Fm.lift s 0) = l := by
  induction l with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons a l ih =>
    obtain ⟨x,e,rfl⟩ := h a (by simp)
    obtain ⟨L,f,rfl⟩ := ih (fun y m => h y (List.mem_cons_of_mem _ m))
    exact ⟨x::L,.cons e f,rfl⟩

theorem fitSide {r : Signed} (h : Fits c l) (g : Fits c r) : (Seq.mk l r).wf c = true := by
  simpa only [Seq.wf,Bool.and_eq_true,List.all_eq_true,Fits] using And.intro h g

def Later (p : World c) (q : World (c.push s)) :=
  (∀ a, p.yes a → q.yes (Fm.lift s 0 a)) ∧ (∀ a, p.no a → q.no (Fm.lift s 0 a))

theorem witness (p : World c) (h : p.yes (.ex s x)) :
    ∃ q : World (c.push s), Later p q ∧ q.yes x := by
  have g := p.yw _ h
  simp only [Fm.wf,Bool.and_eq_true] at g
  have Y := imageWf (s := s) p.yw
  have N := imageWf (s := s) p.nw
  have ok : Safe (c.push s) (add x (image p.yes s)) (image p.no s) := by
    intro l r hl hr d
    obtain ⟨hl',u⟩ := extra hl
    obtain ⟨L,hL,e⟩ := preimage hl'
    obtain ⟨R,hR,rfl⟩ := preimage hr
    have t := d.fit (Fits.cons g.2 (hl'.wf Y)) u
    rw [←e] at t
    obtain ⟨q,hq⟩ := t
    have fit := fitSide (hL.wf p.yw) (hR.wf p.nw)
    exact p.ok (.cons h hL) hR
      ⟨.exL s x ⟨L,R⟩ q,by simp [infer,SeqOf,hq,fit,g.1,g.2,Seq.lift]⟩
  have yw : ∀ a, add x (image p.yes s) a → a.wf (c.push s) = true := by
    intro a m; rcases m with rfl|m; exact g.2; exact Y _ m
  obtain ⟨q,b⟩ := extend ⟨_,_,yw,N,ok⟩
  exact ⟨q,⟨fun a u => b.1 _ (.inr ⟨a,u,rfl⟩),fun a u => b.2 _ ⟨a,u,rfl⟩⟩,b.1 _ (.inl rfl)⟩

theorem challenge (p : World c) (h : p.no (.all s x)) :
    ∃ q : World (c.push s), Later p q ∧ q.no x := by
  have g := p.nw _ h
  simp only [Fm.wf,Bool.and_eq_true] at g
  have Y := imageWf (s := s) p.yw
  have N := imageWf (s := s) p.nw
  have ok : Safe (c.push s) (image p.yes s) (add x (image p.no s)) := by
    intro l r hl hr d
    obtain ⟨hr',u⟩ := extra hr
    obtain ⟨R,hR,e⟩ := preimage hr'
    obtain ⟨L,hL,rfl⟩ := preimage hl
    have t := d.dual.fit (Fits.cons g.2 (hr'.wf N)) u
    rw [←e] at t
    obtain ⟨q,hq⟩ := t.dual
    have fit := fitSide (hL.wf p.yw) (hR.wf p.nw)
    exact p.ok hL (.cons h hR)
      ⟨.allR s x ⟨L,R⟩ q,by simp [infer,SeqOf,hq,fit,g.1,g.2,Seq.lift]⟩
  have nw : ∀ a, add x (image p.no s) a → a.wf (c.push s) = true := by
    intro a m; rcases m with rfl|m; exact g.2; exact N _ m
  obtain ⟨q,b⟩ := extend ⟨_,_,Y,nw,ok⟩
  exact ⟨q,⟨fun a u => b.1 _ ⟨a,u,rfl⟩,fun a u => b.2 _ (.inr ⟨a,u,rfl⟩)⟩,b.2 _ (.inl rfl)⟩

end Z3Source.Diagram


/-! The truth conditions of maximal consistent diagrams. -/
namespace Z3Source.Diagram
variable {c : Ctx} {s t : SortTy} {x y a : Fm} {u v : Tm}
namespace World
variable (w : World c)

theorem denial (h : x.wf c = true) (n : ¬ w.yes x) : w.no x :=
  (w.total x h).resolve_left n

theorem theoremOf (h : x.wf c = true) (d : Der c [] [x]) : w.yes x := by
  apply Classical.byContradiction
  intro n
  exact w.ok .nil (.cons (w.denial h n) .nil) d

theorem zero : ¬ w.yes .bot := fun h =>
  w.ok (.cons h .nil) .nil ⟨.botL,rfl⟩

theorem neg (h : x.wf c = true) : w.yes (.neg x) ↔ ¬w.yes x := by
  constructor
  · intro p q
    exact w.ok (.cons p (.cons q .nil)) .nil ⟨.negL (.id x),by simp [infer,h,SeqOf]⟩
  · intro n
    apply Classical.byContradiction
    intro m
    exact w.ok .nil (.cons (w.denial (x := .neg x) h m) (.cons (w.denial h n) .nil))
      ⟨.negR (.id x),by simp [infer,h,SeqOf]⟩

theorem conj (h : x.wf c = true) (g : y.wf c = true) :
    w.yes (.and x y) ↔ w.yes x ∧ w.yes y := by
  constructor
  · intro p
    constructor
    · apply Classical.byContradiction
      intro n
      exact w.ok (.cons p .nil) (.cons (w.denial h n) .nil)
        ⟨.andL1 y (.id x),by simp [infer,h,g,SeqOf]⟩
    · apply Classical.byContradiction
      intro n
      exact w.ok (.cons p .nil) (.cons (w.denial g n) .nil)
        ⟨.andL2 x (.id y),by simp [infer,h,g,SeqOf]⟩
  · rintro ⟨p,q⟩
    apply Classical.byContradiction
    intro m
    exact w.ok (.cons p (.cons q .nil))
      (.cons (w.denial (x := .and x y) (by simp [Fm.wf,h,g]) m) .nil)
      ⟨.andR (.unfocusL 1 (.wkL y (.id x))) (.wkL x (.id y)),
        by simp [infer,h,g,SeqOf,insertAt?]⟩

theorem disj (h : x.wf c = true) (g : y.wf c = true) :
    w.yes (.or x y) ↔ w.yes x ∨ w.yes y := by
  constructor
  · intro p
    apply Classical.byContradiction
    intro n
    exact w.ok (.cons p .nil)
      (.cons (w.denial h (not_or.mp n).1) (.cons (w.denial g (not_or.mp n).2) .nil))
      ⟨.orL (.unfocusR 1 (.wkR y (.id x))) (.wkR x (.id y)),
        by simp [infer,h,g,SeqOf,insertAt?]⟩
  · intro p
    apply Classical.byContradiction
    intro n
    have m := w.denial (x := .or x y) (by simp [Fm.wf,h,g]) n
    rcases p with p|q
    · exact w.ok (.cons p .nil) (.cons m .nil) ⟨.orR1 y (.id x),by simp [infer,h,g,SeqOf]⟩
    · exact w.ok (.cons q .nil) (.cons m .nil) ⟨.orR2 x (.id y),by simp [infer,h,g,SeqOf]⟩

theorem arr (h : x.wf c = true) (g : y.wf c = true) :
    w.yes (.imp x y) ↔ (w.yes x → w.yes y) := by
  constructor
  · intro p q
    apply Classical.byContradiction
    intro n
    exact w.ok (.cons p (.cons q .nil)) (.cons (w.denial g n) .nil)
      ⟨.impL (.unfocusR 1 (.wkR y (.id x))) (.unfocusL 1 (.wkL x (.id y))),
        by simp [infer,h,g,SeqOf,insertAt?]⟩
  · intro f
    apply Classical.byContradiction
    intro n
    have m := w.denial (x := .imp x y) (by simp [Fm.wf,h,g]) n
    rcases w.total x h with p|q
    · exact w.ok (.cons (f p) .nil) (.cons m .nil)
        ⟨.impR (.wkL x (.id y)),by simp [infer,h,g,SeqOf]⟩
    · exact w.ok .nil (.cons m (.cons q .nil))
        ⟨.impR (.wkR y (.id x)),by simp [infer,h,g,SeqOf]⟩

theorem inst (f : w.yes (.all s x)) (e : u.has c s = true) :
    w.yes (x.subst s 0 u) := by
  have h := w.yw _ f
  simp only [Fm.wf,Bool.and_eq_true] at h
  have r := sub_fm h.2 h.1 e (Nat.zero_le _)
  apply Classical.byContradiction
  intro n
  exact w.ok (.cons f .nil) (.cons (w.denial r n) .nil)
    ⟨.allL s x u (.id (x.subst s 0 u)),by simp [infer,e,h.1,h.2,r,SeqOf]⟩

theorem pack (ok : c.allows s = true) (b : x.wf (c.push s) = true)
    (e : u.has c s = true) (f : w.yes (x.subst s 0 u)) : w.yes (.ex s x) := by
  apply Classical.byContradiction
  intro n
  exact w.ok (.cons f .nil) (.cons (w.denial (by simp [Fm.wf,ok,b]) n) .nil)
    ⟨.exR s x u (.id (x.subst s 0 u)),by simp [infer,e,ok,b,w.yw _ f,SeqOf]⟩

theorem eqR (ok : c.allows s = true) (e : u.has c s = true) : w.yes (.eq s u u) :=
  w.theoremOf (by simp [Fm.wf,ok,e]) ⟨.eqRefl s u,by simp [infer,SeqOf,ok,e]⟩

theorem change (p : w.yes (.eq s u v)) (b : x.wf (c.push s) = true)
    (f : w.yes (x.subst s 0 u)) : w.yes (x.subst s 0 v) := by
  have g := w.yw _ p
  simp only [Fm.wf,Bool.and_eq_true] at g
  apply Classical.byContradiction
  intro n
  exact w.ok (.cons p (.cons f .nil))
    (.cons (w.denial (sub_fm b g.1.1 g.2 (Nat.zero_le _)) n) .nil)
    ⟨.eqSubst s u v x,by simp [infer,SeqOf,g.1.1,g.1.2,g.2,b]⟩

end World
end Z3Source.Diagram


/-! Truth of the primitive axiom schemata at the maximal worlds. -/
namespace Z3Source.Diagram
variable {c : Ctx} {s t : SortTy} {x : Fm}

theorem below (h : c.allows (.set s) = true) : c.allows s = true := by
  have e : s.level+1 < c.length := of_decide_eq_true h
  exact decide_eq_true (Nat.lt_trans (Nat.lt_succ_self _) e : s.level < c.length)

theorem vn (h : c.allows s = true) : (Tm.var0 s).has (c.push s) s = true := by
  cases s <;> simp [tm_has,Tm.var0,Tm.wf,Tm.ty,NumTm.wf,Ctx.allows_push,h,depth h,under]

theorem setHere (h : c.allows (.set s) = true) :
    (Tm.setVar s 0).has (c.push (.set s)) (.set s) = true := vn h

theorem specFits (h : c.allows (.set s) = true) (b : x.wf (c.push s) = true) :
    (specFormula s x).wf (c.push (.set s)) = true := by
  have f := lift_fm b (.set s) 0
  rw [comm] at f
  have hm : (Fm.mem s (Tm.var0 s) (.setVar s 0)).wf ((c.push (.set s)).push s) = true := by
    have w := lift_tm (setHere h) s 1
    rw [Tm.lift,ite_eq_right (by omega : ¬(s = .set s ∧ 1 ≤ 0))] at w
    have u := vn (s := s) (c := c.push (.set s)) (by rw [Ctx.allows_push]; exact below h)
    simp only [Fm.wf,Bool.and_eq_true,Ctx.allows_push]
    exact ⟨⟨h,u⟩,w⟩
  simp only [specFormula,Fm.iff,Fm.wf,Bool.and_eq_true,Ctx.allows_push] at hm ⊢
  exact ⟨below h,⟨hm,f⟩,⟨f,hm⟩⟩

theorem extFits (h : c.allows (.set s) = true) : (extFormula s).wf c = true := by
  have x := below h
  have hs : s ≠ .set s := by
    intro e
    have := congrArg SortTy.level e
    simp [SortTy.level] at this
  have me := vn (c := (c.push (.set s)).push (.set s)) (s := s)
    (by simpa only [Ctx.allows_push] using x)
  simp only [extFormula,Fm.iff,Fm.wf,Bool.and_eq_true,Ctx.allows_push,me]
  simp [tm_has,Tm.ty,Tm.wf,Ctx.allows_push,depth,under,h,x,Ne.symm hs] <;> omega

theorem indFits (h : c.allows .nat = true) (b : x.wf (c.push .nat) = true) :
    (indFormula x).wf c = true := by
  have z : (Tm.num .zero).has c .nat = true := by simp [Tm.has,Tm.wf,Tm.ty,NumTm.wf,h]
  have n : (Tm.num (.succ (.var 0))).has (c.push .nat) .nat = true := vn h
  have h1 := sub_fm b h z (Nat.zero_le _)
  have h2 := sub_fm (lift_fm b .nat 1) (by rwa [Ctx.allows_push]) n (Nat.zero_le _)
  simp only [indFormula,Fm.wf,Fm.substSucc,Bool.and_eq_true]
  exact ⟨h1,⟨h,b,h2⟩,h,b⟩

theorem paFits (h : c.allows .nat = true) (a : PAAxiom) : a.formula.wf c = true := by
  cases a <;>
    simp [PAAxiom.formula,Fm.wf,Fm.eqN,tm_has,Tm.ty,Tm.wf,NumTm.wf,Ctx.allows_push,
      h,depth,under] <;> omega

namespace World
variable (w : World c)

theorem comp (h : c.allows (.set s) = true) (b : x.wf (c.push s) = true) :
    w.yes (compFormula s x) :=
  w.theoremOf (by simp only [compFormula,Fm.wf,Bool.and_eq_true]; exact ⟨h,specFits h b⟩)
    ⟨.comp s x,by simp [infer,h,b,SeqOf]⟩

theorem ext (h : c.allows (.set s) = true) : w.yes (extFormula s) :=
  w.theoremOf (extFits h) ⟨.ext s,by simp [infer,h,SeqOf]⟩

theorem ind (h : c.allows .nat = true) (b : x.wf (c.push .nat) = true) :
    w.yes (indFormula x) :=
  w.theoremOf (indFits h b) ⟨.ind x,by simp [infer,h,b,SeqOf]⟩

theorem pa (h : c.allows .nat = true) (a : PAAxiom) : w.yes a.formula :=
  w.theoremOf (paFits h a) ⟨.pa a,by simp [infer,h,SeqOf]⟩

end World
end Z3Source.Diagram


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

