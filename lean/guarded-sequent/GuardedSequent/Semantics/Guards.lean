import GuardedSequent.Semantics.Templates
/-! Explicit guard syntax, phase interpretation and semantic closure. -/
namespace RichGentzen
open Z3Source

namespace E
def up2 (x : E) := (x.up 0).up 0
def invariant (w : E) : E := .all 0 (.all 0
  (.arr (.eq (.slot 1) (.slot 0)) (.iff (.ap w.up2 (.slot 1)) (.ap w.up2 (.slot 0)))))

def induct (w : E) : E := .conj (.ap w .zero)
  (.all 0 (.arr (.ap (w.up 0) (.slot 0)) (.ap (w.up 0) (.succ (.slot 0)))))

def number (x : E) : E :=
  .all 1 (.arr (.conj (invariant (.slot 0)) (induct (.slot 0))) (.ap (.slot 0) (x.up 0)))

def equality : S → E → E → E
  | .nat, x, y => .conj (number x) (.conj (number y) (.eq x y))
  | .set s, x, y => .all s.level (.all s.level
    (.arr (equality s (.slot 1) (.slot 0)) (.iff (.ap x.up2 (.slot 1)) (.ap y.up2 (.slot 0)))))

def guard : S → E → E
  | .nat, x => number x
  | .set s, x => equality (.set s) x x
end E

variable {k : Nat} {s : S} {C D : Br}

def Inv (w : V k .real) : Fact k :=
  Fact.all (fun x => Fact.all (fun y =>
    (numeralE x y).arr ((action w x).iff (action w y))))

def Ind (w : V k .real) : Fact k :=
  (action w (z k)).conj (Fact.all (fun x => (action w x).arr (action w (su x))))

def N (x : V k .nat) : Fact k :=
  Fact.all (fun w : V k .real => ((Inv w).conj (Ind w)).arr (action w x))

def Rel : (s : S) → V k s → V k s → Fact k
  | .nat, x, y => (N x).conj ((N y).conj (numeralE x y))
  | .set s, x, y => Fact.all (fun u : V k s => Fact.all (fun v : V k s =>
      (Rel s u v).arr ((action x u).iff (action y v))))

def Good : (s : S) → V k s → Fact k
  | .nat, x => N x
  | .set s, x => Rel (.set s) x x

theorem lv_nat (h : 1 < k) : SortTy.nat.level < k := Nat.lt_trans (by decide) h

variable {α : Type} {B : Base k α} {x y : E}

theorem OT.inv {w} (h : 1 < k) (p : OT B .real x w) :
    FT B x.invariant (fun r => Inv (w r)) := by
  have n := lv_nat h
  let U := B.more .nat n
  have v := OT.first U n
  have u := (OT.first B n).push n
  have t := (p.push n).push n
  exact FT.all n (FT.all n ((u.eq v).imp ((t.ap u).iff (t.ap v))))

theorem OT.ind {w} (h : 1 < k) (p : OT B .real x w) :
    FT B x.induct (fun r => Ind (w r)) := by
  have n := lv_nat h
  have u := OT.first B n
  have t := p.push n
  exact (p.ap (OT.zero B n)).and (FT.all n ((t.ap u).imp (t.ap u.succ)))

theorem OT.number {v} (h : 1 < k) (p : OT B .nat x v) :
    FT B x.number (fun r => N (v r)) := by
  have j : SortTy.real.level < k := h
  have w := OT.first B j
  exact FT.all j (((w.inv h).and (w.ind h)).imp (w.ap (p.push j)))

theorem OT.eqGuard (h : 1 < k) (g : s.level < k) {v w}
    (p : OT B s x v) (q : OT B s y w) :
    FT B (E.equality s x y) (fun r => Rel s (v r) (w r)) := by
  induction s generalizing α x y with
  | nat => exact (p.number h).and ((q.number h).and (p.eq q))
  | set t ih =>
    have n : t.level < k := Nat.lt_trans (Nat.lt_succ_self _) g
    have u := (OT.first B n).push n
    have u' := OT.first (B.more t n) n
    have d := ((p.push n).push n).ap u
    have e := ((q.push n).push n).ap u'
    exact FT.all n (FT.all n ((ih n u u').imp (d.iff e)))

theorem OT.good (h : 1 < k) (g : s.level < k) {v} (p : OT B s x v) :
    FT B (E.guard s x) (fun r => Good s (v r)) := by
  cases s with
  | nat => exact p.number h
  | set => exact p.eqGuard h g p

theorem Rel.symm {x y : V k s} (h : Rel s x y C) : Rel s y x C := by
  induction s generalizing C with
  | nat => exact ⟨h.2.1,h.1,HasEq.symm h.2.2⟩
  | set t ih =>
    intro u v
    apply Fact.introArr
    intro D d r
    have b := Fact.applyArrAt (h v u) d (ih r)
    exact ⟨b.2,b.1⟩

theorem Rel.trans {x y z : V k s} (h : Rel s x y C) (g : Rel s y z C) :
    Rel s x z C := by
  induction s generalizing C with
  | nat => exact ⟨h.1,g.2.1,HasEq.trans h.2.2 g.2.2⟩
  | set t ih =>
    intro u v
    apply Fact.introArr
    intro D d r
    have b := Fact.applyArrAt (h u v) d r
    have c := Fact.applyArrAt (g v v) d (ih (Rel.symm r) r)
    exact ⟨Fact.introArr (fun _ e p => Fact.applyArrAt c.1 e (Fact.applyArrAt b.1 e p)),
       Fact.introArr (fun _ e p => Fact.applyArrAt b.2 e (Fact.applyArrAt c.2 e p))⟩

theorem Rel.left {x y : V k s} (h : Rel s x y C) : Good s x C := by
  cases s with
  | nat => exact h.1
  | set => exact Rel.trans h (Rel.symm h)

theorem Rel.right {x y : V k s} (h : Rel s x y C) : Good s y C := Rel.left (Rel.symm h)

theorem Good.refl {x : V k s} (hk : 1 < k) (h : Good s x C) : Rel s x x C := by
  cases s with
  | nat => exact ⟨h,h,HasEq.here (.refl (tag_ok x (lv_nat hk)))⟩
  | set => exact h

theorem N.transport {x y : V k .nat} (h : N x C) (p : HasEq k C (tag x) (tag y)) : N y C := by
  intro w
  apply Fact.introArr
  intro D u i
  have r := Fact.applyArr (i.1 x y) (p.mono u)
  exact Fact.applyArr r.1 (Fact.applyArrAt (h w) u i)

theorem N.zero (C : Br) : N (z k) C := by
  intro w
  exact Fact.introArr (fun _ _ i => i.2.1)

theorem N.succ {x : V k .nat} (p : N x C) : N (su x) C := by
  intro w
  apply Fact.introArr
  intro D h i
  exact Fact.applyArr (i.2.2 x) (Fact.applyArrAt (p w) h i)

/-- Membership of N supports every presented E-invariant predicate. -/
theorem N.recognize {P : V k .nat → Fact k} {x : V k .nat} (p : N x C) (defP : Offered .nat P)
    (eqv : ∀ D, C ⊆ D → ∀ u v, HasEq k D (tag u) (tag v) → P u D → P v D)
    (start : P (z k) C) (next : ∀ D, C ⊆ D → ∀ u, P u D → P (su u) D) : P x C := by
  obtain ⟨w,r⟩ := defP.witness
  rw [← r]
  apply Fact.applyArr (p w)
  constructor
  · intro u v
    apply Fact.introArr
    intro D h e
    rw [r,r]
    exact ⟨Fact.introArr (fun R d x => eqv R (h.trans d) u v (HasEq.mono e d) x),
           Fact.introArr (fun R d x => eqv R (h.trans d) v u (HasEq.symm (HasEq.mono e d)) x)⟩
  · constructor
    · rw [r]; exact start
    · intro u; simp only [r]; exact Fact.introArr (fun D d => next D d u)

theorem N.add {x y : V k .nat} (hk : 1 < k) (p : N x C) (q : N y C) : N (plus x y) C := by
  have h := lv_nat hk
  have g := tag_ok x h
  have hx := OT.const ((plain k).more .nat h) x h
  have i := OT.first (plain k) h
  have o : Offered .nat (fun u => N (plus x u)) :=
    FT.offer h ((hx.add i).number hk) ()
  apply N.recognize q o
  · intro D _ u v eq a
    exact N.transport a (HasEq.add (HasEq.here (.refl g)) eq)
  · exact N.transport p (HasEq.here (.sym (.addZ g)))
  · intro D _ u a
    exact N.transport (N.succ a) (HasEq.here (.sym (.addS g (tag_ok u h))))

theorem N.mul {x y : V k .nat} (hk : 1 < k) (p : N x C) (q : N y C) : N (times x y) C := by
  have h := lv_nat hk
  have g := tag_ok x h
  have hx := OT.const ((plain k).more .nat h) x h
  have i := OT.first (plain k) h
  have o : Offered .nat (fun u => N (times x u)) :=
    FT.offer h ((hx.mul i).number hk) ()
  apply N.recognize q o
  · intro D _ u v eq a
    exact N.transport a (HasEq.mul (HasEq.here (.refl g)) eq)
  · exact N.transport (N.zero _) (HasEq.here (.sym (.mulZ g)))
  · intro D d u a
    exact N.transport (N.add hk a ((N x).mono p d)) (HasEq.here (.sym (.mulS g (tag_ok u h))))
end RichGentzen
