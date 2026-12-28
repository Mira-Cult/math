import GuardedSequent.Stock.StockInterpret
namespace RichGentzen.Stock
open Z3Source
variable {k : Nat} {s : S} {C D : Br}
def symR {k : Nat} {s : S} {C : Br} {x y : V k s} (h : Rel s x y C) : Rel s y x C := by
  cases s with
  | nat => exact ⟨h.2.1,h.1,HasEq.symm h.2.2⟩
  | set t =>
    intro u v
    apply Fact.introArr
    intro D d r
    have b := Fact.applyArrAt (h v u) d (symR r)
    exact ⟨b.2,b.1⟩

termination_by structural s

def Rel.symm {x y : V k s} (h : Rel s x y C) : Rel s y x C := symR h

def transR {k : Nat} {s : S} {C : Br} {x y z : V k s} (h : Rel s x y C) (g : Rel s y z C) :
    Rel s x z C := by
  cases s with
  | nat => exact ⟨h.1,g.2.1,HasEq.trans h.2.2 g.2.2⟩
  | set t =>
    intro u v
    apply Fact.introArr
    intro D d r
    have b := Fact.applyArrAt (h u v) d r
    have c := Fact.applyArrAt (g v v) d (transR (Rel.symm r) r)
    exact ⟨Fact.introArr (fun _ e p => Fact.applyArrAt c.1 e (Fact.applyArrAt b.1 e p)),
       Fact.introArr (fun _ e p => Fact.applyArrAt b.2 e (Fact.applyArrAt c.2 e p))⟩

termination_by structural s

def Rel.trans {x y z : V k s} (h : Rel s x y C) (g : Rel s y z C) : Rel s x z C :=
  transR h g

def Rel.left {x y : V k s} (h : Rel s x y C) : Good s x C := by
  cases s with
  | nat => exact h.1
  | set => exact Rel.trans h (Rel.symm h)

def Rel.right {x y : V k s} (h : Rel s x y C) : Good s y C := Rel.left (Rel.symm h)

def Good.refl {x : V k s} (hk : 1 < k) (h : Good s x C) : Rel s x x C := by
  cases s with
  | nat => exact ⟨h,h,HasEq.here (.refl (tag_ok x (lv_nat hk)))⟩
  | set => exact h

def N.transport {x y : V k .nat} (h : N x C) (p : HasEq k C (tag x) (tag y)) : N y C := by
  intro w
  apply Fact.introArr
  intro D u i
  have r := Fact.applyArr (i.1 x y) (p.mono u)
  exact Fact.applyArr r.1 (Fact.applyArrAt (h w) u i)

def N.zero (C : Br) : N (z k) C := by
  intro w
  exact Fact.introArr (fun _ _ i => i.2.1)

def N.succ {x : V k .nat} (p : N x C) : N (su x) C := by
  intro w
  apply Fact.introArr
  intro D h i
  exact Fact.applyArr (i.2.2 x) (Fact.applyArrAt (p w) h i)

/-- Membership of N supports every presented E-invariant predicate. -/
def N.recognize (hk : 1 < k) {P : V k .nat → Fact k} {x : V k .nat} (p : N x C) (defP : Offered .nat P)
    (eqv : ∀ D, C ⊆ D → ∀ u v, HasEq k D (tag u) (tag v) → P u D → P v D)
    (start : P (z k) C) (next : ∀ D, C ⊆ D → ∀ u, P u D → P (su u) D) : P x C := by
  apply defP.out hk x
  apply Fact.applyArr (p defP.witness)
  constructor
  · intro u v
    apply Fact.introArr
    intro D h e
    exact ⟨Fact.introArr (fun R d x => defP.into hk v
              (eqv R (h.trans d) u v (HasEq.mono e d) (defP.out hk u x))),
           Fact.introArr (fun R d x => defP.into hk u
              (eqv R (h.trans d) v u (HasEq.symm (HasEq.mono e d)) (defP.out hk v x)))⟩
  · constructor
    · exact defP.into hk _ start
    · intro u
      exact Fact.introArr (fun D d x => defP.into hk _ (next D d u (defP.out hk u x)))

def N.add {x y : V k .nat} (hk : 1 < k) (p : N x C) (q : N y C) : N (plus x y) C := by
  have h := lv_nat hk
  have g := tag_ok x h
  have hx := OT.const ((plain k).more .nat h) x h
  have i := OT.first (plain k) h
  have o : Offered .nat (fun u => N (plus x u)) :=
    FT.offer h ((hx.add i).number hk) ()
  apply N.recognize hk q o
  · intro D _ u v eq a
    exact N.transport a (HasEq.add (HasEq.here (.refl g)) eq)
  · exact N.transport p (HasEq.here (.sym (.addZ g)))
  · intro D _ u a
    exact N.transport (N.succ a) (HasEq.here (.sym (.addS g (tag_ok u h))))

def N.mul {x y : V k .nat} (hk : 1 < k) (p : N x C) (q : N y C) : N (times x y) C := by
  have h := lv_nat hk
  have g := tag_ok x h
  have hx := OT.const ((plain k).more .nat h) x h
  have i := OT.first (plain k) h
  have o : Offered .nat (fun u => N (times x u)) :=
    FT.offer h ((hx.mul i).number hk) ()
  apply N.recognize hk q o
  · intro D _ u v eq a
    exact N.transport a (HasEq.mul (HasEq.here (.refl g)) eq)
  · exact N.transport (N.zero _) (HasEq.here (.sym (.mulZ g)))
  · intro D d u a
    exact N.transport (N.add hk a ((N x).mono p d)) (HasEq.here (.sym (.mulS g (tag_ok u h))))
end RichGentzen.Stock
