import GuardedSequent.Stock.StockTemplates
namespace RichGentzen.Stock
open Z3Source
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

def OT.inv {w} (h : 1 < k) (p : OT B .real x w) :
    FT B x.invariant (fun r => Inv (w r)) := by
  have n := lv_nat h
  let U := B.more .nat n
  have v := OT.first U n
  have u := (OT.first B n).push n
  have t := (p.push n).push n
  exact FT.all n (FT.all n ((u.eq v).imp ((t.ap u).iff (t.ap v))))

def OT.ind {w} (h : 1 < k) (p : OT B .real x w) :
    FT B x.induct (fun r => Ind (w r)) := by
  have n := lv_nat h
  have u := OT.first B n
  have t := p.push n
  exact (p.ap (OT.zero B n)).and (FT.all n ((t.ap u).imp (t.ap u.succ)))

def OT.number {v} (h : 1 < k) (p : OT B .nat x v) :
    FT B x.number (fun r => N (v r)) := by
  have j : SortTy.real.level < k := h
  have w := OT.first B j
  exact FT.all j (((w.inv h).and (w.ind h)).imp (w.ap (p.push j)))

def makeGuard {k : Nat} {s : S} {α : Type} {B : Base k α} {x y : E} (h : 1 < k) (g : s.level < k) {v w}
    (p : OT B s x v) (q : OT B s y w) :
    FT B (E.equality s x y) (fun r => Rel s (v r) (w r)) := by
  cases s with
  | nat => exact (p.number h).and ((q.number h).and (p.eq q))
  | set t =>
    have n : t.level < k := Nat.lt_trans (Nat.lt_succ_self _) g
    have u := (OT.first B n).push n
    have u' := OT.first (B.more t n) n
    have d := ((p.push n).push n).ap u
    have e := ((q.push n).push n).ap u'
    exact FT.all n (FT.all n ((makeGuard h n u u').imp (d.iff e)))

termination_by structural s

def OT.eqGuard {v w} (h : 1 < k) (g : s.level < k) (p : OT B s x v) (q : OT B s y w) :
    FT B (E.equality s x y) (fun r => Rel s (v r) (w r)) := makeGuard h g p q

def OT.good (h : 1 < k) (g : s.level < k) {v} (p : OT B s x v) :
    FT B (E.guard s x) (fun r => Good s (v r)) := by
  cases s with
  | nat => exact p.number h
  | set => exact makeGuard h g p p

