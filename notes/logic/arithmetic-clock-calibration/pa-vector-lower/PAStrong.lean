import PAInfer
/-! Strong induction under a finite context, compiled solely from
ordinary induction, equality and the two axioms for <. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib

abbrev V := Term.var
namespace Rule
variable {G : List F}

def straight (G : List F) (p : F) : Rule G (.arr p p) :=
  ⟨fun _ => Ordinary.give _ (Ordinary.ident _)⟩

def aggregate {q : F} (x : Nat) (p : F) (h : Rule G (.all x (.arr p q)))
    (u : Rule G (.all x p)) : Rule G (.all x q) :=
  ⟨fun _ => Ordinary.app (Ordinary.app (Ordinary.give _ (.allDist x _ _)) (h.run _)) (u.run _)⟩

def inductionAt (x : Nat) (p : F) (hx : x < 64)
    (a : Rule G (p.plug x .zero))
    (s : Rule G (.all x (.arr p (p.plug x (.succ (V x)))))) :
    Rule G (.all x p) :=
  ⟨fun A => by
    have u := a.run A
    have v := s.run A
    rw [F.put A x hx] at u
    change Ordinary.At _ (.all x (.imp (p.read A) ((p.plug x (.succ (V x))).read A))) at v
    rw [F.put A x hx] at v
    exact Ordinary.app (Ordinary.app (Ordinary.give _
      (.ind x (p.read A) (safeBoth x _).1 (safeBoth x _).2)) u) v⟩

def prior (y : Nat) (t : Term) (q : F) := F.all y (.arr (.lt (V y) t) q)

def strongAt (x y : Nat) (p q : F)
    (step : Rule (prior y (V x) q::G) p)
    (hx : x < 64 := by decide)
    (hy : y < 64 := by decide)
    (u : clear x G := by decide)
    (w : clear y (prior y (V x) q::G) := by decide)
    (s : F.room y (V y) (.arr (.lt (V y) (V x)) q) := by decide)
    (d : F.room x (V y) (.arr p q) := by decide)
    (e : F.room x (V x) (.arr p q) := by decide)
    (h0 : (prior y (V x) q).plug x .zero = prior y .zero q := by rfl)
    (hs : (prior y (V x) q).plug x (.succ (V x)) = prior y (.succ (V x)) q := by rfl)
    (hi : (F.arr (.lt (V y) (V x)) q).plug y (V y) = F.arr (.lt (V y) (V x)) q := by rfl)
    (hj : (F.arr p q).plug x (V y) = F.arr q q := by rfl)
    (hk : (F.arr p q).plug x (V x) = F.arr p q := by rfl) :
    Rule G (.all x p) := by
  let H := prior y (V x) q
  have base : Rule G (prior y .zero q) :=
    ⟨fun _ => Ordinary.give _ (.gen y (Ordinary.packed (.lt (V y) .zero)
      (Ordinary.explosive _ (Ordinary.newest _ []) (Ordinary.give _ (.ltZero _)))))⟩
  have t : F.low (V x) := by simpa [F.low,Term.vars,V] using hx
  have k : F.low (V y) := by simpa [F.low,Term.vars,V] using hy
  have left : Rule (H::G) (.arr (.lt (V y) (V x)) q) := by
    have a := (at0 G H).atTerm (V y) hy k s
    rw [hi] at a
    exact a
  have right : Rule (H::G) (.arr (.eq (V y) (V x)) q) := by
    apply pack
    have ij : Rule (.eq (V y) (V x)::H::G) ((F.arr p q).plug x (V y)) := by
      rw [hj]; exact straight _ _
    have ij' := assign (j:=x) (.arr p q) _ _ (at0 _ _) ij hx k t d e
    rw [hk] at ij'
    exact ij'.use (step.more _)
  have cases : Rule (.lt (V y) (.succ (V x))::H::G) (.either (.lt (V y) (V x)) (.eq (V y) (V x))) :=
    ⟨fun _ => Ordinary.app (Ordinary.first (Ordinary.give _ (.ltSucc _ _))) (Ordinary.newest _ _)⟩
  have qs : Rule (H::G) (prior y (.succ (V x)) q) :=
    bind y (pack (cases.split
      ((left.more _).more _ |>.use (at0 _ _))
      ((right.more _).more _ |>.use (at0 _ _)))) hy w
  have seq : Rule G (.all x H) :=
    inductionAt x H hx (by change Rule _ ((prior y (V x) q).plug x .zero); rw [h0]; exact base)
      (by unfold H; rw [hs]; exact bind x qs.pack hx u)
  exact aggregate x H (bind x step.pack hx u) seq

end Rule
end PALogic.Spec.PA.Unary.Fib
