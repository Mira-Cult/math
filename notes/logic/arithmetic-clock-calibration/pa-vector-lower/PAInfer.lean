import PAPorts
/-! Curried natural deduction interface to the unchanged Hilbert rules.
Every constructor in this module produces finite proof data. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib

structure Rule (G : List F) (p : F) where
  run : ∀ A : Ports, Ordinary.At (G.map (F.read A)) (p.read A)

namespace Rule
variable {G : List F} {p q r : F} {x : Nat}

def at0 (G : List F) (p : F) : Rule (p::G) p :=
  ⟨fun _ => Ordinary.newest _ _⟩

def more (h : Rule G p) (q : F) : Rule (q::G) p :=
  ⟨fun _ => Ordinary.weak _ (h.run _)⟩

def pack (h : Rule (p::G) q) : Rule G (.arr p q) :=
  ⟨fun _ => Ordinary.packed _ (h.run _)⟩

def use (h : Rule G (.arr p q)) (z : Rule G p) : Rule G q :=
  ⟨fun _ => Ordinary.app (h.run _) (z.run _)⟩

def clash (h : Rule G p) (z : Rule G (.no p)) (q : F) : Rule G q :=
  ⟨fun _ => Ordinary.explosive _ (h.run _) (z.run _)⟩

def contra (h : Rule (.no p::G) q) (z : Rule (.no p::G) (.no q)) : Rule G p :=
  ⟨fun _ => Ordinary.counter _ (h.run _) (z.run _)⟩

def introNo (h : Rule (p::G) q) (z : Rule (p::G) (.no q)) : Rule G (.no p) :=
  ⟨fun A =>
    let a := Ordinary.deneg (p.read A) (Ordinary.newest (.neg (.neg (p.read A))) (G.map (F.read A)))
    Ordinary.counter _ (Ordinary.app (Ordinary.weak _ (h.pack.run _)) a)
      (Ordinary.app (Ordinary.weak _ (z.pack.run _)) a)⟩

def fromNo (h : Rule G (.no (.no p))) : Rule G p :=
  ⟨fun _ => Ordinary.deneg _ (h.run _)⟩

def split (h : Rule G (.either p q)) (a : Rule (p::G) r) (b : Rule (q::G) r) :
    Rule G r :=
  ⟨fun _ => Ordinary.disj (h.run _) (a.pack.run _) (b.pack.run _)⟩

def fst (h : Rule G (.yes p q)) : Rule G p := ⟨fun _ => Ordinary.first (h.run _)⟩

def snd (h : Rule G (.yes p q)) : Rule G q :=
  let t := at0 G (.no q)
  contra (t.more p).pack (h.more _)

def clear (x : Nat) (G : List F) := G.all (fun p => !p.uses x)

theorem clearSound (A : Ports) (hx : x < 64) (v : clear x G) :
    Ordinary.Fresh x (G.map (F.read A)) := by
  induction G with
  | nil => trivial
  | cons p G i =>
    simp only [clear,List.all_cons,Bool.and_eq_true,Bool.not_eq_true'] at v
    exact ⟨F.ignore A x hx _ v.1,i v.2⟩

def bind (x : Nat) (h : Rule G p) (hx : x < 64) (v : clear x G) :
    Rule G (.all x p) :=
  ⟨fun A => Ordinary.introAll _ (clearSound A hx v) (h.run A)⟩

def atTerm (u : Rule G (.all x p)) (t : Term) (hx : x < 64) (ht : F.low t)
    (s : F.room x t p) : Rule G (p.plug x t) :=
  ⟨fun A => by
    rw [F.put A x hx]
    exact Ordinary.app (Ordinary.give _ (.allElim x t _ (F.cleared A x t ht p s))) (u.run A)⟩

def cutAt (u : Rule G (.all x p)) (y : Nat)
    (hx : x < 64 := by decide) (hy : F.low (.var y) := by decide)
    (s : F.room x (.var y) p := by decide) : Rule G (p.plug x (.var y)) :=
  u.atTerm _ hx hy s

def unpack (h : Rule G (.some x p)) (r : Rule (p::G) q)
    (hx : x < 64) (v : clear x (.no q::G)) : Rule G q :=
  ⟨fun A =>
    let g := h.run A
    let shift : Ordinary.At ((.neg (q.read A)) :: G.map (F.read A)) (.imp (p.read A) (q.read A)) :=
      Ordinary.weak _ (r.pack.run A)
    let n : Ordinary.At ((.neg (q.read A)) :: G.map (F.read A)) (.neg (p.read A)) :=
      Ordinary.oppose _ shift (Ordinary.newest _ _)
    Ordinary.counter _ (Ordinary.introAll x (clearSound A hx v) n)
      (Ordinary.weak _ g)⟩

def whereAt (h : Rule G (.some x p)) (y : Nat)
    (r : Rule (p.plug x (.var y)::G) q)
    (hy : y < 64 := by decide) (ht : F.low (.var x) := by decide)
    (s : F.room y (.var x) (p.plug x (.var y)) := by decide)
    (v : clear y (.no q::G) := by decide)
    (w : clear x (.no q::G) := by decide)
    (e : (p.plug x (.var y)).plug y (.var x) = p := by rfl) : Rule G q := by
  have hx : x < 64 := by simpa [F.low,Term.vars] using ht
  have N : Rule (.no q::G) (.no (p.plug x (.var y))) :=
    ⟨fun _ => Ordinary.oppose _ (Ordinary.weak _ (r.pack.run _)) (Ordinary.newest _ _)⟩
  have M : Rule (.no q::G) (.no p) := by
    have k := (bind y N hy v).atTerm _ hy ht s
    change Rule _ (.no ((p.plug x (.var y)).plug y (.var x))) at k
    rw [e] at k
    exact k
  exact contra (bind x M hx w) (h.more _)

def varGet {G : List F} (p : F) (j : Nat) (ok : G[j]? = Option.some p) :
    Rule G p := by
  induction j generalizing G with
  | zero =>
    cases G with
    | nil => contradiction
    | cons a G => simp only [List.getElem?_cons_zero,Option.some.injEq] at ok; subst a; exact at0 _ _
  | succ j h =>
    cases G with
    | nil => contradiction
    | cons a G => exact (h ok).more _

def assign {j : Nat} (φ : F) (t u : Term) (d : Rule G (.eq t u))
    (a : Rule G (φ.plug j t))
    (hj : j < 64) (ht : F.low t) (hu : F.low u)
    (st : F.room j t φ) (su : F.room j u φ) :
    Rule G (φ.plug j u) :=
  ⟨fun A => by
    have v := a.run A
    rw [F.put A j hj] at v ⊢
    exact Ordinary.app (Ordinary.app (Ordinary.give _
      (.eqSubst j t u _ (F.cleared A j t ht φ st) (F.cleared A j u hu φ su))) (d.run A)) v⟩

end Rule
end PALogic.Spec.PA.Unary.Fib
