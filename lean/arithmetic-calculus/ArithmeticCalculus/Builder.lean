import ArithmeticCalculus.Derivation

/-!
Small elaborator for concrete one-conclusion LK certificates.
Its output is just a stock Z3Source.Pf. The elaborator is not trusted:
wrong motives, stale eigenvariables and mismatched arguments must pass
the ordinary final infer test (failure branches need not diagnose them).
-/
namespace Aperture.LK
open Z3Source

structure Room where
  n : Nat
  r : Nat
  ctx : List Fm

def Room.num (g : Room) : Room := ⟨g.n+1,g.r,g.ctx.map (Fm.lift .nat 0)⟩
def Room.real (g : Room) : Room := ⟨g.n,g.r+1,g.ctx.map (Fm.lift .real 0)⟩
def Room.push (g : Room) (a : Fm) : Room := {g with ctx := a::g.ctx}

abbrev N := Room → NumTm
abbrev R := Room → Nat
abbrev F := Room → Fm
structure Built where
  used : List Nat
  pf : Pf

abbrev D := Room → Fm × Built

def vn (g : Room) : N := fun d => .var (d.n - (g.n+1))
def vr (g : Room) : R := fun d => d.r - (g.r+1)
def z : N := fun _ => .zero
def s (x : N) : N := fun g => .succ (x g)
def plus (x y : N) : N := fun g => .add (x g) (y g)
def times (x y : N) : N := fun g => .mul (x g) (y g)
def eq (x y : N) : F := fun g => .eqN (x g) (y g)
def mem (x : N) (u : R) : F := fun g => .memN (x g) (u g)
def no (a : F) : F := fun g => .neg (a g)
def pos (x : N) := no (eq x z)
def both (a b : F) : F := fun g => .and (a g) (b g)
def either (a b : F) : F := fun g => .or (a g) (b g)
def thenF (a b : F) : F := fun g => .imp (a g) (b g)
def allN (p : N → F) : F := fun g => .all .nat (p (vn g) g.num)
def someN (p : N → F) : F := fun g => .ex .nat (p (vn g) g.num)

def err : Fm × Built := (.bot,⟨[],.botL⟩)
def root (d : D) := d ⟨0,0,[]⟩
def closed (d : D) := (root d).2.pf

def back (n : Nat) (xs : List Fm) (p : Pf) : Pf :=
  xs.foldr (fun a q => .unfocusL n (.wkL a q)) p

-- Antecedent positions are stable levels in the *original* room.
-- Keep only used hypotheses, in descending level order.
def Room.get (g : Room) (i : Nat) := g.ctx.getD (g.ctx.length - (i+1)) .bot
def Room.side (g : Room) (ls : List Nat) := ls.map g.get

def union (g : Room) (xs ys : List Nat) :=
  (List.range g.ctx.length).reverse.filter (fun i => xs.contains i || ys.contains i)

def widen (g : Room) (b : Built) (dest : List Nat) (start := 0) :=
  let rec go : List Nat → Nat → Pf
    | [], _ => b.pf
    | i::l, n =>
      if b.used.contains i then go l (n+1) else
        let u := Pf.wkL (g.get i) (go l n)
        if n = 0 then u else .unfocusL n u
  go dest start

def useAt (level : Nat) : D := fun g =>
  let a := g.get level
  (a,⟨[level],.id a⟩)

def discharge (g : Room) (a : Fm) (p : Built) : Built :=
  if p.used.head? = some g.ctx.length then ⟨p.used.drop 1,p.pf⟩
  else ⟨p.used,.wkL a p.pf⟩

def given (a : F) (k : D → D) : D := fun g =>
  let u := a g
  let (b,q) := k (useAt g.ctx.length) (g.push u)
  let r := discharge g u q
  (.imp u b,⟨r.used,.impR r.pf⟩)

def cutIn (a b : Fm) (p q : Pf) : Pf := .cut a (.unfocusR 1 (.wkR b p)) q

def save (p : D) (k : D → D) : D := fun g =>
  let (a,l) := p g
  let (b,r) := k (useAt g.ctx.length) (g.push a)
  let t := discharge g a r
  let ls := union g l.used t.used
  (b,⟨ls,cutIn a b (widen g l ls) (widen g t ls 1)⟩)

def mp (p q : D) : D := fun g =>
  match p g with
  | (.imp a b,l) =>
    let u := (q g).2
    let ls := union g l.used u.used
    let r : Pf := .impL (.unfocusR 1 (.wkR b (widen g u ls))) (back 1 (g.side ls) (.id b))
    (b,⟨ls,cutIn (.imp a b) b (widen g l ls) r⟩)
  | _ => err

def pair (p q : D) : D := fun g =>
  let (a,l) := p g
  let (b,r) := q g
  let ls := union g l.used r.used
  (.and a b,⟨ls,.andR (widen g l ls) (widen g r ls)⟩)

def fst (p : D) : D := fun g =>
  match p g with
  | (.and a b,l) =>
    (a,⟨l.used,cutIn (.and a b) a l.pf (.andL1 b (back 1 (g.side l.used) (.id a)))⟩)
  | _ => err

def snd (p : D) : D := fun g =>
  match p g with
  | (.and a b,l) =>
    (b,⟨l.used,cutIn (.and a b) b l.pf (.andL2 a (back 1 (g.side l.used) (.id b)))⟩)
  | _ => err

def inl (p : D) (other : F) : D := fun g =>
  let (a,l) := p g
  (.or a (other g),⟨l.used,.orR1 (other g) l.pf⟩)

def inr (other : F) (p : D) : D := fun g =>
  let (a,l) := p g
  (.or (other g) a,⟨l.used,.orR2 (other g) l.pf⟩)

def splitOn (p : D) (u v : D → D) : D := fun g =>
  match p g with
  | (.or a b,l) =>
    let (c,r) := u (useAt g.ctx.length) (g.push a)
    let (_,t) := v (useAt g.ctx.length) (g.push b)
    let r' := discharge g a r
    let t' := discharge g b t
    let ls := union g l.used (r'.used ++ t'.used)
    (c,⟨ls,cutIn (.or a b) c (widen g l ls) (.orL (widen g r' ls 1) (widen g t' ls 1))⟩)
  | _ => err

def casesOn (f : F) : D := fun g =>
  let a := f g
  let p := Pf.negR (.id a)
  (.or a (.neg a),⟨[],.ctrR (.orR1 (.neg a) (.unfocusR 1 (.orR2 a p)))⟩)

def absurd (target : F) (p q : D) : D := fun g =>
  let (a,l) := p g
  let r := (q g).2
  let ls := union g l.used r.used
  let b := target g
  (b,⟨ls,cutIn a b (widen g l ls) (.wkR b (.negL (widen g r ls)))⟩)

def explode (target : F) (q : D) : D := fun g =>
  let l := (q g).2
  let c := target g
  (c,⟨l.used,cutIn .bot c l.pf (.wkR c (back 1 (g.side l.used) .botL))⟩)

def refute (f : F) (k : D → D) : D := fun g =>
  let a := f g
  let (_,p) := k (useAt g.ctx.length) (g.push a)
  let r := discharge g a p
  (.neg a,⟨r.used,.negR (.cut .bot r.pf (back 1 (a::g.side r.used) .botL))⟩)

def void : F := fun _ => .bot
def allI (k : N → D) : D := fun g =>
  let (a,p) := k (vn g) g.num
  (.all .nat a,⟨p.used,.allR .nat a ⟨g.side p.used,[]⟩ p.pf⟩)

def realI (k : R → D) : D := fun g =>
  let (a,p) := k (vr g) g.real
  (.all .real a,⟨p.used,.allR .real a ⟨g.side p.used,[]⟩ p.pf⟩)

def inst (p : D) (x : Room → Tm) : D := fun g =>
  match p g with
  | (.all t a,l) =>
    let b := a.subst t 0 (x g)
    (b,⟨l.used,cutIn (.all t a) b l.pf (.allL t a (x g) (back 1 (g.side l.used) (.id b)))⟩)
  | _ => err

def atN (p : D) (x : N) := inst p fun g => .num (x g)
def atR (p : D) (x : R) := inst p fun g => .setVar .nat (x g)
def at2 (p : D) (x y : N) := atN (atN p x) y
def at3 (p : D) (x y u : N) := atN (at2 p x y) u
def at4 (p : D) (x y u v : N) := atN (at3 p x y u) v

def exI (f : N → F) (x : N) (p : D) : D := fun g =>
  let a := f (vn g) g.num
  let l := (p g).2
  (.ex .nat a,⟨l.used,.exR .nat a (.num (x g)) l.pf⟩)

def exE (p : D) (k : N → D → D) : D := fun g =>
  match p g with
  | (.ex .nat a,l) =>
    let (b,r) := k (vn g) (useAt g.ctx.length) (g.num.push a)
    let c := b.subst .nat 0 (.num .zero)
    let t := discharge g a r
    let ls := union g l.used t.used
    (c,⟨ls,cutIn (.ex .nat a) c (widen g l ls)
      (.exL .nat a ⟨g.side ls,[c]⟩ (widen g.num t ls 1))⟩)
  | _ => err

def collect (f : N → F) (k : R → D → D) : D := fun g =>
  let a := f (vn g) g.num
  let (b,r) := k (vr g) (useAt g.ctx.length) (g.real.push (specFormula .nat a))
  let c := b.subst .real 0 (.setVar .nat 0)
  let t := discharge g (specFormula .nat a) r
  let xs := g.side t.used
  (c,⟨t.used,cutIn (compFormula .nat a) c (.wkManyL xs (.comp .nat a))
    (.exL .real (specFormula .nat a) ⟨xs,[c]⟩ t.pf)⟩)

def inductionOn (f : N → F) (base : D) (step : N → D → D) : D :=
  let p : D := fun g =>
    let a := f (vn g) g.num
    (indFormula a,⟨[],.ind a⟩)
  mp (mp p base) (allI fun x => given (f x) (step x))

def pa (a : PAAxiom) : D := fun _ => (a.formula,⟨[],.pa a⟩)

def refl (x : N) : D := fun g =>
  (.eqN (x g) (x g),⟨[],.eqRefl .nat (.num (x g))⟩)

-- Equality substitution uses the exact source rule Γ with two heads.
def change (h : D) (f : N → F) (p : D) : D := fun g =>
  match h g with
  | (.eq .nat x y,l) =>
    let a := f (vn g) g.num
    let b := a.subst .nat 0 x
    let c := a.subst .nat 0 y
    let u := (p g).2
    let ls := union g l.used u.used
    let t := back 2 (g.side ls) (.eqSubst .nat x y a)
    let r := cutIn (.eq .nat x y) c (.wkL b (widen g l ls)) t
    (c,⟨ls,cutIn b c (widen g u ls) r⟩)
  | _ => err

def sym (h : D) : D := fun g =>
  let hp := h g
  match hp.1 with
  | .eq .nat (.num x) _ =>
    change (fun _ => hp) (fun t d => .eqN (t d) (x.lift 0)) (refl (fun _ => x)) g
  | _ => err

def trans (p q : D) : D := fun g =>
  let pp := p g
  match pp.1 with
  | .eq .nat (.num x) _ => change q (fun t d => .eqN (x.lift 0) (t d)) (fun _ => pp) g
  | _ => err

def congr (f : N → N) (p : D) : D := fun g =>
  let pp := p g
  match pp.1 with
  | .eq .nat (.num x) _ =>
    let v := f (fun _ => x) g
    change (fun _ => pp) (fun t d => .eqN (v.lift 0) (f t d)) (refl fun _ => v) g
  | _ => err

end Aperture.LK

