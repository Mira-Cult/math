import PrimitiveDescent.Internal.PRDescentMarks

/-! Actual no-question code: ordinary variables use levels in the builder,
    de Bruijn ages in the machine. Type binding never allocates an ordinary
    slot. Specializations at the newest polymorphic variable use replay. -/
namespace Aperture.Graded.PrimitiveDescent.Source
open Z3Source
abbrev E (g : Nat) := Nat → Raw.Prog g
abbrev Env (g : Nat) := List (E g)
variable {g : Nat}

def slot (i : Nat) : E g := fun l => .var (l-(i+1))
def outside : E g := slot 0
def get (xs : Env g) (i : Nat) := xs[i]?.getD outside

def lam (f : E g → E g) : E g := fun l => .bind (f (slot l) (l+1))
def app (p q : E g) : E g := fun l => .feed (p l) (q l)
def poly (p : E g) : E g := fun l => .bind (p l)
def inst (p : E g) (w : W g) : E g := fun l => .seal (p l) w
def newest (p : E g) : E g := fun l => .replay (p l)
def share (v : E g) (f : E g → E g) : E g := app (lam f) v
def twice (f x y : E g) := app (app f x) y
def ident : E g := lam id

/-- For set quantifiers the bound variable has no runtime representative
    in the ordinary list, and [outside] in the callback is unused. -/
def absAt (s : SortTy) (f : E g → E g) : E g :=
  match s with
  | .nat => lam f
  | .set _ => poly (f outside)

def extend (s : SortTy) (v : E g) (xs : Env g) : Env g :=
  match s with
  | .nat => v::xs
  | .set _ => xs

def atNew (s : SortTy) (p n : E g) : E g :=
  match s with
  | .nat => app p n
  | .set _ => newest p

def eta (p : E g) := lam (fun k => app k p)
def both (p q : E g) := lam (fun k => twice k p q)

def zeroN : E g := poly (lam fun _ => lam id)
def succN (n : E g) : E g := share n fun x =>
  poly (lam fun f => lam fun z => app f (twice (newest x) f z))
def addN (m n : E g) : E g := twice (inst n (natW g)) (lam succN) m
def mulN (m n : E g) : E g := share m fun x =>
  twice (inst n (natW g)) (lam fun y => addN y x) zeroN

def number (xs : Env g) : NumTm → E g
  | .var i => get xs i
  | .zero => zeroN
  | .succ t => succN (number xs t)
  | .add a b => addN (number xs a) (number xs b)
  | .mul a b => mulN (number xs a) (number xs b)

def applyAt (xs : Env g) (w : Tm) (p : E g) (wire : W g) : E g :=
  match w with
  | .num t => app p (number xs t)
  | .setVar _ _ => inst p wire

/-- Stability at R, a negation, an arrow with stable codomain and a
    universal with stable body. No general double-negation eliminator. -/
def sR : E g := lam (fun h => app h ident)
def sNeg : E g := lam fun h => lam fun x => app h (lam fun u => app u x)
def sArrow (s : E g) : E g := lam fun h => lam fun a =>
  app s (lam fun k => app h (lam fun f => app k (app f a)))
def sAll (s : SortTy) (b : E g) : E g :=
  lam fun h => absAt s fun a => app b
    (lam fun k => app h (lam fun f => app k (atNew s f a)))

def sEq : SortTy → E g
  | .nat => sNeg
  | .set t => sAll t sNeg
def sMem : SortTy → E g
  | .nat => sNeg
  | .set t => sAll (.set t) (sArrow sNeg)

def stability : Fm → E g
  | .bot => sR
  | .eq s _ _ => sEq s
  | .mem s _ _ => sMem s
  | .neg _ | .and _ _ | .ex _ _ => sNeg
  | .imp _ b => sArrow (stability b)
  | .or _ _ => sArrow sNeg
  | .all s b => sAll s (stability b)

def project (left : Bool) (stable u : E g) := app stable
  (lam fun k => app u (lam fun a => lam fun b => app k (if left then a else b)))
def dir (s : SortTy) (left : Bool) (u : E g) :=
  project left (sArrow (sMem s)) u

/-- At a set sort, equality is the source biconditional over all points.
    Numeric symmetry and transitivity need no congruence search. -/
def reflAt : SortTy → E g
  | .nat => eta outside
  | .set t => absAt t fun _ => both ident ident

def symmetry (s : SortTy) (u : E g) : E g :=
  match s with
  | .nat => lam fun k => app u (lam fun e => app k e)
  | .set t => share u fun e =>
    absAt t fun x => share (atNew t e x) fun b =>
      both (dir t false b) (dir t true b)

def trans (s : SortTy) (p q : E g) : E g :=
  match s with
  | .nat => lam fun k => app p (lam fun e => app q (lam fun _ => app k e))
  | .set t => share p fun e => share q fun f =>
    absAt t fun x => share (atNew t e x) fun b => share (atNew t f x) fun c =>
      both (lam fun a => app (dir t true c) (app (dir t true b) a))
           (lam fun a => app (dir t false b) (app (dir t false c) a))

end Aperture.Graded.PrimitiveDescent.Source
