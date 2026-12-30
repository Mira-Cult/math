import PrimitiveDescent.Internal.PRDescentExpr

/-! Formula congruence and the six families of axiomatic leaves.
    The compiler emits no operation deciding syntactic set equality. -/
namespace Aperture.Graded.PrimitiveDescent.Source
open Z3Source
variable {g : Nat}

/-- Simultaneous forward/reverse transport. s is a *set* sort.
    e : X=Y and r : Y=X are ordinary variables. Every producer is
    let-bound before entering a type binder; this prevents replay in
    an inlined argument from being retargeted at the wrong binder. -/
def congrSet (s : SortTy) : Fm → Nat → Env g → E g → E g → E g → E g
  | .bot, _, _, _, _, u => u
  | .eq _ a b, i, _, e, r, u =>
    let v := if chosen s i a then trans s r u else u
    if chosen s i b then trans s v e else v
  | .mem t a b, i, ns, e, _, u =>
    if chosen s i b then app (dir t true (applyAt ns a e (atPoint g t))) u
    else if chosen s i a then share u fun m =>
      poly (lam fun h => app (newest m) (trans s e h))
    else u
  | .neg a, i, ns, e, r, u => lam fun x => app u (congrSet s a i ns r e x)
  | .imp a b, i, ns, e, r, u =>
    lam fun x => congrSet s b i ns e r (app u (congrSet s a i ns r e x))
  | .and a b, i, ns, e, r, u =>
    lam fun k => app u (lam fun x => lam fun y =>
      twice k (congrSet s a i ns e r x) (congrSet s b i ns e r y))
  | .or a b, i, ns, e, r, u =>
    lam fun f => lam fun h => twice u
      (lam fun x => app f (congrSet s a i ns e r x))
      (lam fun y => app h (congrSet s b i ns e r y))
  | .all t a, i, ns, e, r, u =>
    share u fun v => absAt t fun n =>
      congrSet s a (under s t i) (extend t n ns) e r (atNew t v n)
  | .ex t a, i, ns, e, r, u => lam fun h =>
    app u (absAt t fun n => lam fun x =>
      app (atNew t h n) (congrSet s a (under s t i) (extend t n ns) e r x))

/-- When s=Nat the erased map is just a use of the equality token.
    In the unequal specialization there can be no such token. -/
def substAt (s : SortTy) (a : Fm) (ns : Env g) (h u : E g) : E g :=
  match s with
  | .nat => app (stability a) (lam fun k => app h (lam fun _ => app k u))
  | .set _ => share h fun e => share (symmetry s e) fun r => congrSet s a 0 ns e r u

/-- For positive comprehension, after specializing the outer operator
    at A the membership box is ∀Y. (X=Y) → J A(Y). This is a mobile
    body. Unlike the unrestricted box, it can be opened by a seal. -/
def spec (s : SortTy) (a : Fm) (ns : Env g) : E g :=
  match s with
  | .nat => lam fun _ => both (stability a) (lam eta)
  | .set _ => poly (both
      (lam fun m => app (stability a) (app (inst m (unboxW g s a)) (reflAt s)))
      (lam fun x => poly (lam fun e => eta (substAt s a ns e x))))

def compre (s : SortTy) (a : Fm) (ns : Env g) : E g :=
  lam fun h => app (inst h (neg (mark g (.set s) 0 (specFormula s a)))) (spec s a ns)

def ext (s : SortTy) : E g := absAt (.set s) fun _ => absAt (.set s) fun _ => ident

/-- The type arguments D(i)=N(i)×A(i) and D(S i), A(i) disappear.
    Only the wires for the quantified type variables remain. -/
def packet (m x : E g) : E g := share m fun a => share x fun b => poly (both a b)

def inductionTerm : E g :=
  lam fun a => lam fun b => lam fun n =>
    let step := lam fun q => app (inst q (productW g))
      (lam fun v => lam fun x => packet (succN v) (twice b v x))
    let iterated := twice (inst n (natW g)) step (packet zeroN a)
    app (inst iterated (productW g)) (lam fun _ => ident)

def arithmetic : PAAxiom → E g
  | .succNeZero => lam fun _ => lam fun h => app h ident
  | .succInj => lam fun _ => lam fun _ => lam fun h =>
    lam fun k => app h (lam fun e => app k e)
  | .addZero | .mulZero => lam fun _ => eta outside
  | .addSucc | .mulSucc => lam fun _ => lam fun _ => eta outside

end Aperture.Graded.PrimitiveDescent.Source
