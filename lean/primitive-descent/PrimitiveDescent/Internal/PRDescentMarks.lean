import PrimitiveDescent.Internal.PRDescentPins
import ArithmeticCalculus.Embedding

/-! A direct compiler's *printed marks*, with one local variable marked.
    Proper type applications never need higher-order substitution here:
    checked set terms are variables. An occurrence of M(F,X) at positive
    grade is ∀Y. Eq(X,Y) → ¬¬(F@Y), abstracting the argument separately.
    Consequently every positive tag in a formula uses a *local* binder. -/
namespace Aperture.Graded.PrimitiveDescent.Source
open Z3Source
abbrev W := Raw.Wire
variable {g : Nat}

def hit (g : Nat) (s : SortTy) : W g :=
  .hit ⟨min (s.level - 1) g,by omega⟩

theorem hitExact {s : SortTy} (l : s.level < g+2) :
    Raw.decide (gMax := g) ⟨0,hit g s,by simp [hit,Raw.Wire.height]⟩ =
      .hit (s.level-1) := by
  simp [Raw.decide,hit,show s.level-1 ≤ g from by omega]

def neg (w : W g) : W g := .arr w .blank
def j (w : W g) : W g := neg (neg w)
def conj (u v : W g) : W g := neg (.arr u (neg v))
def disj (u v : W g) : W g := .arr (neg u) (.arr (neg v) .blank)
def iffW (u v : W g) : W g := conj (.arr u v) (.arr v u)
def allW (s : SortTy) (u : W g) : W g :=
  match s with
  | .nat => .arr .blank u
  | .set _ => .pair u

/-- The first argument of member is the *point*, the second is the set.
    The mark for the point is used only via equality with the fresh Y. -/
def member : SortTy → W g → W g → W g
  | .nat, _, y => j y
  | .set s, x, y =>
    .pair (.arr (allW s (iffW (member s .blank x) (member s .blank .blank))) (j y))

def eqW : SortTy → W g → W g → W g
  | .nat, _, _ => .blank
  | .set s, x, y => allW s (iffW (member s .blank x) (member s .blank y))

def chosen (s : SortTy) (i : Nat) : Tm → Bool
  | .num _ => false
  | .setVar t k => s == .set t && i == k

def occ (g : Nat) (s : SortTy) (i : Nat) (t : Tm) : W g :=
  if chosen s i t then hit g s else .blank

/-- The source uses a separate de Bruijn index per static sort. -/
def mark (g : Nat) (s : SortTy) : Nat → Fm → W g
  | _,.bot => .blank
  | i,.eq t a b => eqW t (occ g s i a) (occ g s i b)
  | i,.mem t a b => member t (occ g s i a) (occ g s i b)
  | i,.neg a => neg (mark g s i a)
  | i,.imp a b => .arr (mark g s i a) (mark g s i b)
  | i,.and a b => conj (mark g s i a) (mark g s i b)
  | i,.or a b => disj (mark g s i a) (mark g s i b)
  | i,.all t a => allW t (mark g s (under s t i) a)
  | i,.ex t a => neg (allW t (neg (mark g s (under s t i) a)))

/-- Wire for a fresh predicate P in the numeral type
    ∀P. (Πj. P(j)→P(Sj))→P(0)→P(i). -/
def natW (g : Nat) : W g :=
  let a := hit g .real
  .arr (.arr a a) (.arr a a)

/-- Wire for ∀P. (A→B→P(0))→P(0). -/
def productW (g : Nat) : W g :=
  let a := hit g .real
  .arr (.arr .blank (.arr .blank a)) a

/-- Eliminating equality of sets at a point of *set* sort s. -/
def atPoint (g : Nat) (s : SortTy) : W g :=
  let m := member s (hit g s) .blank
  iffW m m

/-- Opening the *specialized* comprehension (after the operator
    is replaced by its formula, the body is mobile). -/
def unboxW (g : Nat) (s : SortTy) (a : Fm) : W g :=
  .arr (eqW s .blank (hit g s)) (j (mark g s 0 a))

end Aperture.Graded.PrimitiveDescent.Source
