
import StockLazyUnifiedRigidQuiet

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler.Reader
open Aperture.Pure (S)
open Aperture.Pure.Oracle (compile pureK bindK seq)
open Aperture.Pure.Online (zero)

inductive Mono where
  | atom
  | arr (domain codomain : Mono)
  deriving DecidableEq

def Mono.depth : Mono → Nat
  | .atom => 0
  | .arr a b => max a.depth b.depth+1

abbrev J := Mono.arr (.arr .atom .atom) (.arr .atom .atom)
abbrev K (C R a : Mono) := Mono.arr a (.arr C R)
abbrev M (C R a : Mono) := Mono.arr C (.arr (K C R a) R)

def val (C R : Mono) : Ty → Mono
  | .arr a b => .arr (val C R a) (M C R (val C R b))
  | _ => J

/-- Exact indexed typing of the bytes of the public lambda-only S fragment. -/
inductive Typed : List Mono → S → Mono → Type where
  | var {G i a} : G[i]? = some a → Typed G (.var i) a
  | lam {G a b m} : Typed (a::G) m b → Typed G (.lam m) (.arr a b)
  | app {G a b f x} : Typed G f (.arr a b) → Typed G x a → Typed G (.app f x) b

def tickFreePure {G : List Mono} {C R a : Mono} :
    Typed G pureK (.arr a (M C R a)) :=
  .lam (.lam (.lam (.app (.app (.var rfl) (.var rfl)) (.var rfl))))

def tickFreeBind {G : List Mono} {C R a b : Mono} :
    Typed G bindK (.arr (M C R a) (.arr (.arr a (M C R b)) (M C R b))) :=
  .lam (.lam (.lam (.lam (.app (.app (.var rfl) (.var rfl))
    (.lam (.lam (.app (.app (.app (.var rfl) (.var rfl)) (.var rfl)) (.var rfl))))))))

def churchZero {G : List Mono} : Typed G zero J :=
  .lam (.lam (.var rfl))

theorem translatedIndex {G : List Ty} {a : Ty} {i : Nat}
    (C R : Mono) (h : G[i]? = some a) : (G.map (val C R))[i]? = some (val C R a) := by
  simp only [List.getElem?_map,h,Option.map_some]

theorem quietLam {e : Pgm} (q : QuietCode (.lam e)) : QuietCode e := by
  cases q; assumption

theorem quietBindLeft {x y : Pgm} (q : QuietCode (.bind x y)) : QuietCode x := by
  cases q; assumption

theorem quietBindRight {x y : Pgm} (q : QuietCode (.bind x y)) : QuietCode y := by
  cases q; assumption

/-- Exact pure Reader typing of the *actual* public E→S compiler
stencil. Quantifier type constructors need not be reflected for this
quiet fragment; all non-arrow type leaves are interpreted at J. -/
def retype {G : List Ty} {e : Pgm} {a : Ty} (C R : Mono)
    (d : HCode G e a) (q : QuietCode e) : Typed (G.map (val C R)) (compile e) (M C R (val C R a)) :=
  match d with
  | .ret h => .app tickFreePure (.var (translatedIndex C R h))
  | .lam d => .app tickFreePure (.lam (retype C R d (quietLam q)))
  | .zero => .app tickFreePure churchZero
  | .call f x => .app (.var (translatedIndex C R f)) (.var (translatedIndex C R x))
  | .bind x y => .app (.app tickFreeBind (retype C R x (quietBindLeft q))) (.lam (retype C R y (quietBindRight q)))
  | .succ _ | .recN _ _ _ => False.elim (by cases q)

def nodes : S → Nat
  | .lam t => nodes t+1
  | .app t u => nodes t+nodes u+1
  | _ => 1

def Typed.maxDepth {G : List Mono} {m : S} {a : Mono} : Typed G m a → Nat
  | .var _ => a.depth
  | .lam p => max a.depth p.maxDepth
  | .app d e => max d.maxDepth e.maxDepth

theorem actualCompilerLength {e : Pgm} (quiet : QuietCode e) :
    nodes (compile e) ≤ 20*syntaxLength e := by
  induction quiet with
  | ret => change 10 ≤ 20; decide
  | zero => decide
  | call => change 3 ≤ 20; decide
  | lam q ih => simp only [compile,nodes,pureK,syntaxLength] at *; omega
  | bind h j ih jh => simp only [compile,seq,bindK,nodes,syntaxLength] at *; omega

def emittedTyped {R : StockTheoryLeafEnvelope.Root} {k : Nat} {hk : 1 < k}
    {F : StockIndexedCutTree.Frame} {p : SCode R k F} {v : Body F}
    (C A : Mono) (owned : Emits hk p v) :
    Typed ((layout F).map (val C A)) (compile v.1) (M C A (val C A .ground)) :=
  retype C A v.2 (quietEmission owned)

#print axioms retype
#print axioms actualCompilerLength
#print axioms emittedTyped
end Aperture.Tier.RigidLazyCompiler.Reader
