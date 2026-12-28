import GradedClocks.Internal.ApertureTierDirect
import GradedClocks.Internal.ApertureTierOracle
import ArithmeticCalculus.Embedding

/-! Guarded positive types for the stock finite-sort language. A set of
elements of sort s has grade s.level. A number is a runtime value, not a
type argument. Only set binders use a separate type name space. -/
namespace Aperture.Tier.Source
open Z3Source

abbrev N := Ty.ground
abbrev fn := Ty.arr
abbrev jt (a : Ty) := fn (fn a N) N
abbrev andT (a b : Ty) := fn (fn a (fn b N)) N
abbrev disT (a b : Ty) := fn (fn a N) (fn (fn b N) N)
abbrev biT (a b : Ty) := andT (fn a b) (fn b a)
abbrev sty (a : Ty) := fn (jt a) a
abbrev point (j f i : Nat) := Ty.app j f (Alias.long j i)

structure Signature where
  stable : Nat → Ty
  guard : Nat → Ty
  eq : Nat → Nat → Ty

def Signature.bind (s : Signature) (j : Nat) (a : Ty) : Ty :=
  .all j (fn (s.stable 0) (fn (s.guard 0) a))

def sig : Nat → Signature
  | 0 => {
    stable i := fn N (sty (.var i))
    guard i := fn N (fn N (fn (jt N) (biT (.var i) (.var i))))
    eq i l := fn N (biT (.var i) (.var l)) }
  | j+1 =>
    let h := sig j
    { stable i := h.bind j (sty (point j i 0))
      guard i := h.bind j (h.bind j
        (fn (h.eq 1 0) (biT (point j i 1) (point j i 0))))
      eq i l := h.bind j (biT (point j i 0) (point j l 0)) }

abbrev stT (j : Nat) := (sig j).stable
abbrev gdT (j : Nat) := (sig j).guard
abbrev eqT (j : Nat) := (sig j).eq
abbrev allT (j : Nat) := (sig j).bind j
abbrev methods (j i : Nat) (a : Ty) := fn (stT j i) (fn (gdT j i) a)

def universalT : SortTy → Ty → Ty
  | .nat, a => fn N a
  | .set s, a => allT s.level a

def existentialT (s : SortTy) (a : Ty) := fn (universalT s (fn a N)) N

def eqTy : SortTy → Tm → Tm → Ty
  | .nat, .num _, .num _ => jt N
  | .set t, .setVar u i, .setVar v l => if u = t ∧ v = t then eqT t.level i l else N
  | _, _, _ => N

def memTy : SortTy → Tm → Tm → Ty
  | .nat, .num _, .setVar v i => if v = .nat then .var i else N
  | .set t, .setVar u i, .setVar v f => if u = t ∧ v = .set t then point t.level f i else N
  | _, _, _ => N

def ty : Fm → Ty
  | .bot => N
  | .eq s x y => eqTy s x y
  | .mem s x y => memTy s x y
  | .neg a => fn (ty a) N
  | .imp a b => fn (ty a) (ty b)
  | .and a b => andT (ty a) (ty b)
  | .or a b => disT (ty a) (ty b)
  | .all s a => universalT s (ty a)
  | .ex s a => existentialT s (ty a)

open Pure.Oracle Descent
open Aperture.Pure (extend)

abbrev PRel := Data → Prop
def Comp (g : Stream) (R : PRel) (j : Job) := ∃ x, Run g j x ∧ R x
def Arr (g : Stream) (A B : PRel) : PRel := fun f => ∀ x, A x → Comp g B (.invoke f x)
def All (g : Stream) (P : Nat → PRel) : PRel := fun h => ∀ i, Comp g (P i) (.invoke h (.num i))

def Domain : Nat → Type
  | 0 => Nat
  | j+1 => Domain j → PRel

abbrev Family (j : Nat) := Domain j → PRel

structure Assignment where
  nums : Nat → Nat
  sets : (j : Nat) → Nat → Family j

def Assignment.num (v : Assignment) (n : Nat) := {v with nums := extend n v.nums}
def Assignment.set (v : Assignment) (j : Nat) (X : Family j) : Assignment :=
  {v with sets := fun k => if h : j = k then extend (h ▸ X) (v.sets k) else v.sets k}

def num (v : Nat → Nat) : NumTm → Nat
  | .zero => 0
  | .var i => v i
  | .succ t => num v t + 1
  | .add t u => num v t + num v u
  | .mul t u => num v t * num v u

structure Methods (j : Nat) where
  stable : Family j → PRel
  guard : Family j → PRel
  eq : Family j → Family j → PRel

variable (g : Stream) (R : PRel)

def J (A : PRel) := Arr g (Arr g A R) R
def Atom (i l : Nat) := J g R (fun x => x = .num 0 ∧ i = l)
def Both (A B : PRel) := Arr g (Arr g A (Arr g B R)) R
def EitherP (A B : PRel) := Arr g (Arr g A R) (Arr g (Arr g B R) R)
def Bi (A B : PRel) := Both g R (Arr g A B) (Arr g B A)
def Stab (A : PRel) := Arr g (J g R A) A

def Methods.every {j} (s : Methods j) (P : Family j → PRel) : PRel :=
  fun f => ∀ X, Arr g (s.stable X) (Arr g (s.guard X) (P X)) f

def model : (j : Nat) → Methods j
  | 0 => {
    stable X := All g fun i => Stab g R (X i)
    guard X := All g fun i => All g fun l => Arr g (Atom g R i l) (Bi g R (X i) (X l))
    eq X Y := All g fun i => Bi g R (X i) (Y i) }
  | j+1 =>
    let h := model j
    { stable F := h.every g fun X => Stab g R (F X)
      guard F := h.every g fun X => h.every g fun Y =>
        Arr g (h.eq X Y) (Bi g R (F X) (F Y))
      eq F G := h.every g fun X => Bi g R (F X) (G X) }

abbrev St (j : Nat) := (model g R j).stable
abbrev Gd (j : Nat) := (model g R j).guard
abbrev EqSet (j : Nat) := (model g R j).eq
abbrev Every (j : Nat) := Methods.every g (model g R j)

def universal (v : Assignment) : SortTy → (Assignment → PRel) → PRel
  | .nat, P => All g fun i => P (v.num i)
  | .set t, P => Every g R t.level fun X => P (v.set t.level X)

def existential (v : Assignment) (s : SortTy) (P : Assignment → PRel) :=
  Arr g (universal g R v s (fun w => Arr g (P w) R)) R

def eqSem (v : Assignment) : SortTy → Tm → Tm → PRel
  | .nat, .num x, .num y => Atom g R (num v.nums x) (num v.nums y)
  | .set t, .setVar x i, .setVar y l =>
      if x = t ∧ y = t then EqSet g R t.level (v.sets t.level i) (v.sets t.level l) else R
  | _, _, _ => R

def memSem (v : Assignment) : SortTy → Tm → Tm → PRel
  | .nat, .num n, .setVar x i => if x = .nat then v.sets 0 i (num v.nums n) else R
  | .set t, .setVar x i, .setVar y f =>
      if x = t ∧ y = .set t then v.sets (t.level+1) f (v.sets t.level i) else R
  | _, _, _ => R

def sem : Fm → Assignment → PRel
  | .bot, _ => R
  | .eq s x y, v => eqSem g R v s x y
  | .mem s x y, v => memSem R v s x y
  | .neg a, v => Arr g (sem a v) R
  | .imp a b, v => Arr g (sem a v) (sem b v)
  | .and a b, v => Both g R (sem a v) (sem b v)
  | .or a b, v => EitherP g R (sem a v) (sem b v)
  | .all s a, v => universal g R v s (sem a)
  | .ex s a, v => existential g R v s (sem a)

end Aperture.Tier.Source
