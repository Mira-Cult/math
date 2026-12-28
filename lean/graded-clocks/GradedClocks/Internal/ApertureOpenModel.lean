import GradedClocks.Internal.ApertureOpenEigen

/-! The open interpretation at the three source sorts. A real has a
numeric-indexed stabilizer and equality guard. A class has an abstract
real-indexed stabilizer and a guard respecting witnessed extensional
equivalence of its arguments. Neither guard tests equality. -/
namespace Aperture.Bridge.OpenLK.Model
open Pure.Oracle Descent
open Aperture.Pure (extend bump)
open Syntax (Proper)
open Arith (N)
open Counter (Comp Arr)
open Positive (fn jt andT exT stT gdT realT X0 PRel Real Reals J Atom Both All Ex St Gd Every)
open Aperture.Bridge.Stable (Family Cl clTy)
open Z3Source

abbrev BiT (a b : Proper) := andT (fn a b) (fn b a)
abbrev E1T (a b : Proper) := fn N (BiT a b)
abbrev E2T (F G : Nat) := realT (BiT (.app F X0) (.app G X0))
abbrev guardT (F : Nat) := realT (realT (fn (E1T (.var 1) X0)
  (BiT (.app F (.var 1)) (.app F X0))))
abbrev classT (a : Proper) := Proper.all true (fn (clTy 0) (fn (guardT 0) a))

abbrev Bi (g : Stream) (R P Q : PRel) := Both g R (Arr g P Q) (Arr g Q P)
abbrev E1 (g : Stream) (R : PRel) (X Y : Real) := All g fun i => Bi g R (X i) (Y i)
abbrev E2 (g : Stream) (R : PRel) (C D : Family) := Every g R fun X => Bi g R (C X) (D X)
abbrev G2 (g : Stream) (R : PRel) (C : Family) :=
  Every g R fun X => Every g R fun Y => Arr g (E1 g R X Y) (Bi g R (C X) (C Y))
def EveryC (g : Stream) (R : PRel) (P : Family → PRel) : PRel :=
  fun f => ∀ C, Arr g (Cl g R C) (Arr g (G2 g R C) (P C)) f

structure Assignment where
  nums : Formula.Val
  reals : Reals
  classes : Nat → Family

def Assignment.num (v : Assignment) (i : Nat) := {v with nums := Formula.push i v.nums}
def Assignment.real (v : Assignment) (X : Real) := {v with reals := Formula.push X v.reals}
def Assignment.cls (v : Assignment) (C : Family) := {v with classes := Formula.push C v.classes}

def eqTy : SortTy → Tm → Tm → Proper
  | .nat, .num _, .num _ => jt N
  | .real, .setVar .nat i, .setVar .nat j => E1T (.var i) (.var j)
  | .cls, .setVar .real i, .setVar .real j => E2T i j
  | _, _, _ => N

def memTy : SortTy → Tm → Tm → Proper
  | .nat, .num _, .setVar .nat i => .var i
  | .real, .setVar .nat i, .setVar .real j => .app j (.var i)
  | _, _, _ => N

def eqSem (v : Assignment) (g : Stream) (R : PRel) : SortTy → Tm → Tm → PRel
  | .nat, .num t, .num u => Atom g R (Formula.num v.nums t) (Formula.num v.nums u)
  | .real, .setVar .nat i, .setVar .nat j => E1 g R (v.reals i) (v.reals j)
  | .cls, .setVar .real i, .setVar .real j => E2 g R (v.classes i) (v.classes j)
  | _, _, _ => R

def memSem (v : Assignment) : SortTy → Tm → Tm → PRel → PRel
  | .nat, .num t, .setVar .nat i, _ => v.reals i (Formula.num v.nums t)
  | .real, .setVar .nat i, .setVar .real j, _ => v.classes j (v.reals i)
  | _, _, _, R => R

def universalT : SortTy → Proper → Proper
  | .nat, a => fn N a
  | .real, a => realT a
  | .cls, a => classT a
  | _, _ => N

def existentialT : SortTy → Proper → Proper
  | .nat, a => exT a
  | .real, a => fn (realT (fn a N)) N
  | .cls, a => fn (classT (fn a N)) N
  | _, _ => N

def universal (g : Stream) (R : PRel) (v : Assignment) : SortTy → (Assignment → PRel) → PRel
  | .nat, P => All g (fun i => P (v.num i))
  | .real, P => Every g R (fun X => P (v.real X))
  | .cls, P => EveryC g R (fun C => P (v.cls C))
  | _, _ => R

def existential (g : Stream) (R : PRel) (v : Assignment) : SortTy → (Assignment → PRel) → PRel
  | .nat, P => Ex g R (fun i => P (v.num i))
  | .real, P => Arr g (Every g R (fun X => Arr g (P (v.real X)) R)) R
  | .cls, P => Arr g (EveryC g R (fun C => Arr g (P (v.cls C)) R)) R
  | _, _ => R

def ty : Fm → Proper
  | .bot => N
  | .eq s x y => eqTy s x y
  | .mem s x y => memTy s x y
  | .neg a => fn (ty a) N
  | .imp a b => fn (ty a) (ty b)
  | .and a b => andT (ty a) (ty b)
  | .or a b => disT (ty a) (ty b)
  | .all s a => universalT s (ty a)
  | .ex s a => existentialT s (ty a)

def sem (g : Stream) (R : PRel) : Fm → Assignment → PRel
  | .bot, _ => R
  | .eq s x y, v => eqSem v g R s x y
  | .mem s x y, v => memSem v s x y R
  | .neg a, v => Arr g (sem g R a v) R
  | .imp a b, v => Arr g (sem g R a v) (sem g R b v)
  | .and a b, v => Both g R (sem g R a v) (sem g R b v)
  | .or a b, v => EitherP g R (sem g R a v) (sem g R b v)
  | .all s a, v => universal g R v s (sem g R a)
  | .ex s a, v => existential g R v s (sem g R a)

def rows : Nat → (Nat → Proper) → (Nat → Proper) → List Proper
  | 0, _, _ => []
  | n+1, a, b => a 0 :: b 0 :: rows n (a ∘ Nat.succ) (b ∘ Nat.succ)

def home (c : Ctx) := List.replicate (c.depth .nat) N ++
  (rows (c.depth .real) (fun i => stT (.var i)) (fun i => gdT (.var i)) ++
   rows (c.depth .cls) clTy guardT)

def realSlot (c : Ctx) (i : Nat) := c.depth .nat + 2*i
def classSlot (c : Ctx) (i : Nat) := c.depth .nat + (2*c.depth .real + 2*i)

def available (c : Ctx) (v : Assignment) (g : Stream) (R : PRel) (ρ : Pure.Oracle.Env) :=
  (∀ i, i < c.depth .nat → ρ i = .num (v.nums i)) ∧
  (∀ i, i < c.depth .real →
    St g R (v.reals i) (ρ (realSlot c i)) ∧ Gd g R (v.reals i) (ρ (realSlot c i + 1))) ∧
  (∀ i, i < c.depth .cls →
    Cl g R (v.classes i) (ρ (classSlot c i)) ∧ G2 g R (v.classes i) (ρ (classSlot c i + 1)))

def lang (c : Ctx) : Language where
  World := Assignment
  home := home c
  available := available c
  inner := ty
  atom v g R a := sem g R a v

@[simp] theorem viewTy (c : Ctx) (a : Fm) : (lang c).ty a = ty a := by
  induction a <;> simp_all [Language.ty] <;> rfl

@[simp] theorem viewSem (c : Ctx) (v : Assignment) (g R) (a : Fm) :
    (lang c).sem v g R a = sem g R a v := by
  induction a <;> simp_all [Language.sem] <;> rfl


@[simp] theorem rowsLen (n) (a b : Nat → Proper) : (rows n a b).length = 2*n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [rows,List.length_cons,ih,Nat.mul_succ]

theorem rowsCells (n) (a b : Nat → Proper) (i) (hi : i < n) :
    (rows n a b)[2*i]? = some (a i) ∧ (rows n a b)[2*i+1]? = some (b i) := by
  induction n generalizing a b i with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    cases i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i =>
      rw [Nat.mul_succ]
      exact ih (a ∘ Nat.succ) (b ∘ Nat.succ) i (Nat.lt_of_succ_lt_succ hi)

theorem skipPart {x y : List Proper} {n : Nat} (h : x.length = n) (i : Nat) :
    (x ++ y)[n+i]? = y[i]? := by
  subst n
  rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

theorem numCell (c : Ctx) (i : Nat) (h : i < c.depth .nat) : (home c)[i]? = some N := by
  unfold home
  rw [List.getElem?_append_left (by simpa only [List.length_replicate])]
  exact List.getElem?_replicate_of_lt h

theorem realCells (c : Ctx) (i : Nat) (h : i < c.depth .real) :
    (home c)[realSlot c i]? = some (stT (.var i)) ∧
    (home c)[realSlot c i+1]? = some (gdT (.var i)) := by
  unfold home realSlot
  rw [Nat.add_assoc,skipPart List.length_replicate,skipPart List.length_replicate,
    List.getElem?_append_left (by rw [rowsLen]; omega),
    List.getElem?_append_left (by rw [rowsLen]; omega)]
  exact rowsCells _ _ _ i h

theorem classCells (c : Ctx) (i : Nat) (h : i < c.depth .cls) :
    (home c)[classSlot c i]? = some (clTy i) ∧
    (home c)[classSlot c i+1]? = some (guardT i) := by
  unfold home classSlot
  rw [Nat.add_assoc,skipPart List.length_replicate,skipPart List.length_replicate,
    Nat.add_assoc,skipPart (rowsLen _ _ _),skipPart (rowsLen _ _ _)]
  exact rowsCells _ _ _ i h

end Aperture.Bridge.OpenLK.Model
