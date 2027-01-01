import GradedClocks.ClosedOpening.Scope

/-! Closed-interface restriction: Interfaces. -/


set_option autoImplicit false
namespace Aperture.Graded.Port
open Aperture.Graded.Raw
variable {i j k n m d r p z : Nat}

/-- A class of interfaces, with a first-order class of stored folds.
The two universal forms have identical runtime erasure. -/
inductive Form where
  | out
  | slot (i : Nat)
  | arr (u v : Form)
  | closed (body : Form)
  | fold (body : Form)
  deriving Repr, DecidableEq

namespace Form
variable {a b : Form}

def plain : Form → Bool
  | .out | .slot _ => true
  | .arr a b => plain a && plain b
  | _ => false

def flat : Form → Bool
  | .fold _ => true
  | _ => false

def fits : Nat → Form → Bool
  | _, .out => true
  | n, .slot i => decide (i < n)
  | n, .arr a b => fits n a && fits n b
  | _, .closed a => fits 1 a
  | _, .fold a => fits 1 a && plain a

def level : Form → Nat
  | .arr a b => max a.level b.level
  | .closed a => a.level + 1
  | _ => 0

def view : Form → Tier.Ty
  | .out => .ground
  | .slot i => .var i
  | .arr a b => .arr a.view b.view
  | .closed a | .fold a => .all 0 a.view

def raise : Form → Form
  | .out => .out
  | .slot i => .slot (i+1)
  | .arr a b => .arr a.raise b.raise
  | .closed a => .closed a
  | .fold a => .fold a

def plug (b : Form) : Form → Form
  | .slot _ => b
  | .arr f a => .arr (plug b f) (plug b a)
  | a => a

/-- Structural inspection of one universal, including a stored fold. -/
def body : Form → Option Form
  | .closed a | .fold a => some a
  | _ => none

def numeral := fold (.arr (.arr (.slot 0) (.slot 0)) (.arr (.slot 0) (.slot 0)))
def request := arr (.arr numeral .out) .out

theorem support (h : fits n a) : Scope.check n a.view := by
  induction a generalizing n with
  | arr a b f g =>
    simp only [fits,Bool.and_eq_true] at h
    simp [view,Scope.check,f h.1,g h.2]
  | closed a f => exact f (n:=1) h
  | fold a f => exact f (n:=1) (Bool.and_eq_true _ _ |>.mp h).1
  | _ => exact h

theorem simple (h : plain a) : Scope.degree a.view = 0 := by
  induction a with
  | arr a b f g =>
    simp only [plain,Bool.and_eq_true] at h
    simp [view,Scope.degree,f h.1,g h.2]
  | _ => first | rfl | contradiction

theorem height (h : fits n a) :
    a.level ≤ Scope.degree a.view ∧ Scope.degree a.view ≤ a.level + 1 := by
  induction a generalizing n with
  | arr a b f g =>
    simp only [fits,Bool.and_eq_true] at h
    have x := f h.1
    have y := g h.2
    simp only [view,Scope.degree,level]
    omega
  | closed a f =>
    have x := f (n:=1) h
    simp only [view,Scope.degree,level]
    omega
  | fold a f =>
    simp only [fits,Bool.and_eq_true] at h
    simp [view,Scope.degree,level,simple h.2]
  | _ => exact ⟨Nat.le_refl 0,Nat.zero_le _⟩
end Form

#print axioms Form.support
#print axioms Form.height

end Aperture.Graded.Port


set_option autoImplicit false
namespace Aperture.Graded.Port
open Aperture.Graded.Raw
variable {i j k n m d r p z : Nat}

namespace Form
variable {a b : Form}

def heightCode : Form → Nat
  | .out | .slot _ => 0
  | .arr a b => max a.heightCode b.heightCode + 1
  | .closed a | .fold a => a.heightCode + 1

/-- Little-endian prefix words. A slot also carries a radix d+1 age.
The first cell is the low residue. Trailing zeros encode ground. -/
def put (d : Nat) : Form → Nat → Nat
  | .out, x => 5*x
  | .slot i, x => 1 + 5*(i+(d+1)*x)
  | .arr a b, x => 2 + 5*put d a (put d b x)
  | .closed a, x => 3 + 5*put d a x
  | .fold a, x => 4 + 5*put d a x

def get (d : Nat) : Nat → Nat → Form × Nat
  | 0, x => (.out,x)
  | h+1, x =>
    let y := x/5
    match x%5 with
    | 0 => (.out,y)
    | 1 => (.slot (y%(d+1)),y/(d+1))
    | 2 =>
      let (a,z) := get d h y
      let (b,w) := get d h z
      (.arr a b,w)
    | 3 =>
      let (a,z) := get d h y
      (.closed a,z)
    | _ =>
      let (a,z) := get d h y
      (.fold a,z)

theorem size (a : Form) : a.heightCode = Tier.Scan.ht a.view := by
  induction a <;> simp_all [heightCode,view,Tier.Scan.ht]

theorem unpack (a : Form) (h : a.fits n) (u : n ≤ d+1) (s : a.heightCode < k) (x : Nat) :
    get d k (put d a x) = (a,x) := by
  induction a generalizing n k x with
  | out =>
    cases k with
    | zero => omega
    | succ k => simp [put,get]
  | slot i =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [fits,decide_eq_true_eq] at h
      have l : i < d+1 := by omega
      rw [put,get,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0 < 5)]
      simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,Nat.add_mul_div_left,
        Nat.div_eq_of_lt l]
  | arr a b f g =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [fits,Bool.and_eq_true] at h
      rw [heightCode] at s
      simp [put,get,Nat.add_mul_mod_self_left,Nat.add_mul_div_left,
        f h.1 u (show a.heightCode < k by omega),g h.2 u (show b.heightCode < k by omega)]
  | closed a f =>
    cases k with
    | zero => omega
    | succ k =>
      rw [heightCode] at s
      simp [put,get,Nat.add_mul_mod_self_left,Nat.add_mul_div_left,
        f (n:=1) h (Nat.succ_pos _) (show a.heightCode < k by omega)]
  | fold a f =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [fits,Bool.and_eq_true] at h
      rw [heightCode] at s
      simp [put,get,Nat.add_mul_mod_self_left,Nat.add_mul_div_left,
        f h.1 (Nat.succ_pos _) (show a.heightCode < k by omega)]
end Form

#print axioms Form.unpack

end Aperture.Graded.Port


set_option autoImplicit false
namespace Aperture.Graded.Port
open Aperture.Graded.Raw
variable {i j k n m d r p z : Nat}

namespace Form
variable {a b : Form}

theorem allocated (h : fits n a) :
    a.raise.fits (n+1) ∧ a.raise.level = a.level ∧
    a.raise.view = Tier.rename (Tier.bump 0) a.view := by
  induction a with
  | out => exact ⟨rfl,rfl,rfl⟩
  | slot i => exact ⟨by simpa [fits,raise] using h,rfl,rfl⟩
  | arr a b f g =>
    simp only [fits,Bool.and_eq_true] at h
    obtain ⟨r,s,t⟩ := f h.1
    obtain ⟨u,v,w⟩ := g h.2
    simp [raise,fits,view,Tier.rename,level,r,s,t,u,v,w]
  | closed a =>
    exact ⟨h,rfl,(Scope.boundEq (n:=0) (a:=view (.closed a)) (support (n:=0) h)
      (fun _ l => False.elim (Nat.not_lt_zero _ l))).symm⟩
  | fold a =>
    exact ⟨h,rfl,(Scope.boundEq (n:=0) (a:=view (.fold a)) (support (n:=0) h)
      (fun _ l => False.elim (Nat.not_lt_zero _ l))).symm⟩

theorem filled (h : fits 1 a) (k : fits n b) :
    (plug b a).fits n ∧ (plug b a).level ≤ max a.level b.level ∧
    (plug b a).view = Tier.inst 0 0 b.view a.view := by
  induction a with
  | out => exact ⟨rfl,Nat.zero_le _,rfl⟩
  | slot i =>
    simp only [fits,decide_eq_true_eq] at h
    obtain rfl : i = 0 := by omega
    exact ⟨k,Nat.le_max_right ..,rfl⟩
  | arr a c f g =>
    simp only [fits,Bool.and_eq_true] at h
    obtain ⟨r,s,t⟩ := f h.1
    obtain ⟨u,v,w⟩ := g h.2
    rw [plug,fits,level,level,view,view,Live.instArr,t,w]
    exact ⟨by rw [r,u]; rfl,by omega,rfl⟩
  | closed c =>
    exact ⟨h,Nat.le_max_left ..,(Scope.underSeal
      (support (n:=0) (a:=closed c) h) (Nat.le_refl _) b.view).symm⟩
  | fold c =>
    exact ⟨h,Nat.le_max_left ..,(Scope.underSeal
      (support (n:=0) (a:=fold c) h) (Nat.le_refl _) b.view).symm⟩

def wire (a : Form) : Wire 0 :=
  Tier.Factor.cut (Tier.Factor.mark 0 0 a.view) (Tier.Factor.markColor ..)

theorem allowedWire (h : fits 1 a) :
    Scope.shielded (Tier.Factor.mark 0 0 a.view) :=
  Scope.covered (support h) 0

end Form
#print axioms Form.allocated
#print axioms Form.filled
#print axioms Form.allowedWire

end Aperture.Graded.Port


set_option autoImplicit false
namespace Aperture.Graded.Port
open Aperture.Graded.Raw
variable {i j k n m d r p z : Nat}

namespace Form
def blankTree : Form → Wire 0
  | .slot _ | .out => .blank
  | .arr a b => .arr a.blankTree b.blankTree
  | .closed a | .fold a => .pair a.blankTree

def stencil (i : Nat) (a : Form) : Wire 0 :=
  Tier.Factor.cut (Tier.Factor.mark 0 i a.view) (Tier.Factor.markColor ..)

/-- Past a closed boundary the remaining tree is determined by
the body alone, including all arrow and pair nodes. -/
theorem silent {a : Form} (h : a.fits n) (r : n ≤ i) :
    a.stencil i = a.blankTree := by
  induction a generalizing n i with
  | out => rfl
  | slot k =>
    simp only [fits,decide_eq_true_eq] at h
    simp [stencil,Tier.Factor.mark,view,show i ≠ k by omega,Tier.Factor.cut,blankTree]
  | arr a b f g =>
    simp only [fits,Bool.and_eq_true] at h
    change Wire.arr (a.stencil i) (b.stencil i) = _
    rw [f h.1 r,g h.2 r]; rfl
  | closed a f => exact congrArg Wire.pair (f (n:=1) h (Nat.succ_pos i))
  | fold a f =>
    simp only [fits,Bool.and_eq_true] at h
    exact congrArg Wire.pair (f h.1 (Nat.succ_pos i))

theorem folded {a : Form} (h : a.fits 1) (i : Nat) :
    (fold a).stencil i = .pair a.blankTree :=
  congrArg Wire.pair (silent h (Nat.succ_pos i))

theorem shapeExact (a : Form) (i : Nat) : (a.stencil i).height = a.heightCode := by
  induction a generalizing i with
  | out => rfl
  | slot k =>
    by_cases h : i = k <;>
      simp [stencil,Tier.Factor.mark,view,Tier.Factor.cut,Wire.height,heightCode,h]
  | arr a b f g =>
    change max (a.stencil i).height (b.stencil i).height + 1 = _
    rw [f,g]; rfl
  | closed a f | fold a f =>
    change (a.stencil (i+1)).height + 1 = _
    rw [f]; rfl

theorem fitsWire {a : Form} (h : a.heightCode ≤ d) : a.wire.height ≤ d := by
  change (a.stencil 0).height ≤ d
  rwa [shapeExact]

end Form
#print axioms Form.silent
#print axioms Form.shapeExact

end Aperture.Graded.Port


set_option autoImplicit false
namespace Aperture.Graded.Port
open Aperture.Graded.Raw
variable {i j k n m d r p z : Nat}

namespace Form

def check (n d z : Nat) (a : Form) : Bool :=
  a.fits z && decide (a.level ≤ n) && decide (a.heightCode ≤ d)

theorem checked {a : Form} : a.check n d z ↔
    a.fits z ∧ a.level ≤ n ∧ a.heightCode ≤ d := by simp [check,and_assoc]

theorem relax {a : Form} (e : n ≤ m) (s : a.check n d z) : a.check m d z := by
  obtain ⟨f,l,h⟩ := checked.mp s
  exact checked.mpr ⟨f,Nat.le_trans l e,h⟩
end Form

inductive Entry where
  | dead
  | port
  | val (a : Form)
  deriving Repr, DecidableEq

namespace Entry
def raise : Entry → Entry
  | .val a => .val a.raise
  | e => e

/-- No physical slot moves or disappears. -/
def freeze : Entry → Entry
  | .val (.fold a) => .val (.fold a)
  | _ => .dead

def offers (a : Form) : Entry → Bool
  | .dead => false
  | .port => decide (a = .out ∨ a = .request)
  | .val b => decide (a = b)

def check (n d z : Nat) (base : Bool) : Entry → Bool
  | .dead => true
  | .port => !base
  | .val a => a.check n d z && (!base || a.plain || a.flat)
end Entry

structure Plan where
  fuel : Nat
  depth : Nat
  goal : Form
  pool : List Entry
  base : Bool
  deriving Repr, DecidableEq

namespace Plan
variable (q : Plan)

def initial (p : Nat) : Plan := ⟨p,0,.out,[.port],false⟩

def valid (n d : Nat) : Bool :=
  decide (q.fuel ≤ d) && decide (q.depth ≤ d) && decide (q.pool.length ≤ d+1) &&
  q.goal.check n d q.depth && (!q.base || q.goal.plain || q.goal.flat) &&
  q.pool.all (Entry.check n d q.depth q.base)

def has (i : Nat) : Bool := (q.pool[i]?).any (Entry.offers q.goal)

/-- Matches Raw.select also on artificial inputs with a shorter pool. -/
def permits (l j : Nat) : Bool :=
  (List.range q.pool.length).any fun i => q.has i && decide (min i (l-1) = j)

theorem permitsAt (h : q.has i) (l : Nat) : q.permits l (min i (l-1)) := by
  have hi : i < q.pool.length := by
    apply Classical.byContradiction
    intro e
    simp [has,List.getElem?_eq_none (Nat.le_of_not_gt e)] at h
  exact List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,by simp [h]⟩

theorem matching : q.permits q.pool.length j ↔ q.has j := by
  constructor
  · intro h
    obtain ⟨i,hi,e⟩ := List.any_eq_true.mp h
    have := List.mem_range.mp hi
    simp [Nat.min_eq_left (show i ≤ q.pool.length-1 by omega)] at e
    exact e.2 ▸ e.1
  · intro h
    have hj : j < q.pool.length := by
      apply Classical.byContradiction
      intro e
      simp [has,List.getElem?_eq_none (Nat.le_of_not_gt e)] at h
    simpa [Nat.min_eq_left (show j ≤ q.pool.length-1 by omega)] using q.permitsAt h q.pool.length

def child (a : Form) : Plan := { q with fuel := q.fuel-1, goal := a }

def lambda (a b : Form) : Plan := { q.child b with pool := .val a :: q.pool }

def enter (a : Form) : Plan :=
  ⟨q.fuel-1,q.depth+1,a,q.pool.map Entry.raise,false⟩

def store (a : Form) : Plan :=
  ⟨q.fuel-1,q.depth+1,a,q.pool.map Entry.freeze,true⟩

end Plan
#print axioms Plan.matching

end Aperture.Graded.Port
