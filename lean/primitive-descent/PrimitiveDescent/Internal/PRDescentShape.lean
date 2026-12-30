import PrimitiveDescent.Internal.PRDescentFold

/-! A concrete, syntax-directed Shapes signature. Names are finite
    constructor trees. The arrows / universals are a Lean presentation
    of rule schemes, not inputs to the chain generator. A tag stores the
    name and its argument without interpretation. Reading the payload
    expands only this *one* definition. -/
namespace Aperture.Graded.PrimitiveDescent.Syntax
open Types Z3Source

inductive Recipe where
  | formula (s : SortTy)
  | pair | pairAt (i : Nat) | resultAt (i : Nat)

inductive Name where
  | point (i : Nat)
  | forward (c i : Nat) (base : Name)
  | plus (i : Nat) | times (i : Nat)
  | defined (r : Recipe) (a : Fm) (ns : List Nat) (xs : List (SortTy × Name))

def Name.index : Name → Nat
  | .point i => i
  | _ => 0

inductive V where
  | bot | top
  | tag (c i : Nat) (base arg : Name)
  | arrow (h : Nat) (a b : Nat → V)
  | uni (h : Nat) (b : Name → V)

def height : V → Nat
  | .arrow h _ _ | .uni h _ => h + 1
  | _ => 0

def head (read : Name → Name → V) : V → Head V
  | .bot => .empty
  | .top => .token
  | .tag c i n x => .tagged c i (read n x)
  | .arrow .. => .arrow
  | .uni .. => .universal

def call (d : Nat) : V → V → V → Prop
  | .arrow h a b, x, y => h < d ∧ height x ≤ h ∧ height y ≤ h ∧
      ∃ i, x = a i ∧ y = b i
  | _, _, _ => False

def openAt (d : Nat) : V → V → Prop
  | .uni h b, y => h < d ∧ height y ≤ h ∧ ∃ x, y = b x
  | _, _ => False

def signature (d : Nat) (hd : 0 < d) (read : Name → Name → V) : Shapes d where
  T := V
  head := head read
  depth := fun t => min d (height t)
  bound := fun _ => Nat.min_le_left ..
  call := call d
  openAt := openAt d
  arrow := by
    intro t a b k
    cases t <;> simp_all [call,head]
  universal := by
    intro t b k
    cases t <;> simp_all [openAt,head]
  positiveArrow := by
    intro t e
    cases t <;> simp [head] at e <;> simp [height] <;> omega
  positiveUniversal := by
    intro t e
    cases t <;> simp [head] at e <;> simp [height] <;> omega
  smaller := by
    intro t a b k
    cases t <;> simp only [call] at k <;> try contradiction
    obtain ⟨_,_,_,_⟩ := k
    simp only [height] at *
    omega
  body := by
    intro t b k
    cases t <;> simp only [openAt] at k <;> try contradiction
    obtain ⟨_,_,_⟩ := k
    simp only [height] at *
    omega

/-- Actual written heights at binders are represented by the shape
    at the dummy argument. Any application must also prove that its
    actual children have suitable heights. -/
def arr (a b : V) : V := .arrow (max (height a) (height b)) (fun _ => a) (fun _ => b)
def dep (a b : Nat → V) : V := .arrow (max (height (a 0)) (height (b 0))) a b
def all (b : Name → V) : V := .uni (height (b (.point 0))) b
def notV (a : V) := arr a .bot
def J (a : V) := notV (notV a)
def conj (a b : V) := notV (arr a (notV b))
def disj (a b : V) := arr (notV a) (notV (notV b))
def iffV (a b : V) := conj (arr a b) (arr b a)

def age (z i : Nat) := if z ≤ i then i+1 else i

def lift (z : Nat) : V → V
  | .bot => .bot
  | .top => .top
  | .tag c i n x => .tag c (age z i) n x
  | .arrow h a b => .arrow h (fun i => lift z (a i)) (fun i => lift z (b i))
  | .uni h b => .uni h (fun n => lift (z+1) (b n))

@[simp] theorem heightLift (z : Nat) (t : V) : height (lift z t) = height t := by
  cases t <;> rfl

@[simp] theorem liftArr (z : Nat) (a b : V) : lift z (arr a b) = arr (lift z a) (lift z b) := by
  simp [arr,lift]

@[simp] theorem liftDep (z : Nat) (a b : Nat → V) :
    lift z (dep a b) = dep (fun i => lift z (a i)) (fun i => lift z (b i)) := by
  simp [dep,lift]

@[simp] theorem liftAll (z : Nat) (b : Name → V) :
    lift z (all b) = all (fun n => lift (z+1) (b n)) := by
  simp [all,lift]

/-- Can a fresh operand be inserted at depth z? Exposed positive
    applications demand a strictly positive z. -/
def mobile (z : Nat) : V → Prop
  | .bot | .top => True
  | .tag c _ _ _ => c ≠ 0 → z ≠ 0
  | .arrow _ a b => (∀ i, mobile z (a i)) ∧ (∀ i, mobile z (b i))
  | .uni _ b => ∀ n, mobile (z+1) (b n)

theorem deep (t : V) (z : Nat) (h : z ≠ 0) : mobile z t := by
  induction t generalizing z with
  | bot | top => trivial
  | tag => exact fun _ => h
  | arrow _ _ _ a b => exact ⟨fun i => a i z h,fun i => b i z h⟩
  | uni _ _ b => exact fun n => b n _ (Nat.succ_ne_zero _)

end Aperture.Graded.PrimitiveDescent.Syntax
