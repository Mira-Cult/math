
import Std

/-! A small literal first-order implicational/universal derivation
calculus for the closure/leastness fragment of positive inductive
definitions. Atomic symbols have numerical variable argument lists;
the generic theorem allows arbitrary formula templates for M, W,
comparison, and the induction predicate. It uses no arithmetic axioms.
-/
namespace ParameterFreeReaders.ObjectID

inductive Argument where
  | var : Nat → Argument
  | lit : Nat → Argument
  deriving DecidableEq, Repr

def Argument.rename (r : Nat → Nat) : Argument → Argument
  | .var i => .var (r i)
  | .lit n => .lit n

theorem Argument.rename_comp (a : Argument) (r s : Nat → Nat) :
    (a.rename r).rename s = a.rename (s ∘ r) := by cases a <;> rfl

theorem Argument.rename_id (a : Argument) : a.rename id=a := by cases a <;> rfl

inductive Formula where
  | atom : Nat → List Argument → Formula
  | bot : Formula
  | imp : Formula → Formula → Formula
  | all : Formula → Formula
  deriving DecidableEq, Repr

def liftRen (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => r n+1

def Formula.rename (r : Nat → Nat) : Formula → Formula
  | .atom i xs => .atom i (xs.map (Argument.rename r))
  | .bot => .bot
  | .imp p q => .imp (p.rename r) (q.rename r)
  | .all p => .all (p.rename (liftRen r))

def Formula.shift (p : Formula) : Formula := p.rename Nat.succ

def instRen (v : Nat) : Nat → Nat
  | 0 => v
  | n+1 => n

def Formula.inst (p : Formula) (v : Nat) : Formula := p.rename (instRen v)

theorem lift_comp (r s : Nat → Nat) : liftRen (s ∘ r)= liftRen s ∘ liftRen r := by
  funext i; cases i <;> rfl

theorem Formula.rename_comp (p : Formula) (r s : Nat → Nat) :
    (p.rename r).rename s=p.rename (s ∘ r) := by
  induction p generalizing r s with
  | atom => simp [Formula.rename,List.map_map,Function.comp_def,Argument.rename_comp]
  | bot => rfl
  | imp p q ip iq => simp [Formula.rename,ip,iq]
  | all p ih => simp [Formula.rename,ih,lift_comp]

theorem Formula.rename_id (p : Formula) : p.rename id=p := by
  induction p with
  | atom =>
    have h : Argument.rename id=id := funext Argument.rename_id
    simp [Formula.rename,h]
  | bot => rfl
  | imp p q ip iq => simp [Formula.rename,ip,iq]
  | all p ih =>
    have h : liftRen id=id := by funext i; cases i <;> rfl
    simp [Formula.rename,h,ih]

theorem Formula.shift_all_inst (p : Formula) :
    (p.rename (liftRen Nat.succ)).inst 0=p := by
  unfold Formula.inst
  rw [Formula.rename_comp]
  have h : instRen 0 ∘ liftRen Nat.succ=id := by funext i; cases i <;> rfl
  rw [h,Formula.rename_id]

def liftArgSub (s : Nat → Argument) : Nat → Argument
  | 0 => .var 0
  | i+1 => (s i).rename Nat.succ

def Argument.subst (s : Nat → Argument) : Argument → Argument
  | .var i => s i
  | .lit n => .lit n

def Formula.subst (s : Nat → Argument) : Formula → Formula
  | .atom i xs => .atom i (xs.map (Argument.subst s))
  | .bot => .bot
  | .imp p q => .imp (p.subst s) (q.subst s)
  | .all p => .all (p.subst (liftArgSub s))

def numeralSub (n : Nat) : Nat → Argument
  | 0 => .lit n
  | i+1 => .var i

def Formula.atNumeral (p : Formula) (n : Nat) : Formula := p.subst (numeralSub n)


/-- Ordinary natural-deduction fragment; the two renaming rules are
variable-substitution and context weakening, admissible in the usual
first-order calculus. They act on actual finite formula syntax. -/
inductive Derives : List Formula → Formula → Prop where
  | hyp {Γ p} : p∈Γ → Derives Γ p
  | impI {Γ p q} : Derives (p::Γ) q → Derives Γ (.imp p q)
  | impE {Γ p q} : Derives Γ (.imp p q) → Derives Γ p → Derives Γ q
  | allI {Γ p} : Derives (Γ.map Formula.shift) p → Derives Γ (.all p)
  | allE {Γ p} (v : Nat) : Derives Γ (.all p) → Derives Γ (p.inst v)
  | allENum {Γ p} (n : Nat) : Derives Γ (.all p) → Derives Γ (p.atNumeral n)
  | shiftVars {Γ p} : Derives Γ p → Derives (Γ.map Formula.shift) p.shift
  | weaken {Γ Δ p} : (∀ q∈Γ,q∈Δ) → Derives Γ p → Derives Δ p

theorem Derives.shift {Γ p} (h : Derives Γ p) :
    Derives (Γ.map Formula.shift) p.shift :=
  .shiftVars h

theorem Derives.weakenLeft {Γ p q} (h : Derives Γ p) : Derives (q::Γ) p :=
  .weaken (fun _a ha => List.mem_cons_of_mem _ ha) h

theorem Derives.openShifted {Γ p} (h : Derives Γ (.all p)) :
    Derives (Γ.map Formula.shift) p := by
  have h' := h.shift
  change Derives (Γ.map Formula.shift) (.all (p.rename (liftRen Nat.succ))) at h'
  have he := Derives.allE 0 h'
  rwa [Formula.shift_all_inst] at he

/-- In the inner y,x context, a unary template Q(y) retains y as
variable zero and shifts its remaining free parameters past x. -/
def underY (Q : Formula) : Formula := Q.rename (liftRen Nat.succ)

/-- L is a binary template (y=0, x=1), M and Q unary templates.
This is exactly the guarded positive accessibility closure formula. -/
def predecessors (M L Q : Formula) : Formula :=
  .all (.imp L (.imp (underY M) (underY Q)))

def progress (M L Q : Formula) : Formula :=
  .all (.imp M (.imp (predecessors M L Q) Q))

def subset (W Q : Formula) : Formula := .all (.imp W Q)

def leastness (M L W Q : Formula) : Formula :=
  .imp (progress M L Q) (subset W Q)

theorem progressSelf (Γ : List Formula) (M L : Formula) :
    Derives Γ (progress M L M) :=
  .allI (.impI (.impI (.hyp (by simp))))

/-- A closed row is contained in its guard, as a literal derivation
using the leastness instance with Q=M. -/
theorem rowSubset (M L W : Formula) :
    Derives [leastness M L W M] (subset W M) :=
  .impE (show Derives [leastness M L W M] (.imp (progress M L M) (subset W M)) from .hyp (by simp [leastness])) (progressSelf _ M L)

#print axioms rowSubset

end ParameterFreeReaders.ObjectID



namespace ParameterFreeReaders.ObjectID

theorem openedIn {Γ p} (h : Derives Γ (Formula.all p).shift) : Derives Γ p := by
  change Derives Γ (.all (p.rename (liftRen Nat.succ))) at h
  have he := Derives.allE 0 h
  rwa [Formula.shift_all_inst] at he

theorem twice_open {p : Formula} :
    ((p.rename (liftRen Nat.succ)).rename (liftRen Nat.succ)).inst 0=underY p := by
  unfold Formula.inst underY
  rw [Formula.rename_comp,Formula.rename_comp]
  congr 1
  funext i
  cases i <;> rfl

theorem openedTwiceIn {Γ p} (h : Derives Γ (Formula.all p).shift.shift) :
    Derives Γ (underY p) := by
  change Derives Γ (.all ((p.rename (liftRen Nat.succ)).rename (liftRen Nat.succ))) at h
  have he := Derives.allE 0 h
  rwa [twice_open] at he

/-- Literal derivation of progressivity for Q = W → P under the two
premises W⊆M and progressivity of P on W. Every quantifier operation
below is a checked object-calculus inference. -/
theorem rowProgress (M L W P : Formula) :
    Derives [subset W M,progress W L P] (progress M L (.imp W P)) := by
  unfold progress at ⊢
  apply Derives.allI
  apply Derives.impI
  apply Derives.impI
  apply Derives.impI
  let Γx := [W,predecessors M L (.imp W P),M,
    (subset W M).shift,(progress W L P).shift]
  change Derives Γx P
  have hp : Derives Γx (.imp W (.imp (predecessors W L P) P)) :=
    openedIn (show Derives Γx (Formula.all (.imp W (.imp (predecessors W L P) P))).shift from
      .hyp (by simp [Γx,progress]))
  have hw : Derives Γx W := .hyp (by simp [Γx])
  apply Derives.impE (Derives.impE hp hw)
  unfold predecessors
  apply Derives.allI
  apply Derives.impI
  apply Derives.impI
  let Γy := underY W :: L :: Γx.map Formula.shift
  change Derives Γy (underY P)
  have hpre : Derives Γy (.imp L (.imp (underY M) (underY (.imp W P)))) :=
    openedIn (show Derives Γy (predecessors M L (.imp W P)).shift from .hyp (by simp [Γy,Γx]))
  have hinc : Derives Γy (.imp (underY W) (underY M)) := by
    have h := openedTwiceIn (show Derives Γy (subset W M).shift.shift from .hyp (by simp [Γy,Γx]))
    exact h
  have hwy : Derives Γy (underY W) := .hyp (by simp [Γy])
  have hly : Derives Γy L := .hyp (by simp [Γy])
  have hmy : Derives Γy (underY M) := .impE hinc hwy
  have hq : Derives Γy (.imp (underY W) (underY P)) :=
    .impE (.impE hpre hly) hmy
  exact .impE hq hwy

theorem subsetContract {Γ W P} (h : Derives Γ (subset W (.imp W P))) :
    Derives Γ (subset W P) := by
  apply Derives.allI
  apply Derives.impI
  have h' : Derives (Γ.map Formula.shift) (.imp W (.imp W P)) := h.openShifted
  have hr : Derives (W::Γ.map Formula.shift) (.imp W (.imp W P)) := h'.weakenLeft
  exact .impE (.impE hr (.hyp (by simp))) (.hyp (by simp))

/-- An ordinary finite first-order derivation of transfinite induction
on an inductive row, from just the two explicit leastness instances.
The guard/comparison and predicate are literal formula templates.
No semantic well-foundedness premise is assumed. -/
theorem rowTI (M L W P : Formula) :
    Derives [leastness M L W M,leastness M L W (.imp W P)]
      (.imp (progress W L P) (subset W P)) := by
  apply Derives.impI
  let Γ := [progress W L P,leastness M L W M,leastness M L W (.imp W P)]
  change Derives Γ (subset W P)
  have hinc : Derives Γ (subset W M) := .weaken (by simp [Γ]) (rowSubset M L W)
  have hprogress : Derives Γ (progress M L (.imp W P)) := by
    -- Replace the first assumption of rowProgress by its derivation.
    have aux : Derives [subset W M,progress W L P] (progress M L (.imp W P)) :=
      rowProgress M L W P
    have implication : Derives [progress W L P] (.imp (subset W M) (progress M L (.imp W P))) := .impI aux
    exact .impE (.weaken (by simp [Γ]) implication) hinc
  have least : Derives Γ (.imp (progress M L (.imp W P)) (subset W (.imp W P))) :=
    .hyp (by simp [Γ,leastness])
  exact subsetContract (.impE least hprogress)

#print axioms rowProgress
#print axioms rowTI

end ParameterFreeReaders.ObjectID

