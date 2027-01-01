import ClockFiniteLower
set_option autoImplicit false
namespace NativeQuery.ClockGatePaths
open NativeQuery.ClockFiniteLower
open Aperture.Graded Aperture.Tree Ordinal
open NativeQuery.TreeOrdinalInterpretation
abbrev V := Box Nat Nat
abbrev I := Op Nat Nat
abbrev S := State Nat Nat
def idGuard (h : Nat) (r : Bool) (x : V) : V := .guard h (.shift 0) r x
def idReturn (h : Nat) (r : Bool) : I := .transport h (.shift 0) r
def basal (d : Nat) : V := wrap d .dot
def gateF (d p : Nat) (l : List V) : V :=
  idGuard (d-1) true (idGuard (d-1) true (wrap d (.clos p l)))
def gateBox (d p : Nat) (l : List V) : V :=
  idGuard (d-1) false (idGuard (d-1) false (wrap d (.tag 0 0 (.gate (gateF d p l)))))

inductive Path (g d : Nat) : S → S → Prop
 | refl (s) : Path g d s s
 | next {x : V} {k : List I} {o : I} {t : S} (a : Nat)
    (hp : prompt o = true ∨ a=0)
    (h : Path g d (step (clock g d) x k a o) t) : Path g d (.run x (o::k)) t

theorem Path.trans {g d : Nat} {s t u : S} (h : Path g d s t) (h' : Path g d t u) :
    Path g d s u := by
  induction h with
  | refl => exact h'
  | next a hp _ ih => exact .next a hp (ih h')

theorem Path.accessible {g d : Nat} {s t : S} (h : Path g d s t)
    (hs : Acc (Edge (clock g d)) s) : Acc (Edge (clock g d)) t := by
  induction h with
  | refl => exact hs
  | next a _ _ ih => exact ih (hs.inv (.move _ _ _ a))

theorem Path.rank_le {g d : Nat} {s t : S} (h : Path g d s t)
    (hs : Acc (Edge (clock g d)) s) (full : Bool) :
    stateRank g d full t (h.accessible hs) ≤ stateRank g d full s hs := by
  induction h with
  | refl => exact le_refl _
  | @next x k o t a hp hc ih =>
    let hn := hs.inv (.move x k o a)
    refine (ih hn).trans ?_
    by_cases hkeep : (full || prompt o)=true
    · exact le_self_add.trans (promptStep g d full x k o a hs hkeep)
    · have ha : a=0 := hp.resolve_left (fun h=>hkeep (by simp [h]))
      subst a
      unfold stateRank
      rw [unfoldBranch,ite_eq_right hkeep]

macro "take_step " a:term : tactic => `(tactic| refine Path.next $a (by first | left; rfl | right; rfl) ?_)
macro "clear_step" : tactic => `(tactic| simp only [step,clock,wrap,idGuard,idReturn,basal,gateF,gateBox])

theorem gateBuild (g t p : Nat) (x : V) (l : List V) (a : Nat)
    (ha : l[a]? = some (basal (t+4))) (hl : a<l.length)
    (k : List I) :
    Path g (t+4) (.run x (.build (p+2) l::k)) (.run (gateBox (t+4) p l) k) := by
  take_step 2
  clear_step
  take_step (5*a)
  simp only [step,clock,Nat.mul_mod_right,Nat.mul_div_cancel_left,show 0<5 by decide,Nat.mod_eq_of_lt hl,pick,ha]
  take_step 0
  simp only [step,clock,wrap]
  take_step 1
  clear_step
  take_step 0
  clear_step
  take_step 0
  clear_step
  take_step 0
  clear_step
  take_step 0
  clear_step
  take_step 0
  clear_step
  exact Path.refl _

def replyBox (t n : Nat) : V :=
  idGuard (t+3) true
    (idGuard (t+2) false
      (idGuard (t+2) false
        (idGuard (t+3) true (wrap (t+4) (.num n true)))))

def gateReturn (t : Nat) : List I :=
  [idReturn (t+3) false, idReturn (t+2) true,
   idReturn (t+2) true, idReturn (t+3) false]

theorem gateEnter (g t p n : Nat) (l : List V) (x : V) (k : List I) :
    Path g (t+4) (.run x (.ask (gateF (t+4) p l)::k))
      (.run (replyBox t n) (.build p (replyBox t n::l)::gateReturn t++(.observe::k))) := by
  take_step n
  clear_step
  take_step 0
  clear_step
  take_step 0
  clear_step
  take_step 0
  clear_step
  take_step 0
  clear_step
  take_step 0
  clear_step
  exact Path.refl _

#print axioms Path.rank_le
#print axioms gateBuild
#print axioms gateEnter
end NativeQuery.ClockGatePaths
