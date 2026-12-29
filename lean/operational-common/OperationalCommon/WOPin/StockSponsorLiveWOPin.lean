import OperationalCommon.WOArguments.StockSponsorLiveWOArguments


/-!
**Search terms** · standard row uniqueness at a fixed PR input |
value-passing Stock implicational certificate, specialized to
any open result including eigenvariables of a composition.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)


namespace Tile

open Names (numeral quoteVec fill slot assign tag)
open Formula (represent terms Terms TermOK)
open Bridge (cons)
variable {c : Ctx} {Γ Δ : List Fm} {A B C : Fm} {s : SortTy}
  {n m r i j k : Nat} {x y z : NumTm}

variable {p : PR m} {xs : Fin m → Nat} {v : Nat}

def outputPin (p : PR m) (xs : Fin m → Nat) (v : Nat) :=
  Fm.all .nat (.imp (represent p (quoteVec xs) (.var 0)) (.eqN (.var 0) (numeral v)))

abbrev Pin (p : PR m) (xs : Fin m → Nat) (v : Nat) := D [0,0] [] (outputPin p xs v)

theorem inputs (xs : Fin m → Nat) (n : Nat) : ∀ i, TermOK n (quoteVec xs i) :=
  fun _ => num _ _

theorem fixed (xs : Fin m → Nat) (t : NumTm) (j : Nat) :
    (fun i => slot j t (quoteVec xs i)) = quoteVec xs :=
  funext fun _ => filled _ _ _

theorem shiftFixed (xs : Fin m → Nat) (k : Nat) :
    (fun i => Formula.shift k (quoteVec xs i)) = quoteVec xs := by
  funext i
  induction k with
  | zero => rfl
  | succ k ih => rw [Formula.shift,ih]; exact lifted _ _

theorem atResult (p : PR m) (xs : Fin m → Nat) (v : Nat) (t : NumTm) :
    fill 0 t (.imp (represent p (quoteVec xs) (.var 0)) (.eqN (.var 0) (numeral v))) =
      .imp (represent p (quoteVec xs) t) (.eqN t (numeral v)) := by
  rw [Names.fillImp,Names.fillRep,fixed]
  change Fm.imp _ (.eqN t (NumTm.subst 0 t (numeral v))) = _
  rw [filled]
  rfl

def applyPin (h : Pin p xs v) (a : TermOK n z) (d : D [n,r] Γ (represent p (quoteVec xs) z)) :
    D [n,r] Γ (.eqN z (numeral v)) := by
  let l : D [n,r] Γ (.all .nat
      (.imp (represent p (quoteVec xs) (.var 0)) (.eqN (.var 0) (numeral v)))) :=
    (h.atDepth n r).widen d.room
  have e := l.numAt a
  rw [atResult] at e
  exact e.mp d

def pin (d : D [1,0] [represent p (quoteVec xs) (.var 0)] (.eqN (.var 0) (numeral v))) :
    Pin p xs v :=
  D.forallN (Γ := []) rfl d.imp

def base (p : PR m) (xs : Fin m → Nat) (v : Nat)
    (e : represent p (quoteVec xs) (.var 0) = .eqN (.var 0) (numeral v)) : Pin p xs v := by
  apply pin
  rw [e]
  exact D.ident (eq (var0 _) (num _ _))

def zero (xs : Fin m → Nat) : Pin .zero xs 0 := base _ _ _ rfl
def succ (xs : Fin 1 → Nat) : Pin .succ xs (xs 0+1) := base _ _ _ rfl
def proj (xs : Fin m → Nat) (i : Fin m) : Pin (.proj i) xs (xs i) := base _ _ _ rfl

#print axioms applyPin
#print axioms zero

end Tile

end StockSponsor.Live.WOEditor
