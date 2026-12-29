import OperationalCommon.WORow.StockSponsorLiveWORowRules


/-!
**Search terms** · primitive recursion literal base and step |
use the earlier certified output only after proving the counter
is its successor. A row beyond the requested bound needs no test.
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

variable {a : Nat → Nat} {l : Nat} {t : NumTm}

variable {b : PR m} {f : PR (m+2)} {xs : Fin m → Nat}
abbrev carry (xs : Fin m → Nat) (x y : NumTm) := terms y (terms x (quoteVec xs))
abbrev args (xs : Fin m → Nat) (i v : Nat) := cons v (cons i xs)

theorem nextInputs (xok : TermOK n x) (yok : TermOK n y) (xs : Fin m → Nat) :
    ∀ i, TermOK n (carry xs x y i) :=
  fun i => Fin.cases yok (fun j => Fin.cases xok (inputs xs n) j) i

def insertArgs (xs : Fin m → Nat) (p : D [n,r] Γ (.eqN y (numeral i)))
    (q : D [n,r] Γ (.eqN x (numeral j))) :
    ∀ t, D [n,r] Γ (.eqN (carry xs x y t) (quoteVec (args xs j i) t)) := by
  intro t
  refine Fin.cases ?_ (fun u => ?_) t
  · exact p
  refine Fin.cases ?_ (fun w => ?_) u
  · exact q
  · exact D.refl p.room (num _ (xs w))

abbrev StepRows (f : PR (m+2)) (xs : Fin m → Nat) (a : Nat → Nat) (l : Nat) :=
  ∀ i, i < l → Pin f (args xs i (a i)) (a (i+1))

def seed (specH : D [n,1] Γ (spec a l)) (yok : TermOK n y)
    (base : Pin b xs (a 0)) (z : D [n,1] Γ (represent b (quoteVec xs) y)) :
    D [n,1] Γ (Bridge.graph .zero y) := by
  refine save specH (num n 0) yok ?_
  intro j _
  apply D.imp
  have u := eq (num n 0) (num n j) (r := 1)
  cases j with
  | zero => exact (applyPin base yok z).wk u
  | succ j =>
    exact (D.head u specH.room).absurd ((different specH.room 0 (j+1) (by omega)).wk u)
      (eq yok (num _ _))

def advance (specH : D [n,1] Γ (spec a l)) (xok : TermOK n x) (yok : TermOK n y)
    (zok : TermOK n z) (steps : StepRows f xs a l)
    (prior : D [n,1] Γ (Bridge.graph x y))
    (run : D [n,1] Γ (represent f (carry xs x y) z)) :
    D [n,1] Γ (Bridge.graph x.succ z) := by
  refine save specH (x := x.succ) xok zok ?_
  intro j hj
  apply D.imp
  have e := eq (x := x.succ) xok (num n j) (r := 1)
  cases j with
  | zero =>
    exact (D.head e specH.room).absurd ((notZero specH.room xok).wk e) (eq zok (num _ _))
  | succ j =>
    let d : D [n,1] (.eqN x.succ (numeral j).succ::Γ)
        (.eqN x.succ (numeral j).succ) := D.head e specH.room
    let w := lookup (specH.wk e) xok yok (prior.wk e) (j := j) (by omega) d.pred
    let q := ports zok (run.wk e) (insertArgs xs w d.pred)
    exact applyPin (steps j hj) zok q

#print axioms seed
#print axioms advance

end Tile

end StockSponsor.Live.WOEditor
