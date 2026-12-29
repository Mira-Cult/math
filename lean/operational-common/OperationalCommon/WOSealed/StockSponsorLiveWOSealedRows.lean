import OperationalCommon.WORow.StockSponsorLiveWORowStep


/-!
**Search terms** · close the original universal graph clauses with the
actual comprehension witness | one real and three number binders,
all side formulas checked in their corresponding contexts.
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

def origin (b : PR m) (xs : Fin m → Nat) := Fm.all .nat (.imp
  (represent b (quoteVec xs) (.var 0)) (Bridge.graph .zero (.var 0)))

def successor (f : PR (m+2)) (xs : Fin m → Nat) :=
  Fm.all .nat (.all .nat (.all .nat (.imp
    (.and (Bridge.graph (.var 2) (.var 1))
      (represent f (carry xs (.var 2) (.var 1)) (.var 0)))
    (Bridge.graph (.succ (.var 2)) (.var 0)))))

def block (b : PR m) (f : PR (m+2)) (xs : Fin m → Nat) (l : Nat) (y : NumTm) :=
  Fm.imp (.and (origin b xs) (successor f xs)) (Bridge.graph (numeral l) y)

theorem recEq (b : PR m) (f : PR (m+2)) (xs : Fin m → Nat) (l : Nat) (y : NumTm) :
    represent (.recN b f) (quoteVec (cons l xs)) y = .all .real (block b f xs l y) := by
  rw [Names.quoteCons,represent]
  change Fm.all .real (.imp (.and
    (.all .nat (.imp (represent b (fun j => Formula.shift 1 (quoteVec xs j)) (.var 0))
      (Bridge.graph .zero (.var 0))))
    (.all .nat (.all .nat (.all .nat (.imp
      (.and (Bridge.graph (.var 2) (.var 1))
        (represent f (terms (.var 1) (terms (.var 2)
          (fun j => Formula.shift 3 (quoteVec xs j)))) (.var 0)))
      (Bridge.graph (.succ (.var 2)) (.var 0))))))) (Bridge.graph (numeral l) y)) = _
  rw [shiftFixed,shiftFixed]
  rfl

theorem pluggedBlock (b : PR m) (f : PR (m+2)) (xs : Fin m → Nat) (l : Nat) (y : NumTm) :
    assign 0 0 (block b f xs l y) = block b f xs l y := by
  simp only [block,origin,successor,Names.assignImp,Names.assignBoth,Names.assignNat,
    Names.assignRep]
  rfl

def quantify (p : D [n+1,1] [spec a l] A) : D [n,1] [spec a l] (.all .nat A) :=
  D.forallN (extend (specFits _ _ _) rfl) (by rw [upSpec]; exact p)

def originProof (h : Pin b xs (a 0)) (l n : Nat) :
    D [n,1] [spec a l] (origin b xs) := by
  apply quantify
  apply D.imp
  have w := rep b (inputs xs (n+1)) (var0 n) (r := 1)
  let q := D.ident (specFits a l (n+1))
  exact seed (q.wk w) (var0 _) h (D.head w q.room)

def successorProof (h : StepRows f xs a l) (n : Nat) :
    D [n,1] [spec a l] (successor f xs) := by
  apply quantify
  apply quantify
  apply quantify
  apply D.imp
  have x : TermOK (n+3) (.var 2) := Formula.varOK (by omega)
  have y : TermOK (n+3) (.var 1) := Formula.varOK (by omega)
  have z := var0 (n+2)
  have u : (Bridge.graph (.var 2) (.var 1)).wf [n+3,1] = true :=
    (Names.Plane.pair _ _ _ _ []).trans (Formula.graphOK (r := 0) x y)
  have v := rep f (nextInputs x y xs) z (r := 1)
  have w : (Fm.and (Bridge.graph (.var 2) (.var 1))
      (represent f (carry xs (.var 2) (.var 1)) (.var 0))).wf [n+3,1] = true :=
    Bool.and_eq_true_iff.mpr ⟨u,v⟩
  let q := D.ident (specFits a l (n+3))
  let p := D.head w q.room
  exact advance (q.wk w) x y z h p.left p.right

def closedUnder (h : Pin b xs (a 0)) (u : StepRows f xs a l) (n : Nat) :
    D [n,1] [spec a l] (.and (origin b xs) (successor f xs)) :=
  (originProof (a := a) h l n).pair (successorProof u n)

#print axioms recEq
#print axioms closedUnder

end Tile

end StockSponsor.Live.WOEditor
