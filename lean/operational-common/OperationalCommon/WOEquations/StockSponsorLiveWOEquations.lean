import OperationalCommon.WOTwo.StockSponsorLiveWOTwo


/-!
**Search terms** · computed Stock substitution, inequality and projection
from Cantor-style graph tags | work only with Stock rules.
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

theorem raised (a : TermOK n x) : TermOK (n+1) (x.lift 0) := Formula.shiftOK a 1

def D.symm (h : D [n,r] Γ (.eqN x y)) : D [n,r] Γ (.eqN y x) := by
  have v := Tile.eq (var0 n) (raised h.eq.1) (r := r)
  have g (t : NumTm) : fill 0 t (.eqN (.var 0) (x.lift 0)) = .eqN t x :=
    congrArg (Fm.eqN t) (Names.strip _ _)
  have e := D.refl h.room h.eq.1
  rw [← g x] at e
  rw [← g y]
  exact h.subst _ v e

def D.trans (a : D [n,r] Γ (.eqN x y)) (b : D [n,r] Γ (.eqN y z)) :
    D [n,r] Γ (.eqN x z) := by
  have v := Tile.eq (raised a.eq.1) (var0 n) (r := r)
  have g (t : NumTm) : fill 0 t (.eqN (x.lift 0) (.var 0)) = .eqN x t :=
    congrArg (fun u => Fm.eqN u t) (Names.strip _ _)
  rw [← g y] at a
  rw [← g z]
  exact b.subst _ v a

def D.tagLeft (h : D [n,r] Γ (.eqN x y)) (a : TermOK n z) :
    D [n,r] Γ (.eqN (tag x z) (tag y z)) := by
  let f := tag x z
  let P := Fm.eqN (f.lift 0) (tag (.var 0) (z.lift 0))
  have u := validTag h.eq.1 a
  have v : P.wf [n+1,r] = true := Tile.eq (raised u) (validTag (var0 n) (raised a))
  have g (t : NumTm) : fill 0 t P = .eqN f (tag t z) :=
    congr (congrArg Fm.eqN (Names.strip f t)) (congrArg (tag t) (Names.strip z t))
  let p : D [n,r] Γ (fill 0 x P) := (g x).symm ▸ D.refl h.room u
  exact (g y) ▸ h.subst P v p

def ax (a : PAAxiom) (h : Well [n,r] Γ) : D [n,r] Γ a.formula :=
  D.widen ⟨.pa a,by rw [infer]; exact ite_eq_left rfl⟩ h

def notZero (h : Well [n,r] Γ) (a : TermOK n x) : D [n,r] Γ (.neg (.eqN x.succ .zero)) :=
  D.numAt (A := .neg (.eqN (.succ (.var 0)) .zero)) (ax .succNeZero h) a

def D.pred (h : D [n,r] Γ (.eqN x.succ y.succ)) : D [n,r] Γ (.eqN x y) := by
  let a : D [n,r] Γ (.all .nat (.all .nat
    (.imp (.eqN (.succ (.var 1)) (.succ (.var 0))) (.eqN (.var 1) (.var 0))))) :=
    ax .succInj h.room
  let w : D [n,r] Γ (.all .nat
    (.imp (.eqN (x.lift 0).succ (.succ (.var 0))) (.eqN (x.lift 0) (.var 0)))) :=
    a.numAt (x := x) h.eq.1
  let p : D [n,r] Γ (.imp (.eqN (slot 0 y (x.lift 0)).succ y.succ)
      (.eqN (slot 0 y (x.lift 0)) y)) := w.numAt (x := y) h.eq.2
  rw [Names.strip] at p
  exact p.mp h

def different (h : Well [n,r] Γ) : (i j : Nat) → i ≠ j →
    D [n,r] Γ (.neg (.eqN (numeral i) (numeral j)))
  | 0,0,e => (e rfl).elim
  | 0,j+1,_ =>
    let w := D.head (eq (num n 0) (num n (j+1))) h
    w.symm.contradict (notZero w.room (num n j))
  | i+1,0,_ => notZero h (num n i)
  | i+1,j+1,e =>
    let w : D [n,r] (.eqN (numeral i).succ (numeral j).succ::Γ)
      (.eqN (numeral i).succ (numeral j).succ) := D.head (eq (num n (i+1)) (num n (j+1))) h
    w.pred.contradict ((different h i j (fun q => e (congrArg Nat.succ q))).wk w.fits)

#print axioms D.tagLeft
#print axioms different

end Tile

end StockSponsor.Live.WOEditor
