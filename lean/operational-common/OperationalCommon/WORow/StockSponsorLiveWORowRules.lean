import OperationalCommon.WORows.StockSponsorLiveWORows


/-!
**Search terms** · read and write the finite comprehension through its real
Stock specification | convert pointwise row obligations into one
tagged membership, preserving both coordinates.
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

def readRow (h : D [n,r] Γ (row j i t)) (u : TermOK n y)
    (e : D [n,r] Γ (.eqN t (tag (numeral j) y))) : D [n,r] Γ (.eqN y (numeral i)) := by
  unfold row at h
  have w := h.numAt u
  change D [n,r] Γ (.imp (.eqN (slot 0 y (t.lift 0))
      (tag (NumTm.subst 0 y (numeral j)) y)) (.eqN y (NumTm.subst 0 y (numeral i)))) at w
  rw [Names.strip,filled,filled] at w
  exact w.mp e

def lookup (u : D [n,1] Γ (spec a l)) (xok : TermOK n x) (yok : TermOK n y)
    (p : D [n,1] Γ (Bridge.graph x y)) (hj : j ≤ l) (e : D [n,1] Γ (.eqN x (numeral j))) :
    D [n,1] Γ (.eqN y (numeral (a j))) :=
  let w := (u.specAt (validTag xok yok)).left.mp p
  readRow (atIndex _ w j hj) yok (e.tagLeft yok)

def matchRow (j v : Nat) (x y : NumTm) : Fm :=
  .imp (.eqN x (numeral j)) (.eqN y (numeral v))

theorem upMatch (j v : Nat) (x y : NumTm) :
    (matchRow j v x y).lift .nat 0 = matchRow j v (x.lift 0) (y.lift 0) := by
  simp only [matchRow,Fm.lift,Fm.eqN,Tm.lift,lifted]

def writeRow (xok : TermOK n x) (yok : TermOK n y)
    (h : D [n,r] Γ (matchRow j i x y)) : D [n,r] Γ (row j i (tag x y)) := by
  apply h.cut
  unfold row
  apply D.forallN (extend h.fits h.room)
  apply D.imp
  let u := x.lift 0
  let v := y.lift 0
  let L := up .nat (matchRow j i x y :: Γ)
  have l : Well [n+1,r] L := upWell (extend h.fits h.room) .nat
  have b := eq (validTag (raised xok) (raised yok))
    (validTag (num (n+1) j) (var0 n)) (r := r)
  let p := D.head b l
  let z := project p (raised xok) (raised yok) (num _ _) (var0 _)
  let a : D [n+1,r] L (matchRow j i u v) := D.hyp l (by
    change matchRow _ _ _ _ ∈ (matchRow j i x y).lift .nat 0 :: _
    rw [upMatch]
    exact List.mem_cons_self)
  exact z.right.symm.trans ((a.wk b).mp z.left)

def save (u : D [n,1] Γ (spec a l)) (xok : TermOK n x) (yok : TermOK n y)
    (rows : ∀ j, j ≤ l → D [n,1] Γ (matchRow j (a j) x y)) :
    D [n,1] Γ (Bridge.graph x y) :=
  (u.specAt (validTag xok yok)).right.mp
    (across a _ l fun j b => writeRow xok yok (rows j b))

#print axioms lookup
#print axioms save

end Tile

end StockSponsor.Live.WOEditor
