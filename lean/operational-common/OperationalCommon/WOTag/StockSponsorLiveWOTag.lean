import OperationalCommon.WOEquations.StockSponsorLiveWOEquations


/-!
**Search terms** · specialize checked LK.first at the four actual argument
terms. Mirrors Names.tagInjective syntactically, with a Pf output
and no appeal to a Henkin model.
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

def tagLaw (x y i j : NumTm) : Fm :=
  .imp (.eqN (tag x y) (tag i j)) (.and (.eqN x i) (.eqN y j))

def pairing : D [0,0] [] (.all .nat (.all .nat (.all .nat (.all .nat
    (tagLaw (.var 3) (.var 2) (.var 1) (.var 0)))))) :=
  ⟨LK.first,LK.checkedPair⟩

def project {u v : NumTm} (h : D [n,r] Γ (.eqN (tag x y) (tag u v)))
    (a : TermOK n x) (b : TermOK n y) (i : TermOK n u) (j : TermOK n v) :
    D [n,r] Γ (.and (.eqN x u) (.eqN y v)) := by
  let p := (pairing.atDepth n r).widen h.room
  let z : D [n,r] Γ (.all .nat (.all .nat (.all .nat
      (tagLaw (((x.lift 0).lift 0).lift 0) (.var 2) (.var 1) (.var 0))))) :=
    p.numAt a
  let u₁ := slot 2 ((y.lift 0).lift 0) (((x.lift 0).lift 0).lift 0)
  let t : D [n,r] Γ (.all .nat (.all .nat
      (tagLaw u₁ ((y.lift 0).lift 0) (.var 1) (.var 0)))) := z.numAt b
  let u₂ := slot 1 (u.lift 0) u₁
  let v₁ := slot 1 (u.lift 0) ((y.lift 0).lift 0)
  let q : D [n,r] Γ (.all .nat (tagLaw u₂ v₁ (u.lift 0) (.var 0))) := t.numAt i
  let d : D [n,r] Γ (tagLaw (slot 0 v u₂) (slot 0 v v₁) (slot 0 v (u.lift 0)) v) := q.numAt j
  simp only [u₂,u₁,v₁,Names.strip3,Names.strip2,Names.strip] at d
  exact d.mp h

#print axioms project

end Tile

end StockSponsor.Live.WOEditor
