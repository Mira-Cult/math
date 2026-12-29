import OperationalCommon.WOIntro.StockSponsorLiveWOIntro
import OperationalCommon.WOSingleton.StockSponsorLiveWOClosedDepth


/-!
**Search terms** · two-sort construction of finite ground proofs |
reuse the very same Pf under deeper contexts and every finite grade.
All arithmetic work takes place in the first two sorts.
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

open Z3Source.Diagram.Ren (Sound idMap)

theorem term {u : NumTm} : u.wf [n,r] = true ↔ TermOK n u := by
  rw [Names.Plane.natural u n r []]
  unfold TermOK
  induction u <;> simp_all [NumTm.wf,Ctx.allows,Ctx.depth,SortTy.level]

theorem typed {u : NumTm} : (Tm.num u).has [n,r] .nat = true ↔ TermOK n u := by
  simp only [Tm.has,Tm.ty,decide_true,Bool.and_true,Tm.wf,term]

theorem num (n j : Nat) : TermOK n (numeral j) := numOK (c := [n,0,0]) rfl j

theorem var0 (n : Nat) : TermOK (n+1) (.var 0) := Formula.varOK (by omega)

theorem eq (h : TermOK n x) (u : TermOK n y) : (Fm.eqN x y).wf [n,r] = true :=
  (Names.Plane.eq x y n r []).trans (Formula.eqOK h u)

theorem pieces (h : (Fm.eqN x y).wf [n,r] = true) : TermOK n x ∧ TermOK n y := by
  simp only [Fm.eqN,Fm.wf,Bool.and_eq_true,typed] at h
  exact ⟨h.1.2,h.2⟩

theorem D.eq (p : D [n,r] Γ (.eqN x y)) : TermOK n x ∧ TermOK n y := pieces p.fits

theorem rep (p : PR m) {xs : Terms m} (a : ∀ i, TermOK n (xs i)) (b : TermOK n y) :
    (represent p xs y).wf [n,r] = true :=
  (Names.Plane.represented _ _ _ _ _ []).trans (Formula.representOK _ a b)

theorem validTag {a b : NumTm} (h : TermOK n a) (g : TermOK n b) :
    TermOK n (tag a b) := by
  simp [tag,TermOK,NumTm.wf,show a.wf [n,0,0] = true from h,show b.wf [n,0,0] = true from g]

def D.refl (v : Well [n,r] Γ) (a : TermOK n x) : D [n,r] Γ (.eqN x x) :=
  D.widen (A := .eqN x x) ⟨.eqRefl .nat (.num x),by
    rw [infer,typed.mpr a]
    simp [Ctx.allows,SortTy.level,Fm.eqN]⟩ v

def D.numAt (p : D [n,r] Γ (.all .nat A)) (a : TermOK n x) :
    D [n,r] Γ (fill 0 x A) :=
  p.inst (w := .num x) (typed.mpr a)

def D.forallN (v : Well [n,r] Γ) (p : D [n+1,r] (up .nat Γ) A) :
    D [n,r] Γ (.all .nat A) :=
  D.generalize rfl v p

#print axioms D.any
#print axioms rep

end Tile

end StockSponsor.Live.WOEditor
