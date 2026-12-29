import OperationalCommon.WOSealed.StockSponsorLiveWOSealedRows


/-!
**Search terms** · compile finite row evidence for arbitrary recN to a
checked original Stock proof | specialize the impredicative graph,
then eliminate its comprehension cut without parameter escape.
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

def useBlock (h : D [n,1] Γ (represent (.recN b f) (quoteVec (cons l xs)) z)) :
    D [n,1] Γ (block b f xs l z) := by
  rw [recEq] at h
  have t : (Tm.setVar .nat 0).has [n,1] .real = true := rfl
  rw [←pluggedBlock]
  exact h.inst t

def finish (h : Pin b xs (a 0)) (u : StepRows f xs a l) :
    D [0,1] [spec a l] (outputPin (.recN b f) (cons l xs) (a l)) := by
  apply quantify
  apply D.imp
  have w := rep (.recN b f) (inputs (cons l xs) 1) (var0 0) (r := 1)
  let q := D.ident (specFits a l 1)
  let v := useBlock (D.head w q.room)
  let t := v.mp ((closedUnder h u 1).wk w)
  exact lookup (q.wk w) (num 1 l) (var0 0) t (Nat.le_refl _) (D.refl t.room (num 1 l))

def remove (p : D [0,1] [spec a l] A) (v : A.wf [0,0] = true) : D [0,0] [] A :=
  let b := table a l (.var 0)
  let q : D [0,0] [] (compFormula .nat b) :=
    ⟨.comp .nat b,by
      have e : b.wf [1,0] = true := tableFits _ _ (var0 0)
      rw [infer]; exact ite_eq_left (Bool.and_eq_true_iff.mpr ⟨rfl,e⟩)⟩
  q.cut (D.openEx (s := .real) (A := spec a l) rfl rfl v (by rw [liftedReal v]; exact p))

theorem pinFits (p : PR m) (xs : Fin m → Nat) (v : Nat) :
    (outputPin p xs v).wf [0,0] = true :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
    ⟨rep p (inputs xs 1) (var0 _) (r := 0),eq (var0 _) (num _ _) (r := 0)⟩⟩

def recPin (h : Pin b xs (a 0)) (u : StepRows f xs a l) :
    Pin (.recN b f) (cons l xs) (a l) :=
  remove (finish h u) (pinFits _ _ _)

#print axioms finish
#print axioms recPin

end Tile

end StockSponsor.Live.WOEditor
