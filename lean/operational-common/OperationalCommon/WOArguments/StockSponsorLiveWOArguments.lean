import OperationalCommon.WOTag.StockSponsorLiveWOTag


/-!
**Search terms** · literal simultaneous input replacement for the Stock
representation of an arbitrary PR program | each eqSubst changes
the nominated Fin slot, including repeated equal expressions.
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

variable {p : PR m} {xs ys : Terms m}

def port (i : Fin m) (xs : Terms m) (x : NumTm) : Terms m :=
  fun j => if j = i then x else xs j

def hole (i : Fin m) (xs : Terms m) : Terms m :=
  port i (fun j => (xs j).lift 0) (.var 0)

theorem plugged (p : PR m) (i : Fin m) (xs : Terms m) (y t : NumTm) :
    fill 0 t (represent p (hole i xs) (y.lift 0)) = represent p (port i xs t) y := by
  rw [Names.fillRep,Names.strip]
  congr 1
  funext j
  by_cases e : j = i
  · subst j; simp only [port,hole,ite_true]; rfl
  · simp only [port,hole,ite_eq_right e,Names.strip]

def replace (a : ∀ j, TermOK n (xs j)) (b : TermOK n z)
    (d : D [n,r] Γ (represent p xs z)) (i : Fin m) (e : D [n,r] Γ (.eqN (xs i) y)) :
    D [n,r] Γ (represent p (port i xs y) z) := by
  have v : ∀ j, TermOK (n+1) (hole i xs j) := by
    intro j
    unfold hole port
    split
    · exact var0 n
    · exact raised (a _)
  have h : port i xs (xs i) = xs := by
    funext j
    unfold port
    split
    · rename_i q
      exact congrArg xs q.symm
    · rfl
  have l := plugged p i xs z (xs i)
  rw [h] at l
  rw [←l] at d
  rw [←plugged]
  exact e.subst _ (rep _ v (raised b)) d

def overlay (xs ys : Terms m) (k : Nat) : Terms m :=
  fun i => if i.val < k then ys i else xs i

def stage (b : TermOK n z) (d : D [n,r] Γ (represent p xs z))
    (u : ∀ i, D [n,r] Γ (.eqN (xs i) (ys i))) :
    (k : Nat) → k ≤ m → D [n,r] Γ (represent p (overlay xs ys k) z)
  | 0,_ => by
    rw [show overlay xs ys 0 = xs from funext fun _ => ite_eq_right (Nat.not_lt_zero _)]
    exact d
  | j+1,h => by
    let i : Fin m := ⟨j,h⟩
    have ok : ∀ t, TermOK n (overlay xs ys j t) := by
      intro t
      unfold overlay
      split
      · exact (u t).eq.2
      · exact (u t).eq.1
    have e : overlay xs ys j i = xs i := ite_eq_right (Nat.lt_irrefl _)
    have l : port i (overlay xs ys j) (ys i) = overlay xs ys (j+1) := by
      funext t
      unfold port overlay
      by_cases f : t = i
      · subst t
        simp [i]
      · have a : t.val ≠ j := fun a => f (Fin.ext a)
        rw [ite_eq_right f]
        split <;> split <;> first | rfl | omega
    rw [←l]
    exact replace ok b (stage b d u j (by omega)) i (e.symm ▸ u i)

def ports (b : TermOK n z) (d : D [n,r] Γ (represent p xs z))
    (u : ∀ i, D [n,r] Γ (.eqN (xs i) (ys i))) : D [n,r] Γ (represent p ys z) := by
  have l : overlay xs ys m = ys := funext fun i => ite_eq_left i.isLt
  exact l ▸ stage b d u m (Nat.le_refl m)

#print axioms ports

end Tile

end StockSponsor.Live.WOEditor
