import OperationalCommon.WOPin.StockSponsorLiveWOPin


/-!
**Search terms** · finite Stock proof for every PR composition head |
open all original result binders and use their ordered graph
hypotheses, including arity zero.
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

open Formula (exVec conjunction)
variable {p : PR m} {xs : Fin n → Nat} {v : Nat}

theorem inSlot (m : Nat) : TermOK (1+m) (.var m) := Formula.varOK (by omega)

theorem varShift (m : Nat) : Formula.shift m (.var 0) = NumTm.var m := by
  induction m with
  | zero => rfl
  | succ j u => simp [Formula.shift,u,NumTm.lift]

def get : (m : Nat) → {f : Fin m → Fm} → D c Γ (conjunction m f) →
    (i : Fin m) → D c Γ (f i)
  | 0,_,_,i => Fin.elim0 i
  | j+1,f,h,i =>
    let p : D c Γ (.and (f 0) (conjunction j (fun l => f l.succ))) := h
    Fin.cases (motive := fun e => D c Γ (f e)) p.left (fun l => get j p.right l) i

def packBack : (j : Nat) → {A : Fm} → D [1+j,0] [A] (.eqN (.var j) (numeral v)) →
    D [1,0] [exVec j A] (.eqN (.var 0) (numeral v))
  | 0,_,h => h
  | j+1,A,h => by
    apply packBack j (A := .ex .nat A)
    refine D.openEx (Γ := []) rfl rfl (eq (inSlot _) (num _ _)) ?_
    have l : (Fm.eqN (.var j) (numeral v)).lift .nat 0 =
        .eqN (.var (j+1)) (numeral v) := by
      change Fm.eqN ((NumTm.var j).lift 0) ((numeral v).lift 0) = _
      rw [lifted]
      simp [NumTm.lift]
    rw [l]
    exact h

theorem openOK (m : Nat) (v : (exVec m A).wf [1,0] = true) : A.wf [1+m,0] = true := by
  induction m generalizing A with
  | zero => exact v
  | succ m ih =>
    have u := ih (A := .ex .nat A) v
    exact (Bool.and_eq_true_iff.mp u).2

def bundle (p : PR m) (q : Fin m → PR n) (xs : Fin n → Nat) :=
  Fm.and (conjunction m (fun i => represent (q i) (quoteVec xs) (.var i)))
    (represent p (fun i => .var i) (.var m))

theorem compEq (p : PR m) (q : Fin m → PR n) (xs : Fin n → Nat) :
    represent (.comp p q) (quoteVec xs) (.var 0) = exVec m (bundle p q xs) := by
  rw [represent,varShift,shiftFixed]
  rfl

def compose {q : Fin m → PR n} {ys : Fin m → Nat}
    (a : ∀ i, Pin (q i) xs (ys i)) (b : Pin p ys v) : Pin (.comp p q) xs v := by
  apply pin
  rw [compEq]
  apply packBack m
  have u := rep (.comp p q) (inputs xs 1) (var0 0) (r := 0)
  rw [compEq] at u
  let t : D [1+m,0] [bundle p q xs]
      (.and (conjunction m fun i => represent (q i) (quoteVec xs) (.var i))
        (represent p (fun i => .var i) (.var m))) := D.ident (openOK m u)
  let e : ∀ i : Fin m, D [1+m,0] [bundle p q xs] (.eqN (.var i) (quoteVec ys i)) :=
    fun i => applyPin (a i) (Formula.varOK (by omega)) (get m t.left i)
  exact applyPin b (inSlot _) (ports (inSlot _) t.right e)

#print axioms packBack
#print axioms compose

end Tile

end StockSponsor.Live.WOEditor
