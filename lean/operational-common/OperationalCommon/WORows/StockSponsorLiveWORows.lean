import OperationalCommon.WOFrozen.StockSponsorLiveWOFrozen


/-!
**Search terms** · finite guard for the impredicative recursive graph |
constrain each requested row by number, leave all other rows free.
This table is built during the terminal operation.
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

def row (j v : Nat) (t : NumTm) : Fm :=
  .all .nat (.imp (.eqN (t.lift 0) (tag (numeral j) (.var 0))) (.eqN (.var 0) (numeral v)))

def table (a : Nat → Nat) : Nat → NumTm → Fm
  | 0,t => row 0 (a 0) t
  | j+1,t => .and (row (j+1) (a (j+1)) t) (table a j t)

def spec (a : Nat → Nat) (l : Nat) := specFormula .nat (table a l (.var 0))

theorem rowFits (j v : Nat) (h : TermOK n t) : (row j v t).wf [n,r] = true :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
    ⟨eq (raised h) (validTag (num _ _) (var0 _)) (r := r),eq (var0 _) (num _ _) (r := r)⟩⟩

theorem tableFits (a : Nat → Nat) (l : Nat) (h : TermOK n t) : (table a l t).wf [n,r] = true := by
  induction l with
  | zero => exact rowFits _ _ h
  | succ l ih => exact Bool.and_eq_true_iff.mpr ⟨rowFits _ _ h (r := r),ih⟩

theorem specFits (a : Nat → Nat) (l n : Nat) : (spec a l).wf [n,1] = true := by
  have w : (table a l (.var 0)).wf [1,0] = true := tableFits _ _ (var0 _)
  apply growNumbers
  have f : D [0,0] [] (compFormula .nat (table a l (.var 0))) :=
    ⟨.comp .nat (table a l (.var 0)),by rw [infer]; exact ite_eq_left (Bool.and_eq_true_iff.mpr ⟨rfl,w⟩)⟩
  exact (Bool.and_eq_true_iff.mp f.fits).2

theorem upSpec (a : Nat → Nat) (l : Nat) : up .nat [spec a l] = [spec a l] :=
  congrArg (fun f => [f]) (liftedNat (specFits a l 0))

theorem specialise (l : Nat) (a : Nat → Nat) (t : NumTm) :
    fill 0 t (table a l (.var 0)) = table a l t := by
  have z (j v : Nat) : fill 0 t (row j v (.var 0)) = row j v t := by
    change Fm.all .nat (.imp (.eqN (t.lift 0)
      (tag (NumTm.subst 1 (t.lift 0) (numeral j)) (.var 0)))
        (.eqN (.var 0) (NumTm.subst 1 (t.lift 0) (numeral v)))) = _
    rw [filled,filled]
    rfl
  induction l with
  | zero => exact z _ _
  | succ l ih => rw [table,Names.fillBoth,z,ih,table]

def D.specAt (p : D [n,1] Γ (spec a l)) (h : TermOK n t) :
    D [n,1] Γ (.iff (.memN t 0) (table a l t)) := by
  let b := table a l (.var 0)
  have z : b.wf [1,0] = true := tableFits _ _ (var0 0)
  change D [n,1] Γ (.all .nat (.iff (.memN (.var 0) 0) (b.lift .real 0))) at p
  rw [liftedReal z] at p
  have q := p.numAt h
  change D [n,1] Γ (.iff (.memN t 0) (fill 0 t (table a l (.var 0)))) at q
  rwa [specialise] at q

def across (a : Nat → Nat) (t : NumTm) : (l : Nat) →
    (∀ j, j ≤ l → D c Γ (row j (a j) t)) → D c Γ (table a l t)
  | 0,h => h 0 (by omega)
  | l+1,h => (h _ (Nat.le_refl _)).pair (across a t l fun j v => h j (by omega))

def atIndex : (l : Nat) → D c Γ (table a l t) → (j : Nat) → j ≤ l → D c Γ (row j (a j) t)
  | 0,h,0,_ => h
  | 0,_,_+1,l => (Nat.not_succ_le_zero _ l).elim
  | l+1,h,j,u => by
    rw [table] at h
    exact if b : j = l+1 then b.symm ▸ h.left else atIndex l h.right j (by omega)

#print axioms D.specAt
#print axioms atIndex

end Tile

end StockSponsor.Live.WOEditor
