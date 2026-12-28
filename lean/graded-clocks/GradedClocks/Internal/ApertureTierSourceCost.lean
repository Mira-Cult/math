import GradedClocks.Internal.ApertureTierCharge
import GradedClocks.Internal.ApertureTierReader

/-! Factor the online reader into a library constant and an exact charge
computed compositionally on the original oracle derivation. -/
namespace Aperture.Tier.Native.Ask
open Meter
open Pure.Online (Library Test Read Reply forceTyped readTyped)
open F3 (annotation)
variable {e : Test} {g h : Nat} {Γ : List Ty} {a : Ty} {m : Pure.S}
variable (c : Bool)

theorem polymorphic (d : CBV g Γ m a) (l : g ≤ h) :
    keep c (widen l d) = keep c d := by
  induction d with
  | var e => simp only [widen,keepVar]
  | lam d ih => rw [widen,keepLam,keepLam,ih]
  | app p q i j => rw [widen,keepApp,keepApp,i,j]
  | draw => rw [widen]; cases c <;> rfl
  | gen v d ih => rw [widen,keepGen,keepGen,ih]
  | spec x jg d ih => rw [widen,keepSpec,keepSpec,ih]

theorem liftLibrary {Δ v b} (one : 1 ≤ g) (d : Pure.CBV Δ v b) :
    keep c (embed one d) = keep c (embed (Nat.le_refl 1) d) := by
  induction d with
  | var => rw [embed,embed]; rfl
  | lam d ih => simp only [embed]; erw [keepLam,keepLam,ih]
  | app p q i j => simp only [embed]; erw [keepApp,keepApp,i,j]; rfl
  | draw => rw [embed,embed]; cases c <;> rfl
  | gen v d ih =>
    simp only [embed]
    erw [keepGen,keepGen]
    erw [keepErase,keepErase]
    · rw [ih]
    all_goals first | rfl | exact (F3.context _ _).symm
  | spec x d ih =>
    simp only [embed]
    erw [keepErase,keepErase]
    · erw [keepSpec,keepSpec,ih]; rfl
    all_goals first | rfl | exact (F3.specialized _ _).symm

def libraryCost (L : Library e) := max (wrk c (.arr (annotation Read) I))
  (max (keep c (embed (Nat.le_refl 1) (L.empty.typed [Read])))
    (max (keep c (embed (Nat.le_refl 1) (forceTyped L)))
      (keep c (embed (Nat.le_refl 1) (readTyped L [])))))

theorem direct (L : Library e) (w : Source g) :
    finalScore c (w.readerTyped L) = max (libraryCost c L) (charge c w.typed false) := by
  unfold Source.readerTyped
  erw [outer,keepLam,keepApp,keepApp,polymorphic,(measure c w.typed).code]
  erw [liftLibrary c (Nat.le_max_left _ _) (L.empty.typed [Read]),
    liftLibrary c (Nat.le_max_left _ _) (forceTyped L),
    liftLibrary c (Nat.le_max_left _ _) (readTyped L [])]
  simp only [libraryCost,Nat.max_assoc,Nat.max_comm,Nat.max_left_comm]

def launch (L : Library e) (w : Source g) :=
  (max (libraryCost true L) (charge true w.typed false),
   3 * max (libraryCost false L) (charge false w.typed false) + 6)

theorem directIndex (L : Library e) (w : Source g) :
    (Factor.used (lower L w).proof, width L w) = launch L w := by
  rw [indexEq,index,launch,Meter.width,direct,direct]

end Aperture.Tier.Native.Ask
