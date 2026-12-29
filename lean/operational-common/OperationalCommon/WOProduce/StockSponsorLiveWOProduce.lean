import OperationalCommon.WOEngine.StockSponsorLiveWOEngine


/-!
**Search terms** · effective terminal arithmetic macro | actual finite Stock
proof of the negative numeral instance, then the original two records
and three existential introductions. Successful comparisons return none.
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

def input (x y : Nat) := cons y (cons x Fin.elim0)

theorem written (p : PR 2) (x y : Nat) :
    Names.relation p (numeral y) (numeral x) = represent p (quoteVec (input x y)) (numeral 1) := by
  have h : quoteVec Fin.elim0 = Fin.elim0 := funext fun j => Fin.elim0 j
  rw [input,Names.quoteCons,Names.quoteCons,h]
  rfl

def deny {p : PR 2} {x y : Nat} (h : Answer p (input x y)) (e : h.value ≠ 1) :
    D [0,0] [] (negated p x y) := by
  unfold negated
  rw [written]
  let u := D.ident (rep p (inputs (input x y) 0) (num 0 1) (r := 0))
  exact (applyPin h.bound (num _ _) u).contradict (different u.room 1 h.value (Ne.symm e))

def returnProof {p : PR 2} {x y : Nat} (h : Answer p (input x y)) : Option Pf :=
  if e : h.value = 1 then none else some (deny h e).proof

def arithmetic (p : PR 2) (x y : Nat) := returnProof (x := x) (y := y) (engine p (input x y))

def emitProof (p : PR 2) (n x y : Nat) := (arithmetic p x y).map (close p n x y)

theorem arithmeticNone (p : PR 2) (x y : Nat) :
    arithmetic p x y = none ↔ test p y x = 1 := by
  unfold arithmetic returnProof
  split
  · rename_i e
    rw [(engine p (input x y)).correct] at e
    exact ⟨fun _ => e,fun _ => rfl⟩
  · rename_i e
    rw [(engine p (input x y)).correct] at e
    exact ⟨fun h => by contradiction,fun h => (e h).elim⟩

theorem checked {p : PR 2} {x y : Nat} {q : Pf} (g : 2 ≤ k)
    (h : arithmetic p x y = some q) :
    test p y x ≠ 1 ∧ infer (Ctx.empty k) q = some ⟨[],[negated p x y]⟩ := by
  have b : test p y x ≠ 1 := fun e => by rw [(arithmeticNone p x y).mpr e] at h; contradiction
  unfold arithmetic returnProof at h
  split at h
  · contradiction
  · rename_i e
    cases h
    exact ⟨b,(deny _ e).any g⟩

theorem terminal (g : 2 ≤ k) (p : PR 2) (n x y : Nat) (bad : test p y x ≠ 1) :
    ∃ q, arithmetic p x y = some q ∧ infer (Ctx.empty k) q = some ⟨[],[negated p x y]⟩ ∧
      emitProof p n x y = some (close p n x y q) ∧
      infer (context k) (close p n x y q) = some ⟨point n x y,[output p]⟩ := by
  cases e : arithmetic p x y with
  | none => exact (bad ((arithmeticNone _ _ _).mp e)).elim
  | some q =>
    have u := (checked g e).2
    exact ⟨q,rfl,u,by rw [emitProof,e]; rfl,closeOK g _ _ _ _ u⟩

#print axioms arithmetic
#print axioms checked
#print axioms terminal

end Tile

end StockSponsor.Live.WOEditor
