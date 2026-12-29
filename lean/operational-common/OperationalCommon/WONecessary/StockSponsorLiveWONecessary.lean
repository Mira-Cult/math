import OperationalCommon.WOWidth.StockSponsorLiveWOWidth


/-!
**Search terms** · intrinsic grade and width requirements certify actual
source strength for any Stock proof of the same sentence, even at
other ambient orders. Finite-grade inclusion alone gives no such result.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source
open Aperture.Graded
open Aperture.Graded.Realize (Shows)
open Aperture.KB (Word)
open StockSponsor.Graph (follow Legal)
open StockSponsor.Graph.Numeric (yes)
open Aperture.Graded.Wide (literal literalOrder)

namespace Machine

variable {k g d K : Nat} {i : Target.Input k} {b : Graded.Raw.Body g d}

open Tree

def Needs (k w : Nat) (t : Tree Nat) (p : PR 2) : Prop :=
  Rounds.Forces p (avoid k w t) ∧
  ∀ {A : Type} {s : Tree A}, Rounds.Wins (test p) (fun _ => True) s →
    ∀ {j d : Nat} {pulse : Bool}, s ≼ Graded.cap j d pulse → k-2 ≤ j

variable {l w : Nat} {t : Tree Nat} {p : PR 2}

theorem actualBound (i : Target.Input k) :
    Target.tree i false ≼ Graded.cap (grade i) (width i) false := by
  unfold grade width
  rw [Target.gradeEq]
  exact (Target.funded i).2.2 false

theorem Needs.minimal (n : Needs k w t p) (j : Target.Input l) (e : j.code = p) :
    k ≤ l ∧ k-2 ≤ grade j ∧ (grade j ≤ k-2 → w < width j) := by
  have h := Rounds.pays j
  rw [e] at h
  have q := n.2 h (actualBound j)
  have a := gradeOK j
  have b := Tier.Native.Ask.Static.twoSorts j
  exact ⟨by omega,q,fun z => required n.1 h z (actualBound j)⟩

theorem Needs.same (n : Needs k w t i.code) : grade i = k-2 ∧ w < width i := by
  obtain ⟨_,a,b⟩ := n.minimal i rfl
  exact ⟨Nat.le_antisymm (gradeOK i) a,b (gradeOK i)⟩

theorem Needs.refute (n : Needs k w t p) (h : l < k) (q : Pf) :
    infer (Ctx.empty l) q ≠ some ⟨[],[sentence p]⟩ :=
  fun a => Nat.not_le.mpr h (n.minimal ⟨p,q,a⟩ rfl).1

theorem Needs.real (n : Needs k w t i.code) :
    Rounds.Forces i.code t ∧ Rounds.Hard i.code t :=
  ⟨rejectSmaller n.1,Rounds.Forces.hard (rejectSmaller n.1)⟩

end Machine

end StockSponsor.Live.WOEditor
