import OperationalCommon.WOTriple.StockSponsorLiveWOTriple


/-!
**Search terms** · truth and syntax of the actual left context.
No arbitrary-assumption oracle rule. Reads are forced only for
graph cells of the fresh real.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)


namespace Dialogue

open Model (holds add substFm term)
open Batch (Oracle)
open Names (numeral)

variable {k : Nat} {p : PR 2} {t u : Tree Nat} {D : Ctx} {q : Z3Source.Seq}
  {a : Fm} {U V : Rounds.InputSet}


structure Available (U : Rounds.InputSet) (a : Fm) : Prop where
  kind : Port a
  live : ∀ g, U g → holds (world g) a

theorem Available.weaken (h : Available U a) (e : ∀ g, V g → U g) :
    Available V a := ⟨h.kind,fun g m => h.live g (e g m)⟩

theorem left {b} (h : Available U (.and a b)) : Available U a := by
  refine ⟨?_,fun g u => (h.live g u).1⟩
  cases h.kind with
  | start => exact .total
  | entry u => contradiction

theorem useAll {s w} (h : Available U (.all s a)) (hw : Tm.has D s w = true) :
    Available U (a.subst s 0 w) := by
  refine ⟨?_,fun g u => (inst _ a hw).mpr (h.live g u _)⟩
  cases h.kind with
  | total =>
    cases w with
    | num m => exact port m
    | setVar => simp [Tm.has,Tm.ty] at hw
  | entry u => contradiction

theorem ask (h : Available U (.ex .nat a)) :
    member a = true ∧ ∃ n, ∀ x, Available (cell U n x) (a.subst .nat 0 (.num (numeral x))) := by
  cases h.kind with
  | ask n q p =>
    refine ⟨q,n,fun x => ⟨?_,?_⟩⟩
    · apply Port.entry
      cases a <;> first | rfl | contradiction
    · intro g m
      rw [←m.2]
      exact (atNumber _ _ _).mpr (p g)
  | entry u => contradiction

def Next (p : PR 2) (q : Z3Source.Seq) (t : Tree Nat) :=
  ∀ (U : Rounds.InputSet), Model.side (Available U) q.ant →
    ∀ {a : Fm}, q.suc = [.ex .nat a] → member a = false →
      (∀ w : NumTm, Wants p (a.subst .nat 0 (.num w))) → Reads p U t

theorem discharge (d : Normal k D q t) (v : Next p q t)
    (l : Model.side (Available U) q.ant) (r : q.suc = [a]) (w : Wants p a) :
    Reads p U t := by
  cases w with
  | static e =>
    apply Solved.reads
    apply e
    intro g h
    rcases q with ⟨xs,ys⟩
    change ys = _ at r
    subst ys
    exact one d _ fun a ha => (l a ha).live g h
  | next e j => exact v U l r e j

end Dialogue

end StockSponsor.Live.WOEditor
