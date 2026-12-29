import OperationalCommon.WOQueries.StockSponsorLiveWOQueries


/-!
**Search terms** · witness uniformity before the first conjunction right.
Arbitrary term witnesses have fixed numerical values in the stream
environment, even with several intervening queries.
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


inductive Wants (p : PR 2) : Fm → Prop where
  | static {a : Fm} : (∀ U : Rounds.InputSet, (∀ g, U g → holds (world g) a) → Solved p U) →
      Wants p a
  | next {a : Fm} : member a = false →
      (∀ w : NumTm, Wants p (a.subst .nat 0 (.num w))) → Wants p (.ex .nat a)

theorem extract (g : Oracle) (p : PR 2) (n x y : Nat)
    (h : holds (Model.bind (Model.bind (Model.bind (world g) .nat n) .nat x) .nat y) (matrix p)) :
    g n = x ∧ g (n+1) = y ∧ test p y x ≠ 1 := by
  let ρ := Model.bind (Model.bind (Model.bind (world g) .nat n) .nat x) .nat y
  change entries g (Formula.pair n x) ∧ entries g (Formula.pair (n+1) y) ∧
    ¬holds ρ (Formula.formula p) at h
  refine ⟨item h.1,item h.2.1,?_⟩
  have a : Model.Agree (Formula.formula p) := Model.represent _ _ _
  exact fun b => h.2.2 ((a ρ).mpr ((Formula.formulaSpec p _ _).mpr b))

theorem shift (ρ : Model.Env) (i : Nat) (w : NumTm) (a : Fm) (x : Nat) :
    holds (Model.bind ρ .nat x) (a.subst .nat (i+1) (.num (w.lift 0))) ↔
      holds (Model.bind (Model.ins ρ .nat i (Formula.num (ρ .nat) w)) .nat x) a := by
  have e := Model.commute ρ .nat .nat i (Formula.num (ρ .nat) w) x
  rw [substFm _ .nat (i+1) a (.num (w.lift 0)) rfl]
  have d : term (Model.bind ρ .nat x) .nat (.num (w.lift 0)) =
      Formula.num (ρ .nat) w := Model.numLift _ _ _ _
  rw [d,←e]
  rfl

theorem shift₂ (ρ : Model.Env) (n : NumTm) (a : Fm) (x y : Nat) :
    holds (Model.bind (Model.bind ρ .nat x) .nat y)
      (a.subst .nat 2 (.num ((n.lift 0).lift 0))) ↔
      holds (Model.bind (Model.bind (Model.bind ρ .nat (Formula.num (ρ .nat) n)) .nat x) .nat y) a := by
  rw [shift _ 1 (n.lift 0) _ y]
  have d : Formula.num ((Model.bind ρ .nat x) .nat) (n.lift 0) =
      Formula.num (ρ .nat) n := Model.numLift _ _ _ _
  rw [d]
  exact iff_of_eq (congrArg (fun τ => holds (Model.bind τ .nat y) a)
    (Model.commute ρ .nat .nat 0 (Formula.num (ρ .nat) n) x))

theorem goal (p : PR 2) : Wants p (output p) := by
  apply Wants.next rfl
  intro n
  apply Wants.next rfl
  intro x
  apply Wants.next rfl
  intro y
  apply Wants.static
  intro U h
  refine ⟨address n,address x,address y,?_⟩
  intro g m
  let a := (matrix p).subst .nat 2 (.num ((n.lift 0).lift 0))
  have hy := (substFm (world g) .nat 0 (a.subst .nat 1 (.num (x.lift 0))) (.num y) rfl).mp (h g m)
  have hx := (shift (world g) 0 x a (address y)).mp hy
  have hn := (shift₂ (world g) n (matrix p) (address x) (address y)).mp hx
  exact extract g p (address n) (address x) (address y) hn

end Dialogue

end StockSponsor.Live.WOEditor
