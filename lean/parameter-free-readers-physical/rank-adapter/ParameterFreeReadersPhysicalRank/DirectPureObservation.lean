import ParameterFreeReadersPhysicalRank.DirectPureSemantics
import ParameterFreeReadersRank.VeblenWitness.ActualQueryTree
namespace ParameterFreeReaders.VeblenWitness.DirectPure
open Aperture.Pure
set_option autoImplicit false
local infixl:65 " ⊙ " => T.app
local notation "λ" t => T.lam t
local notation "v[" i "]" => T.var i

/-- In head-normal execution a successor asks before exposing its
predecessor. A limit asks before choosing its branch. No preparatory
fold can introduce a query. -/
def Observes : Rel OShape where
  holds t m := Sees m t.queryTree
  expand e h := .beta e h

def obsSucc : T := λ (T.q (λ v[1]))
def obsLim : T := λ (T.q v[0])
def observeO : T := λ (fold v[0] T.z obsSucc obsLim)

theorem obsZero (ρ : Env) : Observes .zero (sub ρ T.z) := Sees.stop

theorem obsSuccRep (ρ : Env) : Fn Observes Observes OShape.succ (sub ρ obsSucc) := by
  apply lamFn
  intro t m h
  apply Sees.ask
  intro n
  exact .beta (Aperture.Tier.contract (Aperture.Pure.extend m ρ) v[1] (church n)) h

theorem obsLimRep (ρ : Env) : Fn (Fn Num Observes) Observes OShape.lim (sub ρ obsLim) := by
  apply lamFn
  intro f m h
  apply Sees.ask
  intro n
  exact h n (church n) (rawNum n)

theorem observeRep (ρ : Env) : Fn Ord Observes id (sub ρ observeO) := by
  apply lamFn
  intro t m h
  let e := Aperture.Pure.extend m ρ
  have hh := h OShape Observes .zero .succ .lim (sub e T.z) (sub e obsSucc) (sub e obsLim)
    (obsZero e) (obsSuccRep e) (obsLimRep e)
  rw [OShape.foldSelf] at hh
  exact hh

def gammaPure : T := observeO ⊙ gammaO
def gammaSuccPure : T := observeO ⊙ gammaSuccO

theorem gammaSees : Sees gammaPure gammaShape.queryTree := by
  have h := observeRep T.var gammaShape _ (gammaOrd T.var)
  simpa [gammaPure,subId,Observes] using h

theorem gammaSuccSees : Sees gammaSuccPure (OShape.succ gammaShape).queryTree := by
  have h := observeRep T.var (.succ gammaShape) _ (gammaSuccOrd T.var)
  simpa [gammaSuccPure,subId,Observes] using h

#print axioms gammaSees
#print axioms gammaSuccSees
end ParameterFreeReaders.VeblenWitness.DirectPure
