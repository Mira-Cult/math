import ArithmeticProofPlans.Source
import ArithmeticProofPlans.Intro
import ArithmeticProofPlans.Macro
import ArithmeticProofPlans.View
import ProofPlans.Shared

/-! Optional user-facing high-level proof-plan facade. Named goals are full
Stock Goal values. The exact original plan supplies the occurrence structure;
filling a shared plan expands typed evidence at each original hole. -/
namespace ProofPlans.Source

structure SharedPlan (g : Goal) where
  plan : Plan Checked g

def SharedPlan.named {g : Goal} (p : SharedPlan g) : List (Nat × Goal) :=
  p.plan.namedObligations

def SharedPlan.goals {g : Goal} (p : SharedPlan g) : List Goal :=
  p.plan.uniqueObligations

/-- The named user goals are precisely the types of the supplied proofs. -/
def SharedPlan.fill {g : Goal} (p : SharedPlan g)
    (proofs : Evidence Checked p.goals) : Checked g :=
  Plan.assembleShared Checked p.plan proofs

/-- Elaborate a high-level macro recipe and expose stable unique user goals. -/
def deriveShared (g : Goal) (r : MacroScript) : Option (SharedPlan g) :=
  (derive g r).map SharedPlan.mk

/-- Deterministic introduction pass with named residual obligations. -/
def introShared (depth : Nat) (g : Goal) : SharedPlan g :=
  ⟨introPlan depth g⟩

theorem sharedSound {g : Goal} (p : SharedPlan g) (e : Evidence Checked p.goals) :
    Z3Source.infer g.ctx (p.fill e).val = some g.seq := (p.fill e).property

/-- Refactor an existing source tree into rule labels and selected holes.
    This is a structural transformation, not proof search. No complete old
    proof appears in a literal recipe leaf. -/
structure Abstracted where
  script : MacroScript
  sites : List Z3Source.Site

def abstractAt (requested : List Z3Source.Site) :
    Nat → Z3Source.Site → Z3Source.Pf → Option Abstracted
  | 0, _, _ => none
  | n+1, path, p =>
      if path ∈ requested then some ⟨.hole,[path]⟩
      else
        let r := MacroAction.primitive (Action.ofPf p)
        match children p with
        | [] => some ⟨.close r,[]⟩
        | [a] => do
            let u ← abstractAt requested n (path++[0]) a
            pure ⟨.unary r u.script,u.sites⟩
        | [a,b] => do
            let l ← abstractAt requested n (path++[0]) a
            let u ← abstractAt requested n (path++[1]) b
            pure ⟨.binary r l.script u.script,l.sites++u.sites⟩
        | _ => none

/-- Reject unknown, duplicate or hidden-under-another-hole paths rather than
silently dropping a requested obligation. The returned recipe still has to
be elaborated against the real goal using deriveShared. -/
def abstractRecipe (fuel : Nat) (sites : List Z3Source.Site)
    (p : Z3Source.Pf) : Option MacroScript := do
  let v ← abstractAt sites fuel [] p
  if sites.length = v.sites.length && sites.all (fun s => v.sites.contains s) &&
      v.sites.all (fun s => sites.contains s) then
    pure v.script
  else none

#print axioms sharedSound
end ProofPlans.Source
