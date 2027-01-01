import ParameterFreeReadersPhysical.Compiler
import GradedClocks.Internal.ApertureTierBudget

namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.Port
open Aperture.Tier
open Aperture.Pure
set_option autoImplicit false

abbrev Inferred (Γ : List Aperture.Tier.Ty) :=
  Sigma fun a : Aperture.Tier.Ty => Sigma fun m : T => Deriv Γ m a

/-- Infer an ordinary, genuinely typed grade-zero term from the final
named CPS tree. Frozen pool masks are checked separately by factor typing. -/
def inferFast (names : List Nat) (Γ : List Aperture.Tier.Ty) : IR → Option (Inferred Γ)
  | .var i a=>do
    let some k := findName i names | none
    if h : Γ[k]?=some a.view then
      some ⟨a.view,.var k,.var h⟩
    else none
  | .lam i a t=>do
    let ⟨b,m,e⟩ ← inferFast (i::names) (a.view::Γ) t
    some ⟨.arr a.view b,.lam m,.lam e⟩
  | .app f x=>do
    match ← inferFast names Γ f with
    | ⟨.arr u b,m,e⟩ => do
      let ⟨c,v,h⟩ ← inferFast names Γ x
      if q : c=u then
        pure ⟨b,.app m v,.app e (q ▸ h)⟩
      else none
    | _=>none
  | .gen _ t=>do
    let ⟨a,m,e⟩ ← inferFast names (Γ.map (rename (bump 0))) t
    some ⟨.all 0 a,m,.gen e⟩
  | .spec t a=>do
    match ← inferFast names Γ t with
    | ⟨.all j b,m,e⟩=>some ⟨inst j 0 a.view b,m,.spec a.view e⟩
    | _=>none
  | .port f=>do
    let ⟨a,m,e⟩ ← inferFast names Γ f
    if h : a=.arr Aperture.Tier.N .ground then
      some ⟨.ground,.q m,.q (h ▸ e)⟩
    else none
  | .endMark=>some ⟨.ground,.z,.z⟩
  | _=>none

def translated (t : IR) : IR :=
  let (u,seed) := (church t).run (t.maxName+1)
  ((cpsSeed u).run seed).1

def typedCompiledFast (t : IR) : Option (Sigma fun m : T=>Deriv [] m .ground) := do
  let ⟨a,m,h⟩ ← inferFast [] [] (translated t)
  if e : a=.ground then some ⟨m,e ▸ h⟩ else none

#print axioms typedCompiledFast
end ParameterFreeReaders.PhysicalPlacement
