import PRAL2Bridge.PRPredicateRoster
import L2Logic.PRProjectionRelations

/-! A heterogeneous arity roster of PR predicates, projected into a
common numeric context. Literal proof obligations are checked through
the existing graph and PRA transfer interfaces. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge Aperture.PRA
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

structure ProjectedCheck (n:Nat) where
  arity:Nat
  program:PR arity
  indices:Fin arity→Fin n

def ProjectedCheck.expr {n:Nat}(p:ProjectedCheck n):PR n:=projectPR p.program p.indices
def ProjectedCheck.value {n:Nat}{M:Type}[Ops M](p:ProjectedCheck n)(xs:Fin n→M):M:=
  eval p.program (fun i=>xs (p.indices i))
def ProjectedCheck.formula {n:Nat}(p:ProjectedCheck n)(ts:Fin n→Term):L2Logic.L2.Form:=
  graph p.program (fun i=>ts (p.indices i)) (.num 1)

theorem ProjectedCheck.evalEq {n:Nat}{M:Type}[Ops M][Model M](p:ProjectedCheck n)(xs:Fin n→M):
    eval p.expr xs=p.value xs:=by
  unfold ProjectedCheck.expr ProjectedCheck.value projectPR
  rw [Equations.comp]
  congr 1
  funext i;rw [Equations.proj]

theorem projectedRoster {n:Nat}(fs:List (ProjectedCheck n))(g:ProjectedCheck n)
    (law:∀ (M:Type)[Ops M][Model M],∀ xs:Fin n→M,
      (∀ f∈fs,f.value xs=O)→g.value xs=O)
    (ts:Fin n→Term)(hs:∀ f∈fs,D T Γ (f.formula ts)):
    D T Γ (g.formula ts):=by
  have d:=graphFromModelPredicateRoster (T:=T) (Γ:=Γ) (fs.map ProjectedCheck.expr) g.expr
    (by
      intro M _ _ xs h
      rw [g.evalEq]
      apply law M xs
      intro f hf
      have q:=h f.expr (List.mem_map.mpr ⟨f,hf,rfl⟩)
      rwa [f.evalEq] at q) ts
    (by
      intro e he
      obtain ⟨f,hf,rfl⟩:=List.mem_map.mp he
      exact (projectGraphRead f.program f.indices ts _).mpr (hs f hf))
  exact (projectGraphRead g.program g.indices ts _).mp d

def projected {n k:Nat}(p:PR k)(idx:Fin k→Fin n):ProjectedCheck n:=⟨k,p,idx⟩

#print axioms projectedRoster
end L2Logic.ACA0.Context
