import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativePRGraphRoster
import L2Logic.RelationMembership

set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.CodedOmega L2Logic.L2 L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls
open Aperture.Bridge Aperture.Code
open Aperture.PRA.Object (pairProgram fiberTest)
open OrdinalProperties.Goodstein.Coded (v2)
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem fiberAtVar (f:PR 2)(n:Term)(X x z:Nat)
    (h:D T Γ (fiberSpec f n X x))(fresh:x∉n.vars)
    (safe:z∉boundNums (.iff (.mem (.var x) X) (graph (fiberTest f) (v2 (.var x) n) (.num 1)))) :
    D T Γ (.mem (.var z) X) ↔ D T Γ (graph (fiberTest f) (v2 (.var z) n) (.num 1)):=by
  let A:=L2.Form.mem (.var x) X
  let B:=graph (fiberTest f) (v2 (.var x) n) (.num 1)
  have hsafe:=safeVarOfNoBind x z (.iff A B) safe
  have h' := all0Elim h (.var z) hsafe
  have hB:SafeSubst0 x (.var z) B:=by
    simpa [L2.Form.iff,L2.Form.and,SafeSubst0] using hsafe.1.2
  have g:=graphSubstDerives (T:=T) (Γ:=Γ) (fiberTest f) (v2 (.var x) n) (.num 1) x (.var z) hB
  have eq : (fun i=>(v2 (.var x) n i).subst x (.var z))=v2 (.var z) n:=by
    funext i
    exact Fin.cases (by simp [v2,Term.subst]) (fun j=>Fin.cases (term_subst_of_not_mem _ _ _ fresh) (fun k=>Fin.elim0 k) j) i
  rw [eq] at g
  have eq1:(Term.num 1).subst x (.var z)=Term.num 1:=by rfl
  rw [eq1] at g
  change D T Γ (.iff (A.subst0 x (.var z)) (B.subst0 x (.var z))) at h'
  simp only [A,L2Logic.L2.Form.subst0,Term.subst,ite_true] at h'
  exact ⟨fun d=>g.mp (mp ((under T Γ).iff_mp h') d),fun d=>mp ((under T Γ).iff_mpr h') (g.mpr d)⟩

def prGraphMember (X:Nat)(i u:Term):L2.Form := (Relation.mem X pairProgram).compile (v2 i u)

theorem fiberMember (f:PR 2)(n i u:Term)(X x:Nat)
    (spec:D T Γ (fiberSpec f n X x))(fresh:x∉n.vars):
    D T Γ (prGraphMember X i u)↔D T Γ (graph f (v2 n i) u):=by
  let B:=L2.Form.iff (.mem (.var x) X) (graph (fiberTest f) (v2 (.var x) n) (.num 1))
  constructor
  · intro h
    apply withGraphValue pairProgram (v2 i u) _ (boundNums B)
    intro z hz p
    let Δ:=Γ++[graph pairProgram (v2 i u) (.var z)]
    let ρ:Nat→Term:=fun k=>if k=0 then i else if k=1 then u else if k=2 then .var z else n
    have ext:∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
    have mem := (memCompileValue pairProgram (v2 i u) X (.var z) p).mp (weaken h ext)
    have fib := (fiberAtVar f n X x z (weaken spec ext) fresh hz).mp mem
    exact (fiberPairGraph f ρ p).mpr fib
  · intro h
    apply withGraphValue pairProgram (v2 i u) _ (boundNums B)
    intro z hz p
    let Δ:=Γ++[graph pairProgram (v2 i u) (.var z)]
    let ρ:Nat→Term:=fun k=>if k=0 then i else if k=1 then u else if k=2 then .var z else n
    have ext:∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
    have fib := (fiberPairGraph f ρ p).mp (weaken h ext)
    have mem := (fiberAtVar f n X x z (weaken spec ext) fresh hz).mpr fib
    exact (memCompileValue pairProgram (v2 i u) X (.var z) p).mpr mem

#print axioms fiberMember
end L2Logic.ACA0.Context
