import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleRootCorrect
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.EnvEvalOracleReady
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
variable {B : Bank} {history : PR 2} {op : PR 3}
noncomputable def unaryRootTruthR (parity : GraphParity (runtimeTruth history op)) (oracle : Nat)
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y) (F W : Formula) (hF : ∀ n∈F.free,n=0) (root : NTerm) :
    ReadyRootTruth B history op oracle W F (unaryRoot F oracle W root) root NTerm.var := by
  intro σ e
  let H:=unaryRoot F oracle W root
  let W':=W.subst (subLift σ)
  let v:=root.subst σ
  let G:=graphAtom pathSingletonPR [v] e
  let Γ:=[H.subst σ,G]
  change ReadyProof.D B history op Γ (envEvalOracle F oracle W' e)
  have hd : ReadyProof.D B history op Γ (unaryRoot F oracle W' v) := by
    rw [←unaryRootSubst]
    exact ReadyProof.hyp List.mem_cons_self
  have lookup : ∀ n∈F.free,ReadyProof.D B history op Γ (graphAtom pathLookupPR [e,.num n] v) := by
    intro n hn
    have he:=hF n hn
    subst n
    apply ReadyProof.useSequent [G] ⟨pathSingletonLookup parity v e,by apply PRAReady.pathSingletonLookup⟩
    intro q hq
    have he:=List.mem_singleton.mp hq;subst q
    exact ReadyProof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨envEvalOracleFrom parity eqSymbol hEq F oracle e (fun _=>v) W' hd.val (fun n hn=>(lookup n hn).val),?_⟩
  apply PRAReady.envEvalOracleFrom
  · exact hd.property
  · intro n hn; exact (lookup n hn).property
#print axioms unaryRootTruthR
end ParameterFreeReaders.Buchholz.ID.ND
