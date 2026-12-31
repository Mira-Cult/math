import ParameterFreeReadersCoding.OracleForward
import ParameterFreeReadersCoding.OracleReverseCompiler
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (GraphParity graphAtom)
open Candidates (useSequent)
open Candidates.ND (Derives hyp)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def unaryRoot (F : Formula) (oracle : Nat) (W : Formula) (v : NTerm) : Formula :=
  (F.subst (fun _=>v)).replace oracle W

theorem unaryRootSubst (F : Formula) (oracle : Nat) (W : Formula) (v : NTerm) (σ : Nat→NTerm) :
    (unaryRoot F oracle W v).subst σ=unaryRoot F oracle (W.subst (subLift σ)) (v.subst σ) := by
  rw [unaryRoot,Formula.replaceSubst,Formula.subst_comp]; rfl

noncomputable def unaryRootTruth (parity : GraphParity truth) (eq oracle : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (F W : Formula) (hF : ∀ n∈F.free,n=0) (root : NTerm) :
    RootTruth B truth oracle W F (unaryRoot F oracle W root) root NTerm.var := by
  intro σ e
  let H:=unaryRoot F oracle W root
  let W':=W.subst (subLift σ)
  let v:=root.subst σ
  let G:=graphAtom pathSingletonPR [v] e
  let Γ:=[H.subst σ,G]
  change Derives B truth Γ (envEvalOracle F oracle W' e)
  have hd : Derives B truth Γ (unaryRoot F oracle W' v) := by
    rw [←unaryRootSubst]
    exact hyp List.mem_cons_self
  apply envEvalOracleFrom parity eq hEq F oracle e (fun _=>v) W' hd
  intro n hn
  have he:=hF n hn
  subst n
  apply useSequent [G] (pathSingletonLookup parity v e)
  intro p hp; have he:=List.mem_singleton.mp hp; subst p
  exact hyp (List.mem_cons_of_mem _ List.mem_cons_self)

noncomputable def unaryRootNonmember (parity : GraphParity truth) (i lt eq oracle : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (F W : Formula) (hF : ∀ n∈F.free,n=0) (hLow : oracleLower i oracle F)
    (hB : B.operator i=relationOperator i (oracleTableRel (analyticGood lt eq oracle F)))
    (hi : i<B.operators.length) (v r : NTerm) :
    Derives B truth [unaryRoot F oracle W v,graphAtom pathSingletonPR [v] r] (.row i r false) :=
  analyticNonmember parity i lt eq oracle hLt hEq W F _ hLow hB hi v r NTerm.var
    (unaryRootTruth parity eq oracle hEq F W hF v)

noncomputable def unaryRootReadback {i j lt eq oracle : Nat} {F : Formula}
    (b : OracleReverseBank B truth i j lt eq oracle F) (hF : ∀ n∈F.free,n=0) (r a : NTerm) :
    Derives B truth [.row i r false,graphAtom pathSingletonPR [a] r]
      (unaryRoot F oracle (canonicalOracle i lt b.rel r) a) := by
  let W:=canonicalOracle i lt b.rel r
  let Γ:=[.row i r false,graphAtom pathSingletonPR [a] r]
  apply envEvalOracleTo b.parity eq b.hEq F oracle r (fun _=>a) W (Γ:=Γ)
    (analyticRootTruth b r a)
  intro n hn
  have he:=hF n hn; subst n
  exact useSequent [graphAtom pathSingletonPR [a] r] (pathSingletonLookup b.parity a r)
    (fun p hp=>by have he:=List.mem_singleton.mp hp; subst p
                  exact hyp (List.mem_cons_of_mem _ List.mem_cons_self))

#print axioms unaryRootNonmember
#print axioms unaryRootReadback
end ParameterFreeReaders.Buchholz.ID.ND
