import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyReverseCompiler
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadySingletonOracle
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleForward
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open Candidates.ND (imp)
variable {B : Bank} {history : PR 2} {op : PR 3} {i j oracle : Nat} {F : Formula}
noncomputable def unaryRootReadbackR (b : ReadyOracleReverseBank B history op i j oracle F) (hF : ∀ n∈F.free,n=0) (r a : NTerm) :
    ReadyProof.D B history op [.row i r false,graphAtom pathSingletonPR [a] r]
      (unaryRoot F oracle (canonicalOracle i ltSymbol b.rel r) a) := by
  let W:=canonicalOracle i ltSymbol b.rel r
  let Γ:=[.row i r false,graphAtom pathSingletonPR [a] r]
  let d:=analyticRootTruthR b r a
  have lookup : ∀ n∈F.free,ReadyProof.D B history op Γ (graphAtom pathLookupPR [r,.num n] a) := by
    intro n hn
    have he:=hF n hn; subst n
    exact ReadyProof.useSequent [graphAtom pathSingletonPR [a] r] ⟨pathSingletonLookup b.parity a r,by apply PRAReady.pathSingletonLookup⟩
      (fun q hq=>by have he:=List.mem_singleton.mp hq; subst q; exact ReadyProof.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨envEvalOracleTo b.parity eqSymbol b.hEq F oracle r (fun _=>a) W d.val (fun n hn=>(lookup n hn).val),?_⟩
  apply PRAReady.envEvalOracleTo
  · exact d.property
  · intro n hn; exact (lookup n hn).property
noncomputable def replaceUnderR (j : Nat) (F H W V : Formula)
    (h : OracleUnder B (runtimeTruth history op) H W V) (hr : h.ready history op) :
    ReadyProof.D B history op [H,F.replace j W] (F.replace j V) :=
  ⟨replaceUnder j F H W V h,replaceUnder_ready j F H W V h hr⟩

def analyticNameReadR (i : Nat) (v r : NTerm) {Γ : Sequent}
    (hM : ReadyProof.D B history op Γ ((analyticName i).at v))
    (hG : ReadyProof.D B history op Γ (graphAtom pathSingletonPR [v] r)) :
    ReadyProof.D B history op Γ (.row i r true) := by
  rw [analyticNameAt] at hM
  have d:=ReadyProof.allElim r hM
  simp only [Formula.at,imp,Formula.subst,Formula.neg_subst,graphSubst,List.map_cons,List.map_nil,shiftCancel] at d
  exact ReadyProof.impElim d hG

/-- Complete actual source soundness of a member against any supplied
arithmetic oracle witness for the unary template. -/
noncomputable def analyticMemberSoundR (parity : GraphParity (runtimeTruth history op)) (i oracle : Nat)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (F W : Formula) (hF : ∀ n∈F.free,n=0) (hLow : oracleLower i oracle F)
    (hB : B.operator i=relationOperator i (oracleTableRel (analyticGood ltSymbol eqSymbol oracle F)))
    (hi : i<B.operators.length) (v : NTerm) (Q : Formula) :
    ReadyProof.D B history op [(analyticName i).at v,unaryRoot F oracle W v] Q := by
  apply withGraphR parity pathSingletonPR [v] rfl
  let v₁:=v.rename Nat.succ
  let G:=graphAtom pathSingletonPR [v₁] (.var 0)
  let Γ:=[G,((analyticName i).at v).rename Nat.succ,(unaryRoot F oracle W v).rename Nat.succ]
  change ReadyProof.D B history op Γ (Q.rename Nat.succ)
  have hM : ReadyProof.D B history op Γ ((analyticName i).at v₁) := by
    have e : ((analyticName i).at v).rename Nat.succ=(analyticName i).at v₁ := by
      rw [analyticNameAt,analyticNameAt]
      simp only [Formula.rename,imp,Formula.neg_rename,graphRename,List.map_cons,List.map_nil]
      cases v <;> rfl
    rw [←e]
    exact ReadyProof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  have hG : ReadyProof.D B history op Γ G:=ReadyProof.hyp List.mem_cons_self
  have hm:=analyticNameReadR i v₁ (.var 0) hM hG
  have hW : ReadyProof.D B history op Γ (unaryRoot F oracle W.shiftParams v₁) := by
    have h : (unaryRoot F oracle W v).rename Nat.succ=unaryRoot F oracle W.shiftParams v₁ := by
      rw [Formula.rename_as_subst,unaryRootSubst,←NTerm.rename_as_subst]
      have h : subLift (NTerm.var ∘ Nat.succ)=NTerm.var ∘ renLift Nat.succ:=by funext i; cases i <;> rfl
      rw [h,←Formula.rename_as_subst]; rfl
    rw [←h]
    exact ReadyProof.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hb:=useTwoR (unaryRootNonmemberR parity i oracle hLt hEq F W.shiftParams hF hLow hB hi v₁ (.var 0)) hW hG
  exact ReadyProof.contradiction hm hb

/-- Complete actual source extraction of the canonical witness from
failure of the named candidate. This uses the definitive table and
conditional source congruence, not a global truth predicate. -/
noncomputable def analyticMemberCompleteR {i j oracle : Nat} {F : Formula}
    (b : ReadyOracleReverseBank B history op i j oracle F) (hF : ∀ n∈F.free,n=0) (v : NTerm) :
    ReadyProof.D B history op [((analyticName i).at v).neg] (unaryRoot F oracle (singletonOracle i ltSymbol b.rel v) v) := by
  let P:=Formula.conj (graphAtom pathSingletonPR [v.rename Nat.succ] (.var 0)) (.row i (.var 0) false)
  have d : ReadyProof.D B history op [((analyticName i).at v).neg] (.ex P) := by
    rw [analyticNameAt]
    change ReadyProof.D B history op [.ex P] (.ex P)
    exact ReadyProof.hyp List.mem_cons_self
  apply ReadyProof.existsElim d
  let v₁:=v.rename Nat.succ
  let r : NTerm:=.var 0
  let G:=graphAtom pathSingletonPR [v₁] r
  let Γ:=P::[((analyticName i).at v).neg.rename Nat.succ]
  have hQ : (unaryRoot F oracle (singletonOracle i ltSymbol b.rel v) v).rename Nat.succ=
      unaryRoot F oracle (singletonOracle i ltSymbol b.rel v₁) v₁ := by
    rw [Formula.rename_as_subst,unaryRootSubst,←NTerm.rename_as_subst]
    change unaryRoot F oracle (Candidates.paramSubst (singletonOracle i ltSymbol b.rel v) (NTerm.var ∘ Nat.succ)) v₁=_
    rw [singletonOracleParam _ _ _ b.relScope,←NTerm.rename_as_subst]
  rw [hQ]
  change ReadyProof.D B history op Γ (unaryRoot F oracle (singletonOracle i ltSymbol b.rel v₁) v₁)
  have hp : ReadyProof.D B history op Γ P:=ReadyProof.hyp List.mem_cons_self
  have ha:=useTwoR (unaryRootReadbackR b hF r v₁) (ReadyProof.andRight hp) (ReadyProof.andLeft hp)
  exact useTwoR (replaceUnderR oracle (F.subst (fun _=>v₁)) G _ _
    (singletonOracleUnder b.parity i ltSymbol eqSymbol b.rel b.relScope b.hEq v₁ r) (singletonOracleUnder_ready history op b.parity i b.rel b.relScope b.hEq v₁ r)) (ReadyProof.andLeft hp) ha


#print axioms analyticMemberSoundR
#print axioms analyticMemberCompleteR
end ParameterFreeReaders.Buchholz.ID.ND
