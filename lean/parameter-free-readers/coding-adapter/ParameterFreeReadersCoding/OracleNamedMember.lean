import ParameterFreeReadersCoding.OracleSingletonWitness
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphRename GraphParity)
open Candidates (useSequent withGraph)
open Candidates.ND (Derives hyp andLeft andRight allElim impElim imp existsElim contradiction)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- A named candidate consists of those values whose actual singleton
table is accessible in the designated ordinary ID row. -/
def analyticName (i : Nat) : Formula :=
  .all (imp (graphAtom pathSingletonPR [.var 1] (.var 0)) (.row i (.var 0) true))

theorem analyticNameAt (i : Nat) (v : NTerm) : (analyticName i).at v=
    .all (imp (graphAtom pathSingletonPR [v.rename Nat.succ] (.var 0)) (.row i (.var 0) true)) := by
  simp only [analyticName,Formula.at,Formula.subst,imp,Formula.neg_subst,graphSubst,List.map_cons,List.map_nil]
  rfl

theorem analyticNameClosed (i : Nat) : ∀ n∈(analyticName i).free,n=0 := by
  intro n hn
  simp [analyticName,imp,Formula.free,Formula.free_neg,PRSource.graphAtom,NTerm.free,mem_bindFree] at hn
  exact hn

theorem analyticNameLower (i j : Nat) (h : i<j) : (analyticName i).lower j := ⟨trivial,h⟩

def analyticNameRead (i : Nat) (v r : NTerm) {Γ : Sequent}
    (hM : Derives B truth Γ ((analyticName i).at v))
    (hG : Derives B truth Γ (graphAtom pathSingletonPR [v] r)) :
    Derives B truth Γ (.row i r true) := by
  rw [analyticNameAt] at hM
  have d:=allElim r hM
  simp only [Formula.at,imp,Formula.subst,Formula.neg_subst,graphSubst,List.map_cons,List.map_nil,shiftCancel] at d
  exact impElim d hG

/-- Complete actual source soundness of a member against any supplied
arithmetic oracle witness for the unary template. -/
noncomputable def analyticMemberSound (parity : GraphParity truth) (i lt eq oracle : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (F W : Formula) (hF : ∀ n∈F.free,n=0) (hLow : oracleLower i oracle F)
    (hB : B.operator i=relationOperator i (oracleTableRel (analyticGood lt eq oracle F)))
    (hi : i<B.operators.length) (v : NTerm) (Q : Formula) :
    Derives B truth [(analyticName i).at v,unaryRoot F oracle W v] Q := by
  apply withGraph parity pathSingletonPR [v] rfl
  let v₁:=v.rename Nat.succ
  let G:=graphAtom pathSingletonPR [v₁] (.var 0)
  let Γ:=[G,((analyticName i).at v).rename Nat.succ,(unaryRoot F oracle W v).rename Nat.succ]
  change Derives B truth Γ (Q.rename Nat.succ)
  have hM : Derives B truth Γ ((analyticName i).at v₁) := by
    have e : ((analyticName i).at v).rename Nat.succ=(analyticName i).at v₁ := by
      rw [analyticNameAt,analyticNameAt]
      simp only [Formula.rename,imp,Formula.neg_rename,graphRename,List.map_cons,List.map_nil]
      cases v <;> rfl
    rw [←e]
    exact hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  have hG : Derives B truth Γ G:=hyp List.mem_cons_self
  have hm:=analyticNameRead i v₁ (.var 0) hM hG
  have hW : Derives B truth Γ (unaryRoot F oracle W.shiftParams v₁) := by
    have h : (unaryRoot F oracle W v).rename Nat.succ=unaryRoot F oracle W.shiftParams v₁ := by
      rw [Formula.rename_as_subst,unaryRootSubst,←NTerm.rename_as_subst]
      have h : subLift (NTerm.var ∘ Nat.succ)=NTerm.var ∘ renLift Nat.succ:=by funext i; cases i <;> rfl
      rw [h,←Formula.rename_as_subst]; rfl
    rw [←h]
    exact hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hb:=useTwo (unaryRootNonmember parity i lt eq oracle hLt hEq F W.shiftParams hF hLow hB hi v₁ (.var 0)) hW hG
  exact contradiction hm hb

/-- Complete actual source extraction of the canonical witness from
failure of the named candidate. This uses the definitive table and
conditional source congruence, not a global truth predicate. -/
noncomputable def analyticMemberComplete {i j lt eq oracle : Nat} {F : Formula}
    (b : OracleReverseBank B truth i j lt eq oracle F) (hF : ∀ n∈F.free,n=0) (v : NTerm) :
    Derives B truth [((analyticName i).at v).neg] (unaryRoot F oracle (singletonOracle i lt b.rel v) v) := by
  let P:=Formula.conj (graphAtom pathSingletonPR [v.rename Nat.succ] (.var 0)) (.row i (.var 0) false)
  have d : Derives B truth [((analyticName i).at v).neg] (.ex P) := by
    rw [analyticNameAt]
    change Derives B truth [.ex P] (.ex P)
    exact hyp List.mem_cons_self
  apply existsElim d
  let v₁:=v.rename Nat.succ
  let r : NTerm:=.var 0
  let G:=graphAtom pathSingletonPR [v₁] r
  let Γ:=P::[((analyticName i).at v).neg.rename Nat.succ]
  have hQ : (unaryRoot F oracle (singletonOracle i lt b.rel v) v).rename Nat.succ=
      unaryRoot F oracle (singletonOracle i lt b.rel v₁) v₁ := by
    rw [Formula.rename_as_subst,unaryRootSubst,←NTerm.rename_as_subst]
    change unaryRoot F oracle (Candidates.paramSubst (singletonOracle i lt b.rel v) (NTerm.var ∘ Nat.succ)) v₁=_
    rw [singletonOracleParam _ _ _ b.relScope,←NTerm.rename_as_subst]
  rw [hQ]
  change Derives B truth Γ (unaryRoot F oracle (singletonOracle i lt b.rel v₁) v₁)
  have hp : Derives B truth Γ P:=hyp List.mem_cons_self
  have ha:=useTwo (unaryRootReadback b hF r v₁) (andRight hp) (andLeft hp)
  exact useTwo (replaceUnder oracle (F.subst (fun _=>v₁)) G _ _
    (singletonOracleUnder b.parity i lt eq b.rel b.relScope b.hEq v₁ r)) (andLeft hp) ha

#print axioms analyticMemberSound
#print axioms analyticMemberComplete
end ParameterFreeReaders.Buchholz.ID.ND
