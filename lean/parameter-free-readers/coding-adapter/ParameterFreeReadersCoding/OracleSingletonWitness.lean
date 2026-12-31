import ParameterFreeReadersCoding.OracleReplaceUnder
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphRename GraphParity graphFunctional)
open Candidates (paramSubst useSequent)
open Candidates.ND (Derives hyp andIntro andLeft andRight existsIntro existsElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- The arithmetic witness oracle is defined directly from its original
value parameter. Its singleton table address is a unique PR output,
not an additional chosen set parameter. -/
def singletonOracle (i lt : Nat) (R : Formula) (v : NTerm) : Formula :=
  .ex (.conj (graphAtom pathSingletonPR [shiftT2 v] (.var 0))
    (canonicalTask i lt R (.var 0) 0 (.var 1)))

theorem singletonOracleAt (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (v x : NTerm) :
    (singletonOracle i lt R v).at x=.ex (.conj (graphAtom pathSingletonPR [v.rename Nat.succ] (.var 0))
      (canonicalTask i lt R (.var 0) 0 (x.rename Nat.succ))) := by
  simp only [singletonOracle,Formula.at,Formula.subst,graphSubst,List.map_cons,List.map_nil,
    canonicalTaskSubst _ _ _ hR,shiftT2,renameShiftSub,shiftCancel]
  rfl

theorem singletonOracleParam (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (v : NTerm) (σ : Nat→NTerm) :
    paramSubst (singletonOracle i lt R v) σ=singletonOracle i lt R (v.subst σ) := by
  simp only [singletonOracle,paramSubst,Formula.subst,graphSubst,List.map_cons,List.map_nil,
    canonicalTaskSubst _ _ _ hR,shiftT2Lift]
  rfl

theorem canonicalOracleParam (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r : NTerm) (σ : Nat→NTerm) :
    paramSubst (canonicalOracle i lt R r) σ=canonicalOracle i lt R (r.subst σ) := by
  simp only [canonicalOracle,paramSubst,canonicalTaskSubst _ _ _ hR,renameShiftSub]
  rfl

theorem singletonBodyAt (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (v x r : NTerm) :
    (Formula.conj (graphAtom pathSingletonPR [v.rename Nat.succ] (.var 0))
      (canonicalTask i lt R (.var 0) 0 (x.rename Nat.succ))).at r=
      .conj (graphAtom pathSingletonPR [v] r) (canonicalTask i lt R r 0 x) := by
  simp only [Formula.at,Formula.subst,graphSubst,List.map_cons,List.map_nil,
    canonicalTaskSubst _ _ _ hR,shiftCancel]
  rfl

def canonicalTaskRootTransport (i lt eq : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (r r' x : NTerm) :
    StandardProof B truth [canonicalTask i lt R r' 0 x,(canonicalTask i lt R r 0 x).neg,.arith eq [r,r'] false] := by
  let P:=canonicalTask i lt R (.var 0) 0 (x.rename Nat.succ)
  have d:=StandardProof.equalityTransport (B:=B) (truth:=truth) eq hEq P r r'
  have he (t : NTerm) : P.at t=canonicalTask i lt R t 0 x := by
    unfold P Formula.at
    rw [canonicalTaskSubst _ _ _ hR,shiftCancel]; rfl
  rw [he,he] at d
  exact .weaken (by simp [Sequent.Sub]) d

def singletonOracleRead (parity : GraphParity truth) (i lt eq : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (v r x : NTerm) :
    Derives B truth [graphAtom pathSingletonPR [v] r,(singletonOracle i lt R v).at x]
      ((canonicalOracle i lt R r).at x) := by
  rw [singletonOracleAt _ _ _ hR,canonicalOracleAt _ _ _ hR]
  let G:=graphAtom pathSingletonPR [v] r
  let P:=Formula.conj (graphAtom pathSingletonPR [v.rename Nat.succ] (.var 0))
    (canonicalTask i lt R (.var 0) 0 (x.rename Nat.succ))
  let Γ:=[G,.ex P]
  change Derives B truth Γ _
  apply existsElim (hyp (List.mem_cons_of_mem _ List.mem_cons_self) : Derives B truth Γ (.ex P))
  rw [canonicalTaskRename _ _ _ hR]
  let v₁:=v.rename Nat.succ; let r₁:=r.rename Nat.succ; let x₁:=x.rename Nat.succ
  let Δ:=P::Γ.map (Formula.rename Nat.succ)
  let G₁:=graphAtom pathSingletonPR [v₁] r₁
  let K:=graphAtom pathSingletonPR [v₁] (.var 0)
  have hp : Derives B truth Δ P:=hyp List.mem_cons_self
  have hG : Derives B truth Δ G₁ := by
    apply hyp
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨G,List.mem_cons_self,by unfold G G₁; rw [graphRename];rfl⟩)
  have he : Derives B truth Δ (.arith eq [.var 0,r₁] true) :=
    useTwo (graphFunctional parity eq hEq pathSingletonPR [v₁] rfl (.var 0) r₁) (andLeft hp) hG
  exact useTwo (canonicalTaskRootTransport i lt eq R hR hEq (.var 0) r₁ x₁) (andRight hp) he

def singletonOracleIntro (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (v r x : NTerm) :
    Derives B truth [graphAtom pathSingletonPR [v] r,(canonicalOracle i lt R r).at x]
      ((singletonOracle i lt R v).at x) := by
  rw [singletonOracleAt _ _ _ hR,canonicalOracleAt _ _ _ hR]
  apply existsIntro r
  rw [singletonBodyAt _ _ _ hR]
  exact andIntro (hyp List.mem_cons_self) (hyp (List.mem_cons_of_mem _ List.mem_cons_self))

def singletonOracleUnder (parity : GraphParity truth) (i lt eq : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (v r : NTerm) :
    OracleUnder B truth (graphAtom pathSingletonPR [v] r) (canonicalOracle i lt R r) (singletonOracle i lt R v) where
  forward:=fun σ t=>by
    rw [graphSubst,canonicalOracleParam _ _ _ hR,singletonOracleParam _ _ _ hR]
    exact singletonOracleIntro i lt R hR (v.subst σ) (r.subst σ) t
  backward:=fun σ t=>by
    rw [graphSubst,canonicalOracleParam _ _ _ hR,singletonOracleParam _ _ _ hR]
    exact singletonOracleRead parity i lt eq R hR hEq (v.subst σ) (r.subst σ) t

#print axioms singletonOracleUnder
end ParameterFreeReaders.Buchholz.ID.ND
