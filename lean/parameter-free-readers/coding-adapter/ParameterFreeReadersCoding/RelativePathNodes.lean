import ParameterFreeReadersCoding.RelativePathArithmeticMore
import ParameterFreeReaders.BuchholzIDEquality
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open ParameterFreeReaders.PackedWords (lengthPR)
open PRSource (graphAtom graphRename graphFunctional)
open Candidates (useSequent)
open Candidates.ND (Derives hyp andLeft andRight orElim allIntro impIntro)
variable {B : Bank} {truth : Nat→List Nat→Bool}

theorem nodeChecksRename (i lt : Nat) (n u : NTerm) (r : Nat→Nat) :
    (nodeChecks i lt n u).rename r=nodeChecks i lt (n.rename r) (u.rename r) := by
  rw [Formula.rename_as_subst,nodeChecksSubst,←NTerm.rename_as_subst,←NTerm.rename_as_subst]

theorem edgeChecksRename (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (n u : NTerm) (r : Nat→Nat) :
    (edgeChecks i lt R n u).rename r=edgeChecks i lt R (n.rename r) (u.rename r) := by
  rw [Formula.rename_as_subst,edgeChecksSubst _ _ _ hR,←NTerm.rename_as_subst,←NTerm.rename_as_subst]

/-- Actual source transport of a negative row assertion under numeric
equality, using unrestricted ordinary formula equality transport. -/
def rowNegEq (i eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (x y : NTerm) :
    StandardProof B truth [.row i y false,.row i x true,.arith eq [x,y] false] := by
  have d:=StandardProof.equalityTransport (B:=B) (truth:=truth) eq hEq (.row i (.var 0) false) x y
  exact .weaken (by intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha ⊢
                    rcases ha with rfl|rfl|rfl <;> simp [Formula.at,Formula.subst,Formula.neg,argSub,NTerm.subst]) d

def rowNegEqRev (i eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (x y : NTerm) :
    StandardProof B truth [.row i y false,.row i x true,.arith eq [y,x] false] := by
  let L := Formula.arith eq [x,y] true
  apply StandardProof.cut _ L
  · have d : StandardProof B truth [L,.arith eq [y,x] false] := by
      apply guardedArithmetic [⟨eq,[y,x],true⟩] ⟨eq,[x,y],true⟩
      intro env h
      exact (hEq _ _).mpr ((hEq _ _).mp (h _ List.mem_cons_self)).symm
    exact .weaken (by simp [Sequent.Sub,L]) d
  · exact .weaken (by simp [Sequent.Sub,L,Formula.neg]) (rowNegEq i eq hEq x y)

/-- Extend the universal node checks under literal packed path append.
No candidate row membership is inferred from external truth. -/
def appendNodeChecks (parity : PRSource.GraphParity truth) (i lt eq : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (u a v n : NTerm) :
    Derives B truth [nodeChecks i lt n u,graphAtom lengthPR [u] n,graphAtom pathExtendPR [u,a] v,.row i a false]
      (nodeChecks i lt n.succ v) := by
  unfold nodeChecks
  -- Keep the old node formula opaque so that its renaming uses the
  -- standalone capture-safe identity rather than expanding it.
  change Derives B truth [nodeChecks i lt n u,graphAtom lengthPR [u] n,graphAtom pathExtendPR [u,a] v,.row i a false]
    (.all (.all (Candidates.ND.imp (.arith lt [.var 1,shiftT2 n.succ] true)
      (Candidates.ND.imp (graphAtom pathLookupPR [shiftT2 v,.var 1] (.var 0)) (.row i (.var 0) false)))))
  apply allIntro
  apply allIntro
  apply impIntro
  apply impIntro
  simp only [List.map_cons,List.map_nil,nodeChecksRename,graphRename,Formula.rename]
  let u' := shiftT2 u
  let a' := shiftT2 a
  let v' := shiftT2 v
  let n' := shiftT2 n
  let L := graphAtom lengthPR [u'] n'
  let G := graphAtom pathExtendPR [u',a'] v'
  let X := nodeChecks i lt n' u'
  let Bad := Formula.row i a' false
  let J := Formula.arith lt [.var 1,n'.succ] true
  let Q := graphAtom pathLookupPR [v',.var 1] (.var 0)
  have hsucc : shiftT2 n.succ=n'.succ := by cases n <;> rfl
  rw [hsucc]
  let Γ : Sequent := [Q,J,X,L,G,Bad]
  change Derives B truth Γ (.row i (.var 0) false)
  have hJ : Derives B truth Γ J := hyp (by simp [Γ])
  have hQ : Derives B truth Γ Q := hyp (by simp [Γ])
  have hSplit : Derives B truth Γ (.disj (.arith lt [.var 1,n'] true) (.arith eq [.var 1,n'] true)) := by
    apply useSequent [J] (ltStepSplit lt eq hLt hEq (.var 1) n')
    intro z hz; have he:=List.mem_singleton.mp hz; subst z; exact hJ
  apply orElim hSplit
  · let K := Formula.arith lt [.var 1,n'] true
    let Δ := K::Γ
    change Derives B truth Δ (.row i (.var 0) false)
    have hK : Derives B truth Δ K := hyp List.mem_cons_self
    have hX : Derives B truth Δ X := hyp (by simp [Δ,Γ])
    have ho : Derives B truth Δ (graphAtom pathLookupPR [u',.var 1] (.var 0)) := by
      apply useSequent [L,G,Q,K] (pathLookupStepOld parity lt hLt u' a' v' n' (.var 1) (.var 0))
      intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      exact hyp (by simp only [Δ,Γ,List.mem_cons]; grind)
    exact nodeCheckElim i lt n' u' (.var 1) (.var 0) Δ hX hK ho
  · let K := Formula.arith eq [.var 1,n'] true
    let Δ := K::Γ
    change Derives B truth Δ (.row i (.var 0) false)
    have he : Derives B truth Δ (graphAtom pathLookupPR [v',n'] (.var 0)) := by
      apply useSequent [Q,K] (lookupEqIndex parity eq hEq v' (.var 1) n' (.var 0))
      intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      exact hyp (by simp only [Δ,Γ,List.mem_cons]; grind)
    let Q' := graphAtom pathLookupPR [v',n'] (.var 0)
    have hEqY : Derives B truth Δ (.arith eq [.var 0,a'] true) := by
      apply useSequent [L,G,Q'] (pathLookupStepLast parity eq hEq u' a' v' n' (.var 0))
      intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      by_cases hzq : z=Q'
      · subst z; exact he
      · have h : z=L ∨ z=G := by grind
        exact hyp (by simp only [Δ,Γ,List.mem_cons]; grind)
    apply useSequent [Bad,.arith eq [.var 0,a'] true] (rowNegEqRev i eq hEq a' (.var 0))
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases h : z=Bad
    · subst z; exact hyp (by simp [Δ,Γ])
    · have he:=hz.resolve_left h; subst z; exact hEqY

#print axioms appendNodeChecks
end ParameterFreeReaders.Buchholz.ID.ND
