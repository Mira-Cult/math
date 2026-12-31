import ParameterFreeReadersCoding.RelativeTableInvariantProof
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphRename)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates (useSequent)
open Candidates.ND (Derives hyp theoremIn impIntro impElim andIntro andLeft andRight existsElim imp)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def tableStepCore (parity : PRSource.GraphParity truth) (i lt eq : Nat) (R : Formula)
    (hR : ∀ n∈R.free,n<2) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (r k u v a : NTerm) :
    Derives B truth [graphAtom pathExtendPR [u,a] v,tableInvariant i lt R r k u,
      branchValue i lt R r k.succ v,graphAtom lengthPR [r] (.num 1)]
      (.conj (graphAtom lengthPR [v] k.succ.succ) (tableAgreement i lt R r k.succ v)) := by
  let E:=graphAtom pathExtendPR [u,a] v
  let I:=tableInvariant i lt R r k u
  let N:=branchValue i lt R r k.succ v
  let Root:=graphAtom lengthPR [r] (.num 1)
  let Γ:=[E,I,N,Root]
  change Derives B truth Γ _
  have hI : Derives B truth Γ I := hyp (by simp [Γ])
  have hR' : Derives B truth Γ Root := hyp (by simp [Γ])
  have hInv:=impElim hI hR'
  have hLen : Derives B truth Γ (graphAtom lengthPR [u] k.succ) := andLeft hInv
  apply andIntro
  · apply useSequent [graphAtom lengthPR [u] k.succ,E] (pathLengthStep parity u a v k.succ)
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=E
    · subst z; exact hyp List.mem_cons_self
    · have e:=hz.resolve_right he; subst z; exact hLen
  · apply tableAgreeIntro _ _ _ hR
    let r':=shiftT3 r
    let k':=shiftT3 k
    let u':=shiftT3 u
    let v':=shiftT3 v
    let a':=shiftT3 a
    let j : NTerm:=.var 2
    let y : NTerm:=.var 1
    let z : NTerm:=.var 0
    let L:=graphAtom pathLookupPR [y,j] z
    let P:=branchValue i lt R r' j y
    let H:=Formula.arith lt [j,k'.succ.succ] true
    let E':=graphAtom pathExtendPR [u',a'] v'
    let I':=tableInvariant i lt R r' k' u'
    let N':=branchValue i lt R r' k'.succ v'
    let Root':=graphAtom lengthPR [r'] (.num 1)
    let Δ:=[L,P,H,E',I',N',Root']
    unfold tableAgreeContext Γ E I N Root
    simp only [List.map_cons,List.map_nil,graphRename,tableInvariantRename _ _ _ hR,branchValueRename _ _ _ hR]
    have hsucc (x : NTerm) : x.succ.rename Nat.succ=(x.rename Nat.succ).succ := by cases x <;> rfl
    simp only [shiftT3,shiftT2,hsucc]
    change Derives B truth Δ (graphAtom pathLookupPR [v',j] z)
    have hI' : Derives B truth Δ I' := hyp (by simp [Δ])
    have hRoot' : Derives B truth Δ Root' := hyp (by simp [Δ])
    have hT:=impElim hI' hRoot'
    have hE : Derives B truth Δ E' := hyp (by simp [Δ])
    have hN : Derives B truth Δ N' := hyp (by simp [Δ])
    have hH : Derives B truth Δ H := hyp (by simp [Δ])
    have hP : Derives B truth Δ P := hyp (by simp [Δ])
    exact tableAgreementStepBody parity i lt eq R hR hLt hEq r' k' u' v' a' j y z Δ
      (andRight hT) (andLeft hT) hE hN hH hP (hyp List.mem_cons_self)

def tableInvariantStep (parity : PRSource.GraphParity truth) (i lt eq : Nat) (R : Formula)
    (hR : ∀ n∈R.free,n<2) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (edgeAppend : ∀ u v, Derives B truth [relAt R v u] (appendRel u v))
    (r k u v : NTerm) :
    Derives B truth [tableInvariant i lt R r k u,relAt R v u,
      branchValue i lt R r k u,branchValue i lt R r k.succ v]
      (tableInvariant i lt R r k.succ v) := by
  unfold tableInvariant at ⊢
  -- Keep the old invariant as a named formula rather than unfolding it.
  change Derives B truth [tableInvariant i lt R r k u,relAt R v u,
      branchValue i lt R r k u,branchValue i lt R r k.succ v]
      (imp (graphAtom lengthPR [r] (.num 1))
        (.conj (graphAtom lengthPR [v] k.succ.succ) (tableAgreement i lt R r k.succ v)))
  apply impIntro
  let Root:=graphAtom lengthPR [r] (.num 1)
  let I:=tableInvariant i lt R r k u
  let E:=relAt R v u
  let Old:=branchValue i lt R r k u
  let New:=branchValue i lt R r k.succ v
  let Γ:=[Root,I,E,Old,New]
  have hA : Derives B truth Γ (appendRel u v) := by
    apply useSequent [E] (edgeAppend u v)
    intro z hz; have e:=List.mem_singleton.mp hz; subst z; exact hyp (by simp [Γ])
  apply existsElim hA
  let r':=r.rename Nat.succ
  let k':=k.rename Nat.succ
  let u':=u.rename Nat.succ
  let v':=v.rename Nat.succ
  let a : NTerm:=.var 0
  let A':=graphAtom pathExtendPR [u',a] v'
  let I':=tableInvariant i lt R r' k' u'
  let N':=branchValue i lt R r' k'.succ v'
  let Root':=graphAtom lengthPR [r'] (.num 1)
  have hsucc (x : NTerm) : x.succ.rename Nat.succ=(x.rename Nat.succ).succ := by cases x <;> rfl
  have relAtRename (R : Formula) (hR : ∀ n∈R.free,n<2) (v u : NTerm) : (relAt R v u).rename Nat.succ=relAt R (v.rename Nat.succ) (u.rename Nat.succ) := by
    rw [Formula.rename_as_subst,relAtSubst _ hR]
    rfl
  unfold Γ Root I E Old New
  simp only [List.map_cons,List.map_nil,graphRename,tableInvariantRename _ _ _ hR,
    relAtRename _ hR,branchValueRename _ _ _ hR,Formula.rename,hsucc]
  -- Explicit transport of the remaining agreement consequent.
  have hAgree : (tableAgreement i lt R r k.succ v).rename Nat.succ=
      tableAgreement i lt R r' k'.succ v' := by
    rw [Formula.rename_as_subst,tableAgreementSubst _ _ _ hR,←NTerm.rename_as_subst,←NTerm.rename_as_subst,←NTerm.rename_as_subst,hsucc]
  rw [hAgree]
  let Δ:=[A',Root',I',relAt R v' u',branchValue i lt R r' k' u',N']
  change Derives B truth Δ (.conj (graphAtom lengthPR [v'] k'.succ.succ) (tableAgreement i lt R r' k'.succ v'))
  apply useSequent [A',I',N',Root'] (tableStepCore parity i lt eq R hR hLt hEq r' k' u' v' a)
  intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  exact hyp (by rcases hz with rfl|rfl|rfl|rfl <;> simp [Δ])

/-- Actual internal prefix agreement along the canonical missing-node
branch of every relative tree whose edges append exactly one cell.
No analytic set existence axiom is used: this is finite ID proof data. -/
def relativeTableInvariant (parity : PRSource.GraphParity truth) (i j lt eq : Nat) (R : Formula)
    (hR : ∀ n∈R.free,n<2)
    (hB : B.operator i=relationOperator i R) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (edgeAppend : ∀ u v, Derives B truth [relAt R v u] (appendRel u v))
    (r k : NTerm) : StandardProof B truth [branchInv i lt R (tableInvFormula i lt R) r k] := by
  apply relativeBranchInvariantWith parity i j lt eq R _ hR (tableInvScope _ _ _ hR) hB hi hN hj hLt hEq
  · intro r
    rw [tableInvAt _ _ _ hR]
    exact tableInvariantInitial parity i lt eq R hR hLt hEq r
  · intro r k u v
    rw [tableInvAt _ _ _ hR,tableInvAt _ _ _ hR]
    exact tableInvariantStep parity i lt eq R hR hLt hEq edgeAppend r k u v

#print axioms relativeTableInvariant
end ParameterFreeReaders.Buchholz.ID.ND
