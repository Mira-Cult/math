import ParameterFreeReadersCoding.OracleLateBound
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphRename)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates (useSequent)
open Candidates.ND (Derives hyp theoremIn andIntro andLeft andRight existsElim existsIntro impElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Every canonical stage after zero satisfies the actual fixed table
check, because it has a canonical predecessor and a relative edge. -/
def oracleGoodAfter (parity : PRSource.GraphParity truth) (i j lt eq : Nat) (Good : Formula)
    (hGood : ∀ n∈Good.free,n=0)
    (hB : B.operator i=relationOperator i (oracleTableRel Good)) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (r k u : NTerm) :
    Derives B truth [.row i r false,branchValue i lt (oracleTableRel Good) r k.succ u] (Good.at u) := by
  let R:=oracleTableRel Good
  have hR : ∀ n∈R.free,n<2:=oracleTableRelScope Good hGood
  let Bad:=Formula.row i r false
  let V:=branchValue i lt R r k.succ u
  let Γ:=[Bad,V]
  have ht : Derives B truth Γ (branchTotal i lt R r k) := by
    apply useSequent [Bad] (relativeBranchTotal parity i j lt eq R hR hB hi hN hj hLt hEq r k)
    intro q hq; have e:=List.mem_singleton.mp hq; subst q; exact hyp List.mem_cons_self
  apply existsElim ht
  let r':=r.rename Nat.succ
  let k':=k.rename Nat.succ
  let u':=u.rename Nat.succ
  let v : NTerm:=.var 0
  let P:=branchValue i lt R r' k' v
  let V':=branchValue i lt R r' k'.succ u'
  let Δ:=[P,.row i r' false,V']
  have hs (x : NTerm) : x.succ.rename Nat.succ=(x.rename Nat.succ).succ := by cases x <;> rfl
  unfold Γ Bad V
  simp only [List.map_cons,List.map_nil,Formula.rename,branchValueRename _ _ _ hR,hs]
  have e : (Good.at u).rename Nat.succ=Good.at u' := by
    rw [Formula.rename_as_subst,Formula.at_subst]
    unfold Formula.at u'
    rw [Formula.subst_comp]
    apply Formula.subst_congr
    intro n hn; have he:=hGood n hn; subst n
    exact (NTerm.rename_as_subst _ _).symm
  rw [e]
  change Derives B truth Δ (Good.at u')
  have hEdge : Derives B truth Δ (minRelBad i lt R u' v) := by
    apply useSequent [P,V'] (relativeBranchStep parity i lt eq R hR hLt hEq r' k' v u')
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    exact hyp (by rcases hq with rfl|rfl <;> simp [Δ])
  let E:=relAt R u' v
  apply useSequent [E] (oracleTableEdgeGood Good hGood v u')
  intro q hq; have e:=List.mem_singleton.mp hq; subst q
  exact andLeft (andRight hEdge)

/-- At a canonical late stage the internal table invariant supplies
both the exact length and all previously read entries. -/
def oracleLateInvariant (parity : PRSource.GraphParity truth) (i j lt eq : Nat) (Good : Formula)
    (hGood : ∀ n∈Good.free,n=0)
    (hB : B.operator i=relationOperator i (oracleTableRel Good)) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (r k u : NTerm) (Γ : Sequent)
    (bad : Derives B truth Γ (.row i r false))
    (rootLen : Derives B truth Γ (graphAtom lengthPR [r] (.num 1)))
    (branch : Derives B truth Γ (branchValue i lt (oracleTableRel Good) r k u)) :
    Derives B truth Γ (.conj (graphAtom lengthPR [u] k.succ) (tableAgreement i lt (oracleTableRel Good) r k u)) := by
  let R:=oracleTableRel Good
  have hR : ∀ n∈R.free,n<2:=oracleTableRelScope Good hGood
  let I:=tableInvFormula i lt R
  have d : Derives B truth Γ (branchInv i lt R I r k) :=
    theoremIn (relativeTableInvariant parity i j lt eq R hR hB hi hN hj hLt hEq (oracleTableEdgeAppend Good hGood) r k)
  have hI := branchInvElim i lt R I hR (tableInvScope _ _ _ hR) r k u Γ d bad branch
  unfold I at hI
  rw [tableInvAt _ _ _ hR] at hI
  exact impElim hI rootLen

#print axioms oracleGoodAfter
#print axioms oracleLateInvariant
end ParameterFreeReaders.Buchholz.ID.ND
