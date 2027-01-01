import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleGoodIntroR
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleNonmemberR
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open ReadyProof
open ParameterFreeReaders.PackedWords (lengthPR)
variable {B:Bank}

set_option linter.unusedVariables false in
/-- The exact ready relative-branch proof builders needed by canonical
    late-stage readback. This is an assembly interface, not an axiom;
    each member must be supplied by its literal proof producer. -/
structure RelativeReady (B:Bank)(history:PR 2)(op:PR 3) where
  branchTotal : ∀ (parity:GraphParity (runtimeTruth history op)) (i j:Nat)
    (R:Formula) (hR:∀ n∈R.free,n<2)
    (hB:B.operator i=relationOperator i R)(hi:i<B.operators.length)
    (hN:B.operator j=accessibilityOperatorAt j ltSymbol)(hj:j<B.operators.length)
    (hLt:∀ x y,runtimeTruth history op ltSymbol [x,y]=true↔x<y)
    (hEq:∀ x y,runtimeTruth history op eqSymbol [x,y]=true↔x=y)(r k:NTerm),
    ReadyProof.D B history op [.row i r false] (ParameterFreeReaders.Buchholz.ID.ND.branchTotal i ltSymbol R r k)
  branchStep : ∀ (parity:GraphParity (runtimeTruth history op)) (i:Nat)
    (R:Formula) (hR:∀ n∈R.free,n<2)
    (hLt:∀ x y,runtimeTruth history op ltSymbol [x,y]=true↔x<y)
    (hEq:∀ x y,runtimeTruth history op eqSymbol [x,y]=true↔x=y)(r j x y:NTerm),
    ReadyProof.D B history op [branchValue i ltSymbol R r j x,branchValue i ltSymbol R r j.succ y]
      (minRelBad i ltSymbol R y x)
  tableInvariant : ∀ (parity:GraphParity (runtimeTruth history op)) (i j:Nat)
    (R:Formula) (hR:∀ n∈R.free,n<2)
    (hB:B.operator i=relationOperator i R)(hi:i<B.operators.length)
    (hN:B.operator j=accessibilityOperatorAt j ltSymbol)(hj:j<B.operators.length)
    (hLt:∀ x y,runtimeTruth history op ltSymbol [x,y]=true↔x<y)
    (hEq:∀ x y,runtimeTruth history op eqSymbol [x,y]=true↔x=y)
    (edgeAppend:∀ u v, ReadyProof.D B history op [relAt R v u] (appendRel u v))(r k:NTerm),
    ReadyProof.S B history op [branchInv i ltSymbol R (tableInvFormula i ltSymbol R) r k]
  cellLate : ∀ (i:Nat)(R:Formula)(hR:∀ n∈R.free,n<2)(r k x j z:NTerm)(Γ:Sequent)
    (d:ReadyProof.D B history op Γ (tableAgreement i ltSymbol R r k x))
    (hj:ReadyProof.D B history op Γ (.arith ltSymbol [j,k.succ] true))
    (cell:ReadyProof.D B history op Γ (tableCell i ltSymbol R r j z)),
    ReadyProof.D B history op Γ (graphAtom pathLookupPR [x,j] z)

def branchInvElimR (history:PR 2)(op:PR 3)(i:Nat)(R I:Formula)(hR:∀ n∈R.free,n<2)(hI:∀ n∈I.free,n<3)
    (r k x:NTerm)(Γ:Sequent)
    (d:ReadyProof.D B history op Γ (branchInv i ltSymbol R I r k))
    (hBad:ReadyProof.D B history op Γ (.row i r false))
    (hValue:ReadyProof.D B history op Γ (branchValue i ltSymbol R r k x)):
    ReadyProof.D B history op Γ (invAt I r k x):=by
  have h:=ReadyProof.allElim x (ReadyProof.impElim d hBad)
  rw [boundInvAt _ _ _ _ hR hI] at h
  exact ReadyProof.impElim h hValue

def oracleTableEdgeAppendR (history:PR 2)(op:PR 3)(Good:Formula)(hGood:∀ n∈Good.free,n=0)(u v:NTerm):
    ReadyProof.D B history op [relAt (oracleTableRel Good) v u] (appendRel u v):=by
  rw [oracleTableRelAt _ hGood]
  exact ReadyProof.andLeft (ReadyProof.hyp List.mem_cons_self)

def oracleTableEdgeGoodR (history:PR 2)(op:PR 3)(Good:Formula)(hGood:∀ n∈Good.free,n=0)(u v:NTerm):
    ReadyProof.D B history op [relAt (oracleTableRel Good) v u] (Good.at v):=by
  rw [oracleTableRelAt _ hGood]
  exact ReadyProof.andRight (ReadyProof.hyp List.mem_cons_self)

def oracleGoodAfterR (history:PR 2)(op:PR 3)(C:RelativeReady B history op)(parity:PRSource.GraphParity (runtimeTruth history op)) (i j : Nat) (Good : Formula)
    (hGood : ∀ n∈Good.free,n=0)
    (hB : B.operator i=relationOperator i (oracleTableRel Good)) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j ltSymbol) (hj : j<B.operators.length)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (r k u : NTerm) :
    ReadyProof.D B history op [.row i r false,branchValue i ltSymbol (oracleTableRel Good) r k.succ u] (Good.at u) := by
  let R:=oracleTableRel Good
  have hR : ∀ n∈R.free,n<2:=oracleTableRelScope Good hGood
  let Bad:=Formula.row i r false
  let V:=branchValue i ltSymbol R r k.succ u
  let Γ:=[Bad,V]
  have ht : ReadyProof.D B history op Γ (branchTotal i ltSymbol R r k) := by
    apply ReadyProof.useSequent [Bad] (C.branchTotal parity i j R hR hB hi hN hj hLt hEq r k)
    intro q hq; have e:=List.mem_singleton.mp hq; subst q; exact ReadyProof.hyp List.mem_cons_self
  apply ReadyProof.existsElim ht
  let r':=r.rename Nat.succ
  let k':=k.rename Nat.succ
  let u':=u.rename Nat.succ
  let v : NTerm:=.var 0
  let P:=branchValue i ltSymbol R r' k' v
  let V':=branchValue i ltSymbol R r' k'.succ u'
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
  change ReadyProof.D B history op Δ (Good.at u')
  have hEdge : ReadyProof.D B history op Δ (minRelBad i ltSymbol R u' v) := by
    apply ReadyProof.useSequent [P,V'] (C.branchStep parity i R hR hLt hEq r' k' v u')
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    exact ReadyProof.hyp (by rcases hq with rfl|rfl <;> simp [Δ])
  let E:=relAt R u' v
  apply ReadyProof.useSequent [E] (oracleTableEdgeGoodR history op Good hGood v u')
  intro q hq; have e:=List.mem_singleton.mp hq; subst q
  exact ReadyProof.andLeft (ReadyProof.andRight hEdge)

/-- At a canonical late stage the internal table invariant supplies
both the exact length and all previously read entries. -/
def oracleLateInvariantR (history:PR 2)(op:PR 3)(C:RelativeReady B history op)(parity:PRSource.GraphParity (runtimeTruth history op)) (i j : Nat) (Good : Formula)
    (hGood : ∀ n∈Good.free,n=0)
    (hB : B.operator i=relationOperator i (oracleTableRel Good)) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j ltSymbol) (hj : j<B.operators.length)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (r k u : NTerm) (Γ : Sequent)
    (bad : ReadyProof.D B history op Γ (.row i r false))
    (rootLen : ReadyProof.D B history op Γ (graphAtom lengthPR [r] (.num 1)))
    (branch : ReadyProof.D B history op Γ (branchValue i ltSymbol (oracleTableRel Good) r k u)) :
    ReadyProof.D B history op Γ (.conj (graphAtom lengthPR [u] k.succ) (tableAgreement i ltSymbol (oracleTableRel Good) r k u)) := by
  let R:=oracleTableRel Good
  have hR : ∀ n∈R.free,n<2:=oracleTableRelScope Good hGood
  let I:=tableInvFormula i ltSymbol R
  have d : ReadyProof.D B history op Γ (branchInv i ltSymbol R I r k) :=
    ReadyProof.theoremIn (C.tableInvariant parity i j R hR hB hi hN hj hLt hEq (oracleTableEdgeAppendR history op Good hGood) r k)
  have hI := branchInvElimR history op i R I hR (tableInvScope _ _ _ hR) r k u Γ d bad branch
  unfold I at hI
  rw [tableInvAt _ _ _ hR] at hI
  exact ReadyProof.impElim hI rootLen


#print axioms oracleGoodAfterR
#print axioms oracleLateInvariantR
end ParameterFreeReaders.Buchholz.ID.ND
