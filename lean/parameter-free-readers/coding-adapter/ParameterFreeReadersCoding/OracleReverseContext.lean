import ParameterFreeReadersCoding.OracleCanonicalNeg
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (GraphParity graphAtom graphRename graphBody)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates (useSequent withGraph)
open Candidates.ND (Derives hyp)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- The exact source row and numerical row used by the definitive
table. This is arithmetic/row proof data, not a semantic WF assumption. -/
structure OracleReverseBank (B : Bank) (truth : Nat→List Nat→Bool)
    (i j lt eq oracle : Nat) (F : Formula) where
  parity : GraphParity truth
  hLt : ∀ x y,truth lt [x,y]=true ↔ x<y
  hEq : ∀ x y,truth eq [x,y]=true ↔ x=y
  hB : B.operator i=relationOperator i (oracleTableRel (analyticGood lt eq oracle F))
  hi : i<B.operators.length
  hN : B.operator j=accessibilityOperatorAt j lt
  hj : j<B.operators.length

variable {i j lt eq oracle : Nat} {F : Formula}
def OracleReverseBank.rel (_ : OracleReverseBank B truth i j lt eq oracle F) : Formula :=
  oracleTableRel (analyticGood lt eq oracle F)

theorem OracleReverseBank.relScope (b : OracleReverseBank B truth i j lt eq oracle F) :
    ∀ n∈b.rel.free,n<2 := oracleTableRelScope _ (oracleGoodScope _ _ _)

def OracleReverseBank.withEntry (b : OracleReverseBank B truth i j lt eq oracle F)
    (r e : NTerm) (tag : Nat) {Γ : Sequent} {q : Formula}
    (hr : .row i r false∈Γ)
    (body : Derives B truth (tableCell i lt b.rel (shiftT2 r) (.var 1) (.var 0)::
      keyGraph tag (shiftT2 e) (.var 1)::(Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ))
      ((q.rename Nat.succ).rename Nat.succ)) : Derives B truth Γ q := by
  apply withGraph b.parity tableKeyPR [.num tag,e] rfl
  let G:=keyGraph tag (e.rename Nat.succ) (.var 0)
  let Γ₁:=G::Γ.map (Formula.rename Nat.succ)
  change Derives B truth Γ₁ (q.rename Nat.succ)
  apply withCell b.parity i j lt eq b.rel b.relScope b.hB b.hi b.hN b.hj b.hLt b.hEq (r.rename Nat.succ) (.var 0)
  · exact hyp (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hr,rfl⟩))
  · simp only [Γ₁,List.map_cons]
    have hG : G.rename Nat.succ=keyGraph tag (shiftT2 e) (.var 1) := by
      unfold G keyGraph; rw [graphRename]; rfl
    rw [hG]
    exact body

noncomputable def OracleReverseBank.clause (b : OracleReverseBank B truth i j lt eq oracle F)
    (r : NTerm) {Γ : Sequent} (hr : .row i r false∈Γ)
    (hl : graphAtom lengthPR [r] (.num 1)∈Γ)
    (c : OracleClause) (hc : c∈analyticClauses lt eq oracle F) (τ : Nat→NTerm)
    (h : ∀ p∈cellRoster i lt b.rel r (c.cells.subst τ),Derives B truth Γ p) :
    Derives B truth Γ (c.result.subst τ) := by
  apply useSequent (.row i r false::graphAtom lengthPR [r] (.num 1)::cellRoster i lt b.rel r (c.cells.subst τ))
    (oracleCanonicalClause b.parity i j lt eq (analyticClauses lt eq oracle F) c hc b.hB b.hi b.hN b.hj b.hLt b.hEq r τ)
  intro p hp
  by_cases he:p=.row i r false
  · subst p; exact hyp hr
  by_cases he':p=graphAtom lengthPR [r] (.num 1)
  · subst p; exact hyp hl
  exact h p (by simpa [he,he'] using hp)

def canonicalOracle (i lt : Nat) (R : Formula) (r : NTerm) : Formula :=
  canonicalTask i lt R (r.rename Nat.succ) 0 (.var 0)

theorem canonicalOracleAt (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r a : NTerm) :
    (canonicalOracle i lt R r).at a=canonicalTask i lt R r 0 a := by
  rw [canonicalOracle,Formula.at,canonicalTaskSubst _ _ _ hR,shiftCancel]; rfl

theorem canonicalOracleShift (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r : NTerm) :
    (canonicalOracle i lt R r).shiftParams=canonicalOracle i lt R (r.rename Nat.succ) := by
  unfold canonicalOracle Formula.shiftParams
  rw [canonicalTaskRename _ _ _ hR]
  cases r <;> rfl

#print axioms OracleReverseBank.withEntry
#print axioms OracleReverseBank.clause
end ParameterFreeReaders.Buchholz.ID.ND
