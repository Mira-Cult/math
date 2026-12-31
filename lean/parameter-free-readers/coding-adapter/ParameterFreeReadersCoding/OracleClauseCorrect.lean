import ParameterFreeReadersCoding.OracleClauseCheck
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open Candidates (Guard graphGuard inst2 inst2_subst useSequent em)
open PRSource (graphAtom graphFunctional)
open Candidates.ND (Derives hyp andIntro andLeft andRight orLeft orRight orElim weaken)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Entry correctness includes the fixed root header at key zero;
all other cells satisfy the chosen literal arithmetic predicate Q. -/
def entryCorrect (lt eq : Nat) (Q : Formula) (root k z : NTerm) (ρ : Nat→NTerm) : Formula :=
  .disj (.conj (.arith eq [k,.num 0] true) (.arith eq [z,root] true))
    (.conj (.arith lt [.num 0,k] true) (inst2 Q z k ρ))

def correctRoster (lt eq : Nat) (Q : Formula) (root : NTerm) (xs : CellTerms)
    (ρ : Nat→NTerm) : Sequent :=
  xs.map (fun (k,z)=>entryCorrect lt eq Q root k z ρ)

theorem entryCorrectSubst (lt eq : Nat) (Q : Formula) (root k z : NTerm) (ρ σ : Nat→NTerm) :
    (entryCorrect lt eq Q root k z ρ).subst σ=
      entryCorrect lt eq Q (root.subst σ) (k.subst σ) (z.subst σ) (fun i=>(ρ i).subst σ) := by
  simp only [entryCorrect,Formula.subst,List.map_cons,List.map_nil,inst2_subst]
  rfl

def nonzeroIsPos (lt eq : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (k : NTerm) :
    StandardProof B truth [.arith lt [.num 0,k] true,.arith eq [k,.num 0] true] := by
  apply StandardProof.arithmeticClause
  · intro f hf; simp only [List.mem_cons,List.not_mem_nil,or_false] at hf; rcases hf with rfl|rfl <;> trivial
  · intro e
    by_cases h : k.eval e=0
    · exact ⟨eq,[k,.num 0],true,List.mem_cons_of_mem _ List.mem_cons_self,(hEq _ _).mpr h⟩
    · exact ⟨lt,[.num 0,k],true,List.mem_cons_self,(hLt _ _).mpr (by change 0<k.eval e; omega)⟩

/-- Source proof that a finite prefix supplies correctness for any
read cell whose key is below the actual finite length. -/
def prefixCellCorrect (parity : PRSource.GraphParity truth) (lt eq : Nat) (Q : Formula)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (root u n k z : NTerm) (ρ : Nat→NTerm) (Γ : Sequent)
    (P : Derives B truth Γ (oraclePrefixRecord lt Q root u n ρ))
    (hk : Derives B truth Γ (.arith lt [k,n] true))
    (hz : Derives B truth Γ (graphAtom pathLookupPR [u,k] z)) :
    Derives B truth Γ (entryCorrect lt eq Q root k z ρ) := by
  let E:=Formula.arith eq [k,.num 0] true
  let L:=graphAtom pathLookupPR [u,k] z
  let C:=Formula.arith lt [.num 0,k] true
  let R:=graphAtom pathLookupPR [u,.num 0] root
  let L₀:=graphAtom pathLookupPR [u,.num 0] z
  have inc (p H : Formula) (d : Derives B truth Γ p) : Derives B truth (H::Γ) p :=
    weaken (by intro q hq; exact List.mem_cons_of_mem _ hq) d
  unfold entryCorrect
  apply orElim (em Γ E)
  · let Δ:=E::Γ
    have he : Derives B truth Δ E := hyp List.mem_cons_self
    have hL : Derives B truth Δ L₀ := by
      apply useSequent [L,E] (lookupTransportIndex parity eq hEq u k (.num 0) z)
      intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      by_cases h:q=L
      · subst q; exact inc _ _ hz
      · have e:=hq.resolve_left h; subst q; exact he
    have hR : Derives B truth Δ R := andLeft (andRight (andRight (inc _ _ P)))
    apply orLeft
    apply andIntro he
    apply useSequent [L₀,R] (graphFunctional parity eq hEq pathLookupPR [u,.num 0] rfl z root)
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    by_cases h:q=L₀
    · subst q; exact hL
    · have e:=hq.resolve_left h; subst q; exact hR
  · let Δ:=E.neg::Γ
    have hC : Derives B truth Δ C := by
      apply useSequent [E.neg] (nonzeroIsPos lt eq hLt hEq k)
      intro q hq; have h:=List.mem_singleton.mp hq; subst q; exact hyp List.mem_cons_self
    apply orRight
    exact andIntro hC (oraclePrefixAllElim lt Q u n k z ρ Δ
      (andRight (andRight (andRight (inc _ _ P)))) hC (inc _ _ hk) (inc _ _ hz))

#print axioms prefixCellCorrect
end ParameterFreeReaders.Buchholz.ID.ND
