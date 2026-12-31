import ParameterFreeReadersCoding.AppSourceTransitions
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives theoremIn existsElim hyp weaken)
open Aperture.Bridge
open PRSource (graphAtom graphBody total prGraphTotal GraphParity)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def discharge {Γ : Sequent} {q : Formula} (as : Sequent)
    (d : Derives B truth (as++Γ) q) (h : ∀ a∈as,Derives B truth Γ a) : Derives B truth Γ q :=
  match as with
  | []=>d
  | a::as=>discharge as
      (by
        apply StandardProof.cut _ a
        · exact .weaken (by simp only [Sequent.Sub,List.mem_cons,List.map_append,List.mem_append]; grind) (h a List.mem_cons_self)
        · exact .weaken (by simp only [Sequent.Sub,List.mem_cons,List.map_cons,List.map_append]; grind) d)
      (fun p hp=>h p (List.mem_cons_of_mem _ hp))

def useSequent {Γ : Sequent} {q : Formula} (as : Sequent)
    (d : StandardProof B truth (q::as.map Formula.neg))
    (h : ∀ a∈as,Derives B truth Γ a) : Derives B truth Γ q :=
  discharge as (.weaken (by simp only [Sequent.Sub,List.mem_cons,List.map_append,List.mem_append]; grind) d) h

/-- Literal output binding using the exact all-arity PR graph totality
compiler.  The continuation receives the new numeric variable and
its genuine graph assumption. -/
def withGraph (parity : GraphParity truth) {n : Nat} (p : PR n) (xs : List NTerm) (hxs : xs.length=n)
    {Γ : Sequent} {q : Formula}
    (body : Derives B truth (graphBody p xs::Γ.map (Formula.rename Nat.succ)) (q.rename Nat.succ)) :
    Derives B truth Γ q := existsElim (theoremIn (prGraphTotal parity p xs hxs)) body

theorem instRename (C : Formula) (t : NTerm) (ρ : Nat→NTerm) (r : Nat→Nat) :
    (inst C t ρ).rename r=inst C (t.rename r) (fun i=>(ρ i).rename r) := by
  rw [Formula.rename_as_subst,inst_subst,NTerm.rename_as_subst]
  rfl

theorem compSubst (s : RuntimeSymbols) (C : Formula) (t e : NTerm) (ρ σ : Nat→NTerm) :
    (comp s C t e ρ).subst σ=comp s C (t.subst σ) (e.subst σ) (fun i=>(ρ i).subst σ) := by
  simp only [comp,Formula.subst,Formula.neg_subst,inst_subst,evalOK_subst,ParameterFreeReaders.Buchholz.ID.renameShiftSub]
  rfl

theorem compRename (s : RuntimeSymbols) (C : Formula) (t e : NTerm) (ρ : Nat→NTerm) (r : Nat→Nat) :
    (comp s C t e ρ).rename r=comp s C (t.rename r) (e.rename r) (fun i=>(ρ i).rename r) := by
  rw [Formula.rename_as_subst,compSubst,NTerm.rename_as_subst,NTerm.rename_as_subst]
  rfl

#print axioms useSequent
#print axioms withGraph
end ParameterFreeReaders.Buchholz.ID.Candidates
