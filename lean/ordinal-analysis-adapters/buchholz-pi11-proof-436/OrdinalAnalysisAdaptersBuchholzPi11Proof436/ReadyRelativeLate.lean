import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyRelativeTableHelpersR
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RelativeTableBaseReady
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
variable {B : Bank} {history : PR 2} {op : PR 3}

def relativeCellLateR (i : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (r k x j z : NTerm) (Γ : Sequent)
    (d : ReadyProof.D B history op Γ (tableAgreement i ltSymbol R r k x))
    (hj : ReadyProof.D B history op Γ (.arith ltSymbol [j,k.succ] true))
    (cell : ReadyProof.D B history op Γ (tableCell i ltSymbol R r j z)) :
    ReadyProof.D B history op Γ (graphAtom pathLookupPR [x,j] z) := by
  -- Use explicit proof-data hypotheses rather than assume an
  -- unproved proof-renaming operation on an arbitrary context.
  apply ReadyProof.useSequent [tableAgreement i ltSymbol R r k x,.arith ltSymbol [j,k.succ] true,tableCell i ltSymbol R r j z] _ (by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    by_cases e : q=tableAgreement i ltSymbol R r k x
    · subst q; exact d
    · have h:=hq.resolve_left e
      by_cases e' : q=.arith ltSymbol [j,k.succ] true
      · subst q; exact hj
      · have he:=h.resolve_left e'; subst q; exact cell)
  let A:=tableAgreement i ltSymbol R r k x
  let H:=Formula.arith ltSymbol [j,k.succ] true
  let C:=tableCell i ltSymbol R r j z
  let Δ:=[A,H,C]
  apply ReadyProof.existsElim (ReadyProof.hyp (by simp [Δ]) : ReadyProof.D B history op Δ C)
  rw [graphRename]
  let r':=r.rename Nat.succ
  let k':=k.rename Nat.succ
  let x':=x.rename Nat.succ
  let j':=j.rename Nat.succ
  let z':=z.rename Nat.succ
  let y : NTerm:=.var 0
  have hsucc (x : NTerm) : x.succ.rename Nat.succ=(x.rename Nat.succ).succ := by cases x <;> rfl
  have hA : A.rename Nat.succ=tableAgreement i ltSymbol R r' k' x' := by
    unfold A; rw [Formula.rename_as_subst,tableAgreementSubst _ _ _ hR]; rfl
  unfold Δ H
  simp only [List.map_cons,List.map_nil,hA,Formula.rename,hsucc]
  let V:=branchValue i ltSymbol R r' j' y
  let L:=graphAtom pathLookupPR [y,j'] z'
  let Δ':=[Formula.conj V L,tableAgreement i ltSymbol R r' k' x',.arith ltSymbol [j',k'.succ] true,C.rename Nat.succ]
  change ReadyProof.D B history op Δ' (graphAtom pathLookupPR [x',j'] z')
  have hv : ReadyProof.D B history op Δ' (.conj V L) := ReadyProof.hyp List.mem_cons_self
  exact tableAgreeElimR history op i R hR r' k' x' j' y z' Δ'
    (ReadyProof.hyp (by simp [Δ'])) (ReadyProof.hyp (by simp [Δ'])) (ReadyProof.andLeft hv) (ReadyProof.andRight hv)


#print axioms relativeCellLateR
end ParameterFreeReaders.Buchholz.ID.ND
