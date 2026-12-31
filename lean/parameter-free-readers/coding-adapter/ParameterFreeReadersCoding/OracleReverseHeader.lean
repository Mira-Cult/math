import ParameterFreeReadersCoding.OracleReverseContext
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphRename)
open Candidates (useSequent)
open Candidates.ND (Derives hyp existsElim)
variable {B : Bank} {truth : Nat→List Nat→Bool} {i j lt eq oracle : Nat} {F : Formula}

noncomputable def OracleReverseBank.header (b : OracleReverseBank B truth i j lt eq oracle F)
    (r a : NTerm) : Derives B truth [.row i r false,graphAtom pathSingletonPR [a] r]
      (tableCell i lt b.rel r (.num 0) a) := by
  let Γ:=[.row i r false,graphAtom pathSingletonPR [a] r]
  have d:=useSequent [.row i r false] (relativeBranchTotal b.parity i j lt eq b.rel b.relScope b.hB b.hi b.hN b.hj b.hLt b.hEq r (.num 0))
    (fun q h=>by have he:=List.mem_singleton.mp h; subst q; exact hyp (Γ:=Γ) List.mem_cons_self)
  change Derives B truth Γ _
  apply existsElim d
  rw [tableCellRename _ _ _ b.relScope]
  let r₁:=r.rename Nat.succ; let a₁:=a.rename Nat.succ
  let V:=branchValue i lt b.rel r₁ (.num 0) (.var 0)
  let G:=graphAtom pathSingletonPR [a₁] r₁
  let Δ:=[V,.row i r₁ false,G]
  change Derives B truth Δ (tableCell i lt b.rel r₁ (.num 0) a₁)
  have hv : Derives B truth Δ V:=hyp List.mem_cons_self
  have he:=useSequent [V] (relativeBranchRoot b.parity i lt eq b.rel b.relScope b.hEq r₁ (.var 0))
    (fun q h=>by have he:=List.mem_singleton.mp h; subst q; exact hv)
  have hl : Derives B truth Δ (graphAtom pathLookupPR [r₁,.num 0] a₁):=useSequent [G] (pathSingletonLookup b.parity a₁ r₁) (fun q h=>by
    have he:=List.mem_singleton.mp h; subst q
    exact hyp (Γ:=Δ) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  -- Branch-root equality is oriented from the branch value to its
  -- original root; transport the lookup backwards.
  have hs : Derives B truth Δ (.arith eq [r₁,.var 0] true) := by
    apply useSequent [.arith eq [.var 0,r₁] true] _ (fun q h=>by have hh:=List.mem_singleton.mp h; subst q; exact he)
    apply guardedArithmetic [⟨eq,[.var 0,r₁],true⟩] ⟨eq,[r₁,.var 0],true⟩
    intro env h
    exact (b.hEq _ _).mpr ((b.hEq _ _).mp (h ⟨eq,[.var 0,r₁],true⟩ List.mem_cons_self)).symm
  have ht : Derives B truth Δ (graphAtom pathLookupPR [.var 0,.num 0] a₁):=useSequent [graphAtom pathLookupPR [r₁,.num 0] a₁,.arith eq [r₁,.var 0] true]
    (lookupTransportTable b.parity eq b.hEq r₁ (.var 0) (.num 0) a₁) (fun q h=>by
      by_cases he:q=graphAtom pathLookupPR [r₁,.num 0] a₁
      · subst q; exact hl
      · have hh:q=.arith eq [r₁,.var 0] true:=by simpa [he] using h
        subst q; exact hs)
  exact tableCellIntro i lt b.rel b.relScope r₁ (.num 0) a₁ (.var 0) Δ hv ht

#print axioms OracleReverseBank.header
end ParameterFreeReaders.Buchholz.ID.ND
