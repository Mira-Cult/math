import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyReverseBuilders
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleCanonicalR
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RelativeTableBaseReady
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open ParameterFreeReaders.PackedWords (lengthPR)
variable {B : Bank} {history : PR 2} {op : PR 3} {i j oracle : Nat} {F : Formula}
abbrev ReadyBranchCellTotal (b : OracleReverseBank B (runtimeTruth history op) i j ltSymbol eqSymbol oracle F) :=
  ∀ (r k : NTerm),ReadyProof.D B history op [.row i r false] (.ex (tableCell i ltSymbol b.rel (r.rename Nat.succ) (k.rename Nat.succ) (.var 0)))
abbrev ReadyBranchCellUnique (b : OracleReverseBank B (runtimeTruth history op) i j ltSymbol eqSymbol oracle F) :=
  ∀ (r k x y : NTerm), ReadyProof.D B history op [tableCell i ltSymbol b.rel r k x,tableCell i ltSymbol b.rel r k y]
    (.arith eqSymbol [x,y] true)
def withEntryR (b : OracleReverseBank B (runtimeTruth history op) i j ltSymbol eqSymbol oracle F)
    (ct : ReadyBranchCellTotal b) (r e : NTerm) (tag : Nat) {Γ : Sequent} {q : Formula}
    (hr : .row i r false∈Γ)
    (body : ReadyProof.D B history op (tableCell i ltSymbol b.rel (shiftT2 r) (.var 1) (.var 0)::
      keyGraph tag (shiftT2 e) (.var 1)::(Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ))
      ((q.rename Nat.succ).rename Nat.succ)) :
    ReadyProof.D B history op Γ q := by
  apply withGraphR b.parity tableKeyPR [.num tag,e] rfl
  let G:=keyGraph tag (e.rename Nat.succ) (.var 0)
  let Γ₁:=G::Γ.map (Formula.rename Nat.succ)
  change ReadyProof.D B history op Γ₁ (q.rename Nat.succ)
  have ht : ReadyProof.D B history op Γ₁ (tableCellTotal i ltSymbol b.rel (r.rename Nat.succ) (.var 0)) := by
    apply ReadyProof.useSequent [.row i (r.rename Nat.succ) false] (ct (r.rename Nat.succ) (.var 0))
    intro a ha
    have h:=List.mem_singleton.mp ha
    subst a
    exact ReadyProof.hyp (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hr,rfl⟩))
  apply ReadyProof.existsElim ht
  simp only [Γ₁,List.map_cons]
  have hG : G.rename Nat.succ=keyGraph tag (shiftT2 e) (.var 1) := by unfold G keyGraph; rw [graphRename];rfl
  rw [hG]
  exact body
noncomputable def clauseR (b : OracleReverseBank B (runtimeTruth history op) i j ltSymbol eqSymbol oracle F)
    (C : RelativeReady B history op) (r : NTerm) {Γ : Sequent}
    (hr : .row i r false∈Γ) (hl : graphAtom lengthPR [r] (.num 1)∈Γ)
    (c : OracleClause) (hc : c∈analyticClauses ltSymbol eqSymbol oracle F) (τ : Nat→NTerm)
    (h : ∀ p∈cellRoster i ltSymbol b.rel r (c.cells.subst τ),ReadyProof.D B history op Γ p) :
    ReadyProof.D B history op Γ (c.result.subst τ) := by
  apply ReadyProof.useSequent (.row i r false::graphAtom lengthPR [r] (.num 1)::cellRoster i ltSymbol b.rel r (c.cells.subst τ))
    (oracleCanonicalClauseR history op C b.parity i j _ c hc b.hB b.hi b.hN b.hj b.hLt b.hEq r τ)
  intro p hp
  by_cases he:p=.row i r false
  · subst p; exact ReadyProof.hyp hr
  by_cases he':p=graphAtom lengthPR [r] (.num 1)
  · subst p; exact ReadyProof.hyp hl
  exact h p (by simpa [he,he'] using hp)

noncomputable def headerR (b : OracleReverseBank B (runtimeTruth history op) i j ltSymbol eqSymbol oracle F)
    (C : RelativeReady B history op) (r a : NTerm) : ReadyProof.D B history op [.row i r false,graphAtom pathSingletonPR [a] r]
      (tableCell i ltSymbol b.rel r (.num 0) a) := by
  let Γ:=[.row i r false,graphAtom pathSingletonPR [a] r]
  have d:=ReadyProof.useSequent [.row i r false] (C.branchTotal b.parity i j b.rel b.relScope b.hB b.hi b.hN b.hj b.hLt b.hEq r (.num 0))
    (fun q h=>by have he:=List.mem_singleton.mp h; subst q; exact ReadyProof.hyp (Γ:=Γ) List.mem_cons_self)
  change ReadyProof.D B history op Γ _
  apply ReadyProof.existsElim d
  rw [tableCellRename _ _ _ b.relScope]
  let r₁:=r.rename Nat.succ; let a₁:=a.rename Nat.succ
  let V:=branchValue i ltSymbol b.rel r₁ (.num 0) (.var 0)
  let G:=graphAtom pathSingletonPR [a₁] r₁
  let Δ:=[V,.row i r₁ false,G]
  change ReadyProof.D B history op Δ (tableCell i ltSymbol b.rel r₁ (.num 0) a₁)
  have hv : ReadyProof.D B history op Δ V:=ReadyProof.hyp List.mem_cons_self
  have he:=ReadyProof.useSequent [V] ⟨relativeBranchRoot b.parity i ltSymbol eqSymbol b.rel b.relScope b.hEq r₁ (.var 0),by apply relativeBranchRoot_ready⟩
    (fun q h=>by have he:=List.mem_singleton.mp h; subst q; exact hv)
  have hl : ReadyProof.D B history op Δ (graphAtom pathLookupPR [r₁,.num 0] a₁):=ReadyProof.useSequent [G] ⟨pathSingletonLookup b.parity a₁ r₁,by apply PRAReady.pathSingletonLookup⟩ (fun q h=>by
    have he:=List.mem_singleton.mp h; subst q
    exact ReadyProof.hyp (Γ:=Δ) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  -- Branch-root equality is oriented from the branch value to its
  -- original root; transport the lookup backwards.
  have hs : ReadyProof.D B history op Δ (.arith eqSymbol [r₁,.var 0] true) := by
    exact ReadyProof.useSequent [.arith eqSymbol [.var 0,r₁] true]
      ⟨eqSymClause eqSymbol b.hEq r₁ (.var 0),by apply PRAReady.eqSymClause⟩
      (fun q h=>by have hh:=List.mem_singleton.mp h; subst q; exact he)
  have ht : ReadyProof.D B history op Δ (graphAtom pathLookupPR [.var 0,.num 0] a₁):=ReadyProof.useSequent [graphAtom pathLookupPR [r₁,.num 0] a₁,.arith eqSymbol [r₁,.var 0] true]
    ⟨lookupTransportTable b.parity eqSymbol b.hEq r₁ (.var 0) (.num 0) a₁,by apply PRAReady.lookupTransportTable⟩ (fun q h=>by
      by_cases he:q=graphAtom pathLookupPR [r₁,.num 0] a₁
      · subst q; exact hl
      · have hh:q=.arith eqSymbol [r₁,.var 0] true:=by simpa [he] using h
        subst q; exact hs)
  exact ⟨tableCellIntro i ltSymbol b.rel b.relScope r₁ (.num 0) a₁ (.var 0) Δ hv.val ht.val,by apply tableCellIntro_ready <;> first | exact hv.property | exact ht.property⟩


#print axioms headerR
end ParameterFreeReaders.Buchholz.ID.ND
