import ParameterFreeReadersCoding.OracleCanonicalBindings
import ParameterFreeReadersCoding.OracleTaskTruth
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom GraphParity graphRename graphFunctional)
open Candidates (useSequent)
open Candidates.ND (Derives hyp andIntro andLeft andRight existsElim negIntro weaken contradiction)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def cellKeyTransport (i lt eq : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (r k l z : NTerm) :
    StandardProof B truth [tableCell i lt R r l z,(tableCell i lt R r k z).neg,.arith eq [k,l] false] := by
  let F:=tableCell i lt R (r.rename Nat.succ) (.var 0) (z.rename Nat.succ)
  have d:=StandardProof.equalityTransport (B:=B) (truth:=truth) eq hEq F k l
  have e (t : NTerm) : F.at t=tableCell i lt R r t z:=by
    unfold F Formula.at
    rw [tableCellSubst _ _ _ hR,shiftCancel,shiftCancel]; rfl
  rw [e,e] at d
  exact .weaken (by simp [Sequent.Sub]) d

/-- A canonical zero cell excludes every nonzero witness, using actual
key uniqueness and definitive-column uniqueness in the row calculus. -/
def canonicalTaskZero (parity : GraphParity truth) (i lt eq : Nat) (R : Formula)
    (hR : ∀ n∈R.free,n<2) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (r e k : NTerm) (tag : Nat) :
    Derives B truth [keyGraph tag e k,tableCell i lt R r k (.num 0)]
      (canonicalTask i lt R r tag e).neg := by
  let G:=keyGraph tag e k
  let Z:=tableCell i lt R r k (.num 0)
  let C:=canonicalTask i lt R r tag e
  let Γ:=[G,Z]
  -- Refute the positive existential witness directly.
  let A:=Formula.arith eq [.num 0,.num 0] false
  have d : Derives B truth (C::Γ) A := by
    apply existsElim (hyp List.mem_cons_self : Derives B truth (C::Γ) C)
    let P:=Formula.conj (keyGraph tag (shiftT2 e) (.var 1))
      (.conj (tableCell i lt R (shiftT2 r) (.var 1) (.var 0)) (active lt (.var 0)))
    let Γ₁:=(Formula.ex P)::(C::Γ).map (Formula.rename Nat.succ)
    change Derives B truth Γ₁ A
    apply existsElim (hyp List.mem_cons_self : Derives B truth Γ₁ (.ex P))
    let Δ:=P::Γ₁.map (Formula.rename Nat.succ)
    change Derives B truth Δ A
    let r₂:=shiftT2 r
    let e₂:=shiftT2 e
    let k₂:=shiftT2 k
    let G₂:=keyGraph tag e₂ k₂
    let Z₂:=tableCell i lt R r₂ k₂ (.num 0)
    have hP : Derives B truth Δ P:=hyp List.mem_cons_self
    have hG : Derives B truth Δ G₂ := by
      apply hyp
      apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      refine ⟨G.rename Nat.succ,?_,?_⟩
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨G,List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩)
      · unfold G G₂ keyGraph
        rw [graphRename,graphRename]; rfl
    have hZ : Derives B truth Δ Z₂ := by
      apply hyp
      apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      refine ⟨Z.rename Nat.succ,?_,?_⟩
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨Z,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),rfl⟩)
      · unfold Z Z₂
        rw [tableCellRename _ _ _ hR,tableCellRename _ _ _ hR]; rfl
    let K:=keyGraph tag e₂ (.var 1)
    let E:=Formula.arith eq [k₂,.var 1] true
    have he : Derives B truth Δ E := by
      apply useSequent [G₂,K] (graphFunctional parity eq hEq tableKeyPR [.num tag,e₂] rfl k₂ (.var 1))
      intro q h
      by_cases hh:q=G₂
      · subst q; exact hG
      · have he':q=K := by simpa [hh] using h
        subst q; exact andLeft hP
    let Z₁:=tableCell i lt R r₂ (.var 1) (.num 0)
    have hz : Derives B truth Δ Z₁ := by
      apply useSequent [Z₂,E] (cellKeyTransport i lt eq R hR hEq r₂ k₂ (.var 1) (.num 0))
      intro q h
      by_cases hh:q=Z₂
      · subst q; exact hZ
      · have he':q=E := by simpa [hh] using h
        subst q; exact he
    let L:=tableCell i lt R r₂ (.var 1) (.var 0)
    let Q:=Formula.arith eq [.var 0,.num 0] true
    have hq : Derives B truth Δ Q := by
      apply useSequent [L,Z₁] (relativeCellUnique parity i lt eq R hR hLt hEq r₂ (.var 1) (.var 0) (.num 0))
      intro q h
      by_cases hh:q=L
      · subst q; exact andLeft (andRight hP)
      · have he':q=Z₁ := by simpa [hh] using h
        subst q; exact hz
    exact contradiction (andRight (andRight hP))
      (useSequent [Q] (activeNotZero lt eq hLt hEq (.var 0)) (fun q h=>by
        have he':=List.mem_singleton.mp h; subst q; exact hq))
  change Derives B truth Γ C.neg
  exact negIntro (q:=A) d (numEqProof eq hEq 0 _)

#print axioms canonicalTaskZero
end ParameterFreeReaders.Buchholz.ID.ND
