import ParameterFreeReadersCoding.AnalyticEntryReadBase
set_option autoImplicit false
set_option maxRecDepth 512
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge Aperture.KB Aperture.Code
open PRSource (GraphParity graphAtom graphRename)
open Candidates (Guard graphGuard useSequent)
open Candidates.ND (Derives hyp andLeft andRight existsElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def taggedEnvTransport (eq oracle : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (W F : Formula) (t z u v : NTerm) {Γ : Sequent}
    (hd : Derives B truth Γ (taggedEntry eq oracle W F u t z))
    (he : Derives B truth Γ (.arith eq [u,v] true)) :
    Derives B truth Γ (taggedEntry eq oracle W F v t z) := by
  let A:=taggedEntry eq oracle W.shiftParams F (.var 0) (t.rename Nat.succ) (z.rename Nat.succ)
  have hA (x : NTerm) : A.at x=taggedEntry eq oracle W F x t z := by
    unfold A
    rw [Formula.at,taggedEntrySubst,shiftedAt,shiftCancel,shiftCancel]
    rfl
  have d:=StandardProof.equalityTransport (B:=B) eq hEq A u v
  rw [hA,hA] at d
  apply useSequent [taggedEntry eq oracle W F u t z,.arith eq [u,v] true]
  · exact d.weaken (by simp only [Sequent.Sub,List.map_cons,List.map_nil,Formula.neg,List.mem_cons,List.not_mem_nil,or_false];grind)
  · intro q hq
    by_cases h : q=taggedEntry eq oracle W F u t z
    · subst q;exact hd
    · have h':=List.mem_singleton.mp ((List.mem_cons.mp hq).resolve_left h)
      subst q;exact he

def taggedTagTransport (eq oracle : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (W F : Formula) (e z u v : NTerm) {Γ : Sequent}
    (hd : Derives B truth Γ (taggedEntry eq oracle W F e u z))
    (he : Derives B truth Γ (.arith eq [u,v] true)) :
    Derives B truth Γ (taggedEntry eq oracle W F e v z) := by
  let A:=taggedEntry eq oracle W.shiftParams F (e.rename Nat.succ) (.var 0) (z.rename Nat.succ)
  have hA (x : NTerm) : A.at x=taggedEntry eq oracle W F e x z := by
    unfold A
    rw [Formula.at,taggedEntrySubst,shiftedAt,shiftCancel,shiftCancel]
    rfl
  have d:=StandardProof.equalityTransport (B:=B) eq hEq A u v
  rw [hA,hA] at d
  apply useSequent [taggedEntry eq oracle W F e u z,.arith eq [u,v] true]
  · exact d.weaken (by simp only [Sequent.Sub,List.map_cons,List.map_nil,Formula.neg,List.mem_cons,List.not_mem_nil,or_false];grind)
  · intro q hq
    by_cases h : q=taggedEntry eq oracle W F e u z
    · subst q;exact hd
    · have h':=List.mem_singleton.mp ((List.mem_cons.mp hq).resolve_left h)
      subst q;exact he

/-- Literal readback of the exact entry under its actual key graph.
The existential decoder outputs are forced to equal the supplied
tag and environment; no oracle formula is evaluated metatheoretically. -/
def analyticEntryRead (parity : GraphParity truth) (eq oracle : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (W F : Formula) (k z t e : NTerm) :
    Derives B truth [analyticEntry eq oracle W F k z,graphAtom tableKeyPR [t,e] k]
      (taggedEntry eq oracle W F e t z) := by
  let Γ:=[analyticEntry eq oracle W F k z,graphAtom tableKeyPR [t,e] k]
  let P:=Formula.conj (graphAtom tableTagPR [shiftT2 k] (.var 1))
    (.conj (graphAtom tableEnvPR [shiftT2 k] (.var 0))
      (taggedEntry eq oracle W.shiftParams.shiftParams F (.var 0) (.var 1) (shiftT2 z)))
  have hd : Derives B truth Γ (.ex (.ex P)):=hyp List.mem_cons_self
  apply existsElim hd
  rw [taggedEntryRename]
  let Γ₁:=(Formula.ex P)::Γ.map (Formula.rename Nat.succ)
  apply existsElim (hyp List.mem_cons_self : Derives B truth Γ₁ (.ex P))
  rw [taggedEntryRename]
  let Δ:=P::Γ₁.map (Formula.rename Nat.succ)
  let k₂:=shiftT2 k
  let z₂:=shiftT2 z
  let t₂:=shiftT2 t
  let e₂:=shiftT2 e
  let W₂:=W.shiftParams.shiftParams
  change Derives B truth Δ (taggedEntry eq oracle W₂ F e₂ t₂ z₂)
  have hp : Derives B truth Δ P:=hyp List.mem_cons_self
  have ht : Derives B truth Δ (graphAtom tableTagPR [k₂] (.var 1)):=andLeft hp
  have he : Derives B truth Δ (graphAtom tableEnvPR [k₂] (.var 0)):=andLeft (andRight hp)
  have hs : Derives B truth Δ (taggedEntry eq oracle W₂ F (.var 0) (.var 1) z₂):=andRight (andRight hp)
  have hk : Derives B truth Δ (graphAtom tableKeyPR [t₂,e₂] k₂) := by
    apply hyp
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    refine ⟨(graphAtom tableKeyPR [t,e] k).rename Nat.succ,?_,?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩)
    · rw [graphRename,graphRename];rfl
  have hT : Derives B truth Δ (.arith eq [.var 1,t₂] true) := by
    apply useSequent [graphAtom tableKeyPR [t₂,e₂] k₂,graphAtom tableTagPR [k₂] (.var 1)]
      (tableTagEquality parity eq hEq t₂ e₂ k₂ (.var 1))
    intro q hq
    by_cases h : q=graphAtom tableKeyPR [t₂,e₂] k₂
    · subst q;exact hk
    · have h':=List.mem_singleton.mp ((List.mem_cons.mp hq).resolve_left h)
      subst q;exact ht
  have hE : Derives B truth Δ (.arith eq [.var 0,e₂] true) := by
    apply useSequent [graphAtom tableKeyPR [t₂,e₂] k₂,graphAtom tableEnvPR [k₂] (.var 0)]
      (tableEnvEquality parity eq hEq t₂ e₂ k₂ (.var 0))
    intro q hq
    by_cases h : q=graphAtom tableKeyPR [t₂,e₂] k₂
    · subst q;exact hk
    · have h':=List.mem_singleton.mp ((List.mem_cons.mp hq).resolve_left h)
      subst q;exact he
  exact taggedTagTransport eq oracle hEq W₂ F e₂ z₂ (.var 1) t₂
    (taggedEnvTransport eq oracle hEq W₂ F (.var 1) z₂ (.var 0) e₂ hs hE) hT

#print axioms analyticEntryRead
end ParameterFreeReaders.Buchholz.ID.ND
