import OrdinalAnalysisAdaptersPAClockReflection436.ProperCapRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def coreCapCongruencePR (leaf oldCap newCap:PR 1):PR 1:=
  eqIf (one (properCorePR leaf) (.proj 0)) (constant 1)
    (eqIf (one (coreCapPR oldCap) (.proj 0)) (one (coreCapPR newCap) (.proj 0)) (constant 1) .zero)
    (constant 1)
theorem coreCapCongruenceExact (leaf oldCap newCap:PR 1)(p:M):
    at1 (coreCapCongruencePR leaf oldCap newCap) p=O↔
      (properCore leaf p → coreCap oldCap p=coreCap newCap p) := by
  unfold coreCapCongruencePR at1
  simp only [eqIfE',oneE,Equations.proj,constE,Equations.zero,show (lit 1:M)=O from rfl]
  change (if properCore leaf p then _ else (O:M))=O↔_
  by_cases hp:properCore leaf p
  · rw [ite_eq_left hp]
    change (if coreCap oldCap p=coreCap newCap p then (O:M) else Z)=O↔_
    by_cases h:coreCap oldCap p=coreCap newCap p
    · rw [ite_eq_left h];exact ⟨fun _ _=>h,fun _=>rfl⟩
    · rw [ite_eq_right h];exact ⟨fun e=>False.elim (Equations.nz _ e.symm),fun e=>False.elim (h (e hp))⟩
  · rw [ite_eq_right hp];exact ⟨fun _ e=>False.elim (hp e),fun _=>rfl⟩

private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)

/-- A source-family extension with equal caps on the old accepted
leaf domain leaves every old proper preproof's carried cap exactly
unchanged, in every PRA model. This is induction over the literal
numeric code using the actual Boolean congruence check. -/
theorem coreCapCongrOnProper (leaf oldCap newCap:PR 1)
    (src:∀ q:M, at1 leaf q=O → at1 oldCap q=at1 newCap q)
    (p:M)(hp:properCore leaf p):coreCap oldCap p=coreCap newCap p := by
  apply (coreCapCongruenceExact leaf oldCap newCap p).mp _ hp
  apply strongBool1
  intro q ih
  apply (coreCapCongruenceExact leaf oldCap newCap q).mpr
  intro hq
  rw [capReadCore oldCap leaf q hq,capReadCore newCap leaf q hq]
  have prev (r:M)(hr:r<ₚq)(h:properCore leaf r):coreCap oldCap r=coreCap newCap r:=
    (coreCapCongruenceExact leaf oldCap newCap r).mp (ih r hr) h
  cases properCoreRead leaf q hq with
  | resource t m e =>
    simp only [capExt,t,ite_true]
  | acc t l h _ _ =>
    simp only [capExt,t,litNe 2 1 (by decide),ite_true,ite_false,prev _ l h]
  | cut t l r hl hr _ _ _ =>
    simp only [capExt,t,litNe 3 1 (by decide),litNe 3 2 (by decide),ite_true,ite_false,prev _ l hl,prev _ r hr]
  | invert t l hl _ _ _ =>
    simp only [capExt,t,litNe 4 1 (by decide),litNe 4 2 (by decide),litNe 4 3 (by decide),
      ite_true,ite_false,prev _ l hl]
  | reduce t l r hl hr _ _ _ _ _ =>
    simp only [capExt,t,litNe 5 1 (by decide),litNe 5 2 (by decide),litNe 5 3 (by decide),
      litNe 5 4 (by decide),ite_true,ite_false,prev _ l hl,prev _ r hr]
  | elim t l hl _ =>
    simp only [capExt,t,litNe 6 1 (by decide),litNe 6 2 (by decide),litNe 6 3 (by decide),
      litNe 6 4 (by decide),litNe 6 5 (by decide),ite_true,ite_false,prev _ l hl]
  | source t ok =>
    simp only [capExt,t,litNe 7 1 (by decide),litNe 7 2 (by decide),litNe 7 3 (by decide),
      litNe 7 4 (by decide),litNe 7 5 (by decide),litNe 7 6 (by decide),ite_true,ite_false,src _ ok]

#print axioms coreCapCongrOnProper
end PALogic.Spec.PA.Signed.Preproof
