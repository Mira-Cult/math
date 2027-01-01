import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressLeastPath

/-! Actual coded finite collection for arbitrary definable, total numerical
relations. This is full first-order induction on an internal length, not
external recursion over standard naturals. -/
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource Aperture.Bridge Aperture.PRA UniformHenkin
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressSequenceCollection : Ops M := modelOps parity s
local instance instModelOpenProgressSequenceCollection : Model M := modelPRA parity s
local notation "D" => s.Definable ES HE
local notation "E" => ModelExpr parity s

def sequenceOK (F : M→M→Prop) (n w : M) : Prop :=
  width w=n ∧ ∀ j,j<ₚ n→F j (slot j w)

def sequenceOKDef (F : M→M→Prop) (dF : D (fun xs : Fin 2→M=>F (xs 0) (xs 1))) :
    D (fun xs : Fin 2→M=>sequenceOK parity s F (xs 0) (xs 1)) := by
  let n : E 2 := ModelExpr.arg 0
  let w : E 2 := ModelExpr.arg 1
  let j' : E 3 := ModelExpr.arg 0
  let n' : E 3 := ModelExpr.arg 1
  let w' : E 3 := ModelExpr.arg 2
  let a := ModelExpr.slotTerm parity s j' w'
  let d1 := (ModelExpr.widthTerm parity s w).eq n
  let d2 := ((j'.lt n').neg.disj (j'.binary a dF)).all
  apply (d1.conj d2).congr
  intro xs
  change (mWidth parity s (xs 1)=xs 0 ∧
    (∀ j,¬mLt parity s j (xs 0)∨F j (mSlot parity s j (xs 1)))) ↔ _
  unfold sequenceOK
  constructor
  · rintro ⟨hw,h⟩
    refine ⟨hw,?_⟩
    intro j hj
    exact (h j).resolve_left (fun h=>h hj)
  · rintro ⟨hw,h⟩
    refine ⟨hw,?_⟩
    intro j
    by_cases hj : mLt parity s j (xs 0)
    · exact Or.inr (h j hj)
    · exact Or.inl hj

theorem sequenceExtend (F : M→M→Prop) (n w y : M)
    (h : sequenceOK parity s F n w) (hy : F n y) :
    sequenceOK parity s F (S n) (pathPush parity s w y) := by
  rcases h with ⟨hw,h⟩
  refine ⟨by rw [pathPushWidth parity s,hw],?_⟩
  intro j hj
  rcases ltOrEq (lePred hj) with hlt|he
  · have h' : j<ₚ width w := by rw [hw];exact hlt
    rw [pathPushOld parity s w y j h']
    exact h j hlt
  · subst j
    rw [←hw,pathPushLast parity s,hw]
    exact hy

theorem definableSequenceCollection (F : M→M→Prop)
    (dF : D (fun xs : Fin 2→M=>F (xs 0) (xs 1))) (total : ∀ j,∃ y,F j y) :
    ∀ n,∃ w,sequenceOK parity s F n w := by
  have d : D (fun xs : Fin 1→M=>∃ w,sequenceOK parity s F (xs 0) w) :=
    ((sequenceOKDef parity s F dF).reindex (Fin.cases 1 (fun _=>0) : Fin 2→Fin 2)).ex.congr (fun _=>Iff.rfl)
  apply definableInduction parity s (fun n=>∃ w,sequenceOK parity s F n w) d
  · exact ⟨Z,widthNil,fun j hj=>False.elim (noSuccZ j hj)⟩
  · intro n hn
    obtain ⟨w,hw⟩:=hn
    obtain ⟨y,hy⟩:=total n
    exact ⟨_,sequenceExtend parity s F n w y hw hy⟩

theorem sequenceCoherent (F : M→M→Prop) {m n v w : M}
    (functional : ∀ j a b,F j a→F j b→a=b)
    (hv : sequenceOK parity s F m v) (hw : sequenceOK parity s F n w)
    (j : M) (hm : j<ₚ m) (hn : j<ₚ n) : slot j v=slot j w :=
  functional j _ _ (hv.2 j hm) (hw.2 j hn)

#print axioms definableSequenceCollection
#print axioms sequenceCoherent
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
