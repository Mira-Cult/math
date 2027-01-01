import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressBranchShape

/-! The branch assignment is a definable total numerical graph. Its
value at address a is the entry appended by canonical stage a+1,
and every sufficiently long actual Skolem node reads that same entry.
No external sequence of standard stages is used. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource Aperture.Bridge Aperture.PRA UniformHenkin
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool}
variable (n d m : Nat) (parity : GraphParity base)
variable (s : Seed (nativeBank n d m) (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressBranchSequence : Ops M := modelOps parity s
local instance instModelOpenProgressBranchSequence : Model M := modelPRA parity s
local notation "D" => s.Definable ES HE
local notation "E" => ModelExpr parity s

def branchSlot (a x : M) := slot a (nodeWordM n d m parity s x)

theorem branchSlotStable (i : Nat) (j : Fin (layerTests n d i).length) (z b w a : M)
    (hw : pathOK parity s (outsideChild n d m parity s i) (outside n d m parity s i)
      (branchRoot n d m parity s j.val z) b w) :
    ∀ k,k≤ₚ b→S a≤ₚ k→
      branchSlot n d m parity s a (slot k w)=branchSlot n d m parity s a (slot (S a) w) := by
  let k : E 1 := ModelExpr.arg 0
  let node := ModelExpr.slotTerm parity s k (ModelExpr.param w)
  let value := ModelExpr.slotTerm parity s (ModelExpr.param a) node.wordTerm
  let target : M := branchSlot n d m parity s a (slot (S a) w)
  have hd : D (fun xs : Fin 1→M=>mLe parity s (xs 0) b→mLe parity s (S a) (xs 0)→
      branchSlot n d m parity s a (mSlot parity s (xs 0) w)=target) := by
    apply ((k.le (ModelExpr.param b)).neg.disj (((ModelExpr.param (S a)).le k).neg.disj
      (value.eq (ModelExpr.param target)))).congr
    intro xs
    change (¬mLe parity s (xs 0) b ∨ ¬mLe parity s (S a) (xs 0) ∨
      branchSlot n d m parity s a (mSlot parity s (xs 0) w)=target) ↔ _
    constructor
    · intro h hb ha
      exact (h.resolve_left (fun h=>h hb)).resolve_left (fun h=>h ha)
    · intro h
      by_cases hb : mLe parity s (xs 0) b
      · by_cases ha : mLe parity s (S a) (xs 0)
        · exact Or.inr (Or.inr (h hb ha))
        · exact Or.inr (Or.inl ha)
      · exact Or.inl hb
  apply definableInduction parity s (fun k=>k≤ₚ b→S a≤ₚ k→
    branchSlot n d m parity s a (slot k w)=target) hd
  · intro _ ha
    exact False.elim (noSuccZ a ha)
  · intro k ih hk ha
    rcases ltOrEq (lePred ha) with hlt|he
    · have prev := branchNodeInvariant n d m parity s i j z b w hw k (leTrans (leStep _) hk)
      have hc := hw.2.2.2 k hk
      have h := taggedChild n d m parity s i j _ _ prev.1 hc.1.1
      unfold branchSlot at *
      rw [h.2.2.1,pathPushOld parity s _ _ _ (by rw [prev.2.2];exact hlt)]
      exact ih (leTrans (leStep _) hk) hlt
    · rw [←he]

def branchAssignment (i j : Nat) (z a v : M) : Prop :=
  ∃ x,branchEndpoint n d m parity s i j z (S a) x ∧ branchSlot n d m parity s a x=v

def branchAssignmentDef (i j : Nat) (z : M) :
    D (fun xs : Fin 2→M=>branchAssignment n d m parity s i j z (xs 0) (xs 1)) := by
  let x : E 3 := ModelExpr.arg 0
  let a : E 3 := ModelExpr.arg 1
  let v : E 3 := ModelExpr.arg 2
  let p := a.succ.binary x (branchEndpointDef n d m parity s i j z)
  let q := (ModelExpr.slotTerm parity s a x.wordTerm).eq v
  exact (p.conj q).ex.congr (fun _=>Iff.rfl)

theorem branchAssignmentTotal (i : Nat) (hi : i<m) (j : Nat) (z : M)
    (hroot : outside n d m parity s i (branchRoot n d m parity s j z)) (a : M) :
    ∃ v,branchAssignment n d m parity s i j z a v := by
  obtain ⟨x,hx⟩ := branchEndpointTotal n d m parity s i hi j z hroot (S a)
  exact ⟨_,x,hx,rfl⟩

theorem branchAssignmentUnique {i j : Nat} {z a u v : M}
    (hu : branchAssignment n d m parity s i j z a u)
    (hv : branchAssignment n d m parity s i j z a v) : u=v := by
  obtain ⟨x,hx,hu⟩:=hu
  obtain ⟨y,hy,hv⟩:=hv
  have he := pathEndpointUnique parity s hx hy
  rw [←hu,←hv,he]

/-- Read an arbitrary sufficiently long genuine node against the
canonical definable assignment, including nonstandard addresses. -/
theorem branchAssignmentPrefix (i : Nat) (j : Fin (layerTests n d i).length) (z a b v x : M)
    (hv : branchAssignment n d m parity s i j.val z a v)
    (hx : branchEndpoint n d m parity s i j.val z b x) (ha : a<ₚ b) :
    branchSlot n d m parity s a x=v := by
  obtain ⟨y,hy,hv⟩:=hv
  obtain ⟨u,hu,hy⟩:=hy
  obtain ⟨w,hw,hx⟩:=hx
  have e := pathCoherent parity s _ _ _ b (S a) w u hw hu (S a) ha (leR _)
  rw [←hx,branchSlotStable n d m parity s i j z b w a hw b (leR _) ha,e,hy,hv]

theorem branchEndpointValid (i : Nat) (hi : i<m) (j : Fin (layerTests n d i).length)
    (z a x : M) (hroot : outside n d m parity s i (branchRoot n d m parity s j.val z))
    (hx : branchEndpoint n d m parity s i j.val z a x) :
    Skolem.modelValid parity s i (Prenex.convert ((layerTests n d i)[j]).neg)
      (nodeWordM n d m parity s x) z := by
  obtain ⟨y,hy⟩:=branchEndpointTotal n d m parity s i hi j.val z hroot (S a)
  have hc := pathEndpointNext parity s hx hy
  have hinv := branchEndpointInvariant n d m parity s i j z a x hx
  have h := taggedChild n d m parity s i j x y hinv.1 hc.1.1
  rw [←hinv.2.1]
  exact h.2.2.2.2

#print axioms branchSlotStable
#print axioms branchAssignmentDef
#print axioms branchAssignmentTotal
#print axioms branchAssignmentPrefix
#print axioms branchEndpointValid
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
