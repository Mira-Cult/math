import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressExtraction
import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardFiniteEpsilon
import ParameterFreeReaders.BuchholzIDTraversalWF
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open Ordinal ParameterFreeReaders.Buchholz
open scoped Ordinal
noncomputable section
variable (R : Nat→Nat→Prop) [IsWellOrder Nat R] (baseTruth : Nat→List Nat→Bool) (r p b : Nat)

/-- One fixed finite ordinary source term: the parameter valuation may
vary, but neither the operator syntax, proof, grade nor cut degree may
vary. This is stronger than existence of unrelated proofs for each
threshold. -/
structure UniformProgressSource (B : Bank) where
  proof : Proof
  initial : proof.initial
  closed : proof.closed
  grade : proof.grade≤B.operators.length
  valid : ∀ y,LogicalValid B (thresholdTruth R baseTruth p y) proof
  conclusion : (proof.sequent B).Sub [E r p,P p (.num b) true]

theorem progressSourceBound (hpr : r≠p) (hR : ∀ z x,baseTruth r [z,x]=true ↔ R z x)
    (B : Bank) (hB : B.scoped) (hm : 0<B.operators.length)
    (top : ∀ y,¬R b y) (d : UniformProgressSource R baseTruth r p b B) :
    Ordinal.type R<finiteLevelOrdinal B.operators.length := by
  let s := compileLegal B baseTruth B.operators.length hm d.proof d.initial d.grade
  have hAllowed : AllowedSequent r p (d.proof.sequent B) := by
    intro f hf
    rcases List.mem_cons.mp (d.conclusion _ hf) with rfl|hf
    · exact Allowed.progress
    · have he := List.mem_singleton.mp hf; subst f; exact Allowed.lit p _ true
  have hUniform : UniformIndex R baseTruth p B s.raw.proof := by
    intro y
    apply normalizedIndex B _ _ (d.valid y) d.closed
    intro f hf
    rcases List.mem_cons.mp (d.conclusion _ hf) with rfl|hf
    · simp [E,Ebody,P,Formula.pos]
    · have he:=List.mem_singleton.mp hf; subst f; trivial
  have hsΓ : s.raw.proof.sequent B=d.proof.sequent B := EIterSequent B d.proof _
  have hBound := actualThresholdRank R baseTruth r p b hpr hR hB s hUniform (by rwa [hsΓ])
  have hEmbed (y : Nat) : thresholds R baseTruth r p b (s.raw.proof.sequent B) y := by
    refine ⟨top y,?_⟩
    intro f hf hn
    rw [hsΓ] at hf
    rcases List.mem_cons.mp (d.conclusion _ hf) with h|h
    · contradiction
    · have he:=List.mem_singleton.mp h;subst f
      exact fun hv=>top y ((thresholdPos R baseTruth p b y).1 hv)
  let e : R ↪r relation R (thresholds R baseTruth r p b (s.raw.proof.sequent B)) := {
    toFun := fun y=>⟨y,hEmbed y⟩
    inj' := fun x y he=>congrArg Subtype.val he
    map_rel_iff' := by intro x y; rfl }
  have hRaw := compileRawRootBound B baseTruth B.operators.length hm d.proof d.initial d.grade
  change LT s.raw.term (D 0 (wrapIter B.operators.length d.proof.degree (Buchholz.B B.operators.length 3))) at hRaw
  rw [wrapIterB] at hRaw
  have hLabel : ordinalLabel s<finiteLevelOrdinal B.operators.length :=
    (Ordinal.typein_lt_typein countableRelation).2 (ParameterFreeReaders.Buchholz.trans hRaw (collapsedTowerBelow _ _))
  have hpow : ω^ordinalLabel s<finiteLevelOrdinal B.operators.length := by
    rw [←finiteLevelEpsilon hm]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 hLabel
  exact (e.ordinal_type_le.trans hBound).trans_lt hpow

#print axioms progressSourceBound
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
