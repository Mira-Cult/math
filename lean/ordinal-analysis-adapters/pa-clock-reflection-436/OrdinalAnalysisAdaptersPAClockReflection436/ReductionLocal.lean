import OrdinalAnalysisAdaptersPAClockReflection436.SignedPrincipalDual
import OrdinalAnalysisAdaptersPAClockReflection436.PreproofElementaryStep
import OrdinalAnalysisAdaptersPAClockReflection436.SequentSetLaws
import OrdinalAnalysisAdaptersPAClockReflection436.PreproofMetadata
import OrdinalAnalysisAdaptersPAClockReflection436.CNFPlusStrict
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def sequentCut (A l r:M):M := appendM (deleteM (flipM A) l) (deleteM A r)
def subSeq (a b:M):Prop:=∀ p, member p a→member p b
theorem memberCut (A l r p:M):member p (sequentCut A l r)↔
    (member p l∧p≠flipM A)∨(member p r∧p≠A) := by
  rw [sequentCut,memberAppend,memberDelete,memberDelete]
theorem subSeqTrans {a b c:M}(h:subSeq a b)(k:subSeq b c):subSeq a c:=fun p hp=>k p (h p hp)

/-- Contract for a retained-principal unary Tait introduction on
the actual raw signed sequent. Side formulas may be omitted or
repeated in its premise. -/
def unaryIntro (b w child:M):Prop:=subSeq child (consN b w)
def pairIntro (a b w child:M):Prop:=subSeq child (consN a (consN b w))

/-- A binary disjunctive premise actually used by the installed
identity and source-ingress templates is normalized without changing
its child's sequent. The intermediate sequent contains only the
first disjunct and the full retained side context. -/
theorem twoDisjunctSteps (a b w child:M)(h:pairIntro a b w child):
    unaryIntro a w (consN a w)∧unaryIntro b (consN a w) child := by
  refine ⟨fun p hp=>hp,?_⟩
  intro p hp
  have h':=h p hp
  rw [memberCons,memberCons] at h' ⊢
  rcases h' with eq|eq|mem
  · exact .inr (.inl eq)
  · exact .inl eq
  · exact .inr (.inr mem)

/-- Commutation of R past an unaffected unary inference, using
literal deletion and concatenation. -/
theorem reduceCommute (A b l r child:M)(h:unaryIntro b r child):
    unaryIntro b (sequentCut A l r) (sequentCut A l child) := by
  intro p hp
  rw [memberCut] at hp
  apply (memberCons _ _ _).mpr
  rcases hp with hL|⟨hR,ne⟩
  · exact .inr ((memberCut _ _ _ _).mpr (.inl hL))
  · rcases (memberCons _ _ _).mp (h p hR) with hb|hr
    · exact .inl hb
    · exact .inr ((memberCut _ _ _ _).mpr (.inr ⟨hr,ne⟩))

/-- Principal redex with a single selected disjunct/existential
instance. The left child is obtained by the matching inversion; the
right child is recursive R. The lower cut erases exactly the matching
principal pair, even with repetitions and retained side formulas. -/
theorem reducePrincipal (A b l r inverted child:M)
    (hI:subSeq inverted (consN (flipM b) (deleteM (flipM A) l)))
    (hC:unaryIntro b r child):
    subSeq (sequentCut b inverted (sequentCut A l child)) (sequentCut A l r) := by
  intro p hp
  rcases (memberCut _ _ _ _).mp hp with ⟨left,ne⟩|⟨right,ne⟩
  · rcases (memberCons _ _ _).mp (hI p left) with e|q
    · exact False.elim (ne e.symm)
    · exact (memberCut _ _ _ _).mpr (.inl ((memberDelete _ _ _).mp q))
  · rcases (memberCut _ _ _ _).mp right with h|⟨h,na⟩
    · exact (memberCut _ _ _ _).mpr (.inl h)
    · rcases (memberCons _ _ _).mp (hC p h) with e|q
      · exact False.elim (ne e.symm)
      · exact (memberCut _ _ _ _).mpr (.inr ⟨q,na⟩)

/-- Exact local reduction of the installed two-component disjunction
form of a principal redex. Invert the left premise twice, and use
two strictly lower logical-rank cuts in sequence. -/
theorem reducePrincipalPair (A a b l r i₁ i₂ child:M)
    (h₁:subSeq i₁ (consN (flipM a) (deleteM (flipM A) l)))
    (h₂:subSeq i₂ (consN (flipM b) (deleteM (flipM A) l)))
    (hc:pairIntro a b r child):
    subSeq (sequentCut b i₂ (sequentCut a i₁ (sequentCut A l child))) (sequentCut A l r) := by
  have hC:unaryIntro a (consN b r) child:=hc
  have hR:=reducePrincipal A a l (consN b r) i₁ child h₁ hC
  have hC' : unaryIntro b (sequentCut A l r) (sequentCut a i₁ (sequentCut A l child)) := by
    intro p hp
    rcases (memberCut _ _ _ _).mp (hR p hp) with h|⟨h,ne⟩
    · exact (memberCons _ _ _).mpr (.inr ((memberCut _ _ _ _).mpr (.inl h)))
    · rcases (memberCons _ _ _).mp h with e|q
      · exact (memberCons _ _ _).mpr (.inl e)
      · exact (memberCons _ _ _).mpr (.inr ((memberCut _ _ _ _).mpr (.inr ⟨q,ne⟩)))
  intro p hp
  rcases (memberCut _ _ _ _).mp hp with ⟨h,ne⟩|⟨h,ne⟩
  · rcases (memberCons _ _ _).mp (h₂ p h) with e|q
    · exact False.elim (ne e.symm)
    · exact (memberCut _ _ _ _).mpr (.inl ((memberDelete _ _ _).mp q))
  · rcases (memberCons _ _ _).mp (hC' p h) with e|q
    · exact False.elim (ne e.symm)
    · exact q

/-- The actual R ordinal of a recursive child is strictly smaller
than the parent's R ordinal, regardless of the left premise. -/
theorem reduceRightOrdinal (a b c:M)(h:lessM b c=O):
    lessM (Aperture.PRA.LiteralDiagonal.Model.plusM a b) (Aperture.PRA.LiteralDiagonal.Model.plusM a c)=O:=plusStrictRight a b c h

/-- The genuine E assignment strictly dominates the reduced cut of
two exponentiated equal-height premises. -/
theorem eliminateCutOrdinal (a:M):
    lessM (Aperture.PRA.LiteralDiagonal.Model.plusM (consN a Z) (consN a Z)) (consN (appendM a (consN Z Z)) Z)=O := by
  rw [plusCons a Z (consN a Z) (show consN a (Z:M)≠Z from Equations.nz _),headCons,lessIrreflexive,ite_eq_left rfl,plusZeroLeft]
  rw [lessCons]
  have h:=ordinalIncrementStrict a
  rw [ite_eq_right (fun e=>by
    have q:=congrArg (lessM a) e
    rw [lessIrreflexive,h] at q
    exact Equations.nz _ q.symm)]
  exact h
#print axioms twoDisjunctSteps
#print axioms reduceCommute
#print axioms reducePrincipal
#print axioms reducePrincipalPair
#print axioms eliminateCutOrdinal
end PALogic.Spec.PA.Signed.Preproof
