import Mathlib.Computability.PartrecCode
import Mathlib.SetTheory.Ordinal.Arithmetic

/-! # Uniform proof-free selector obstruction

The self-index is the actual universal-evaluator/specialization construction.
Source acceptance is an explicit extra premise on that particular index;
semantic equality of programs alone does not yield a proof in a source theory.
-/

set_option autoImplicit false

namespace OrdinalAnalysis.UniformSelectorObstruction

open Nat.Partrec Nat.Partrec.Code Encodable Denumerable
open Computable

/-- The universal self-call template used in Rogers' recursion theorem. -/
def selfCall (x y : Nat) : Part Nat :=
  eval (ofNat Code x) x >>= fun b => eval (ofNat Code b) y

theorem selfCallPartrec : Partrec₂ selfCall :=
  (eval_part.comp ((Computable.ofNat _).comp fst) fst).bind
    (eval_part.comp ((Computable.ofNat _).comp snd) (snd.comp fst)).to₂

/-- Only a single finite builder computation is needed at the self-index. -/
structure DiagonalTemplate (f : Code → Code) where
  decoder : Code
  builder : Code
  decoderLaw : ∀ x y, eval decoder (Nat.pair x y) = selfCall x y
  builderSelfLaw :
    eval builder (encode builder) =
      Part.some (encode (f (curry decoder (encode builder))))

def DiagonalTemplate.index {f : Code → Code} (d : DiagonalTemplate f) : Code :=
  curry d.decoder (encode d.builder)

theorem DiagonalTemplate.fixed {f : Code → Code} (d : DiagonalTemplate f) :
    eval d.index = eval (f d.index) := by
  funext y
  change eval (curry d.decoder (encode d.builder)) y =
    eval (f (curry d.decoder (encode d.builder))) y
  rw [eval_curry, d.decoderLaw]
  simp [selfCall, d.builderSelfLaw]

/-- The index constructor is actual partial recursive code, with no
acceptance/WO claim inferred from its semantic existence. -/
theorem diagonalTemplate_exists (f : Code → Code) (hf : Computable f) :
    Nonempty (DiagonalTemplate f) := by
  obtain ⟨g,hg⟩ := exists_code.1 selfCallPartrec
  let F : Nat → Code := fun x => f (curry g x)
  have hF : Computable F :=
    hf.comp (primrec₂_curry.comp (_root_.Primrec.const g) _root_.Primrec.id).to_comp
  obtain ⟨b,hb⟩ := exists_code.1 hF
  refine ⟨⟨g,b,?_,?_⟩⟩
  · intro x y
    simp [hg,Part.map_id']
  · simp [hb,F]

/-- A binary strict relation represented by the actual partial-recursive code,
with true represented by one. Totality is a separate source obligation. -/
def CodeRelation (p : Code) (x y : Nat) : Prop :=
  1 ∈ eval p (Nat.pair x y)

/-- Effective or noneffective embeddings into a named target order can both
be ruled out by the successor-cut counter premise; this contract only asks
for the mathematical embedding. -/
def Embeds {A : Type*} (p : Code) (r : A → A → Prop) : Prop :=
  ∃ f : Nat → A, Function.Injective f ∧
    ∀ x y, CodeRelation p x y ↔ r (f x) (f y)

theorem embeds_congr {A : Type*} {p q : Code} {r : A → A → Prop}
    (h : eval p = eval q) : Embeds p r ↔ Embeds q r := by
  simp only [Embeds, CodeRelation, h]

/-- Actual ordinal type comparison discharges the strict-capacity premise for
small (in particular numerical) represented well-orders. -/
theorem noEmbedding_of_type_lt {p : Code} {A : Type} {r : A → A → Prop}
    [IsWellOrder Nat (CodeRelation p)] [IsWellOrder A r]
    (h : Ordinal.type r < Ordinal.type (CodeRelation p)) : ¬ Embeds p r := by
  intro e
  obtain ⟨f,hf,hr⟩ := e
  let g : CodeRelation p ↪r r := ⟨⟨f,hf⟩,fun {a b} => (hr a b).symm⟩
  exact (not_lt_of_ge g.ordinal_type_le) h

/-- In particular a literal presentation of the one-point successor extension
has no embedding into the original cut. The exact presentation equality is
an input obligation, not a property of arbitrary program indices. -/
theorem noEmbedding_successor {p : Code} {A : Type} {r : A → A → Prop}
    [IsWellOrder Nat (CodeRelation p)] [IsWellOrder A r]
    (h : Ordinal.type (CodeRelation p) = Order.succ (Ordinal.type r)) :
    ¬ Embeds p r := by
  apply noEmbedding_of_type_lt
  rw [h]
  exact Order.lt_succ _

/-- A particular fixed index that has actually passed source admission
contradicts a selector claiming to bound every accepted presentation. The
successor-cut premise is independent mathematical nonembeddability. -/
theorem acceptedFixedIndexObstruction
    (s : Code → Nat) (q : Nat → Code)
    (A : Nat → Type*) (r : ∀ n, A n → A n → Prop)
    (Accepted : Code → Prop)
    (d : DiagonalTemplate (fun p => q (s p)))
    (admitted : Accepted d.index)
    (tooLarge : ∀ n, ¬ Embeds (q n) (r n)) :
    ¬ ∀ p, Accepted p → Embeds p (r (s p)) := by
  intro all
  have h : Embeds d.index (r (s d.index)) := all d.index admitted
  exact tooLarge (s d.index) ((embeds_congr d.fixed).mp h)

/-- Source-verified transport is explicit: an arbitrary relation
SourceEq (e.g. existence of an object proof of exact comparator equality)
must be supplied for the fixed index, and must permit transport of source
acceptance. Neither is inferred from extensional evaluation equality. -/
theorem verifiedFixedIndexObstruction
    (s : Code → Nat) (q : Nat → Code)
    (A : Nat → Type*) (r : ∀ n, A n → A n → Prop)
    (Accepted : Code → Prop) (SourceEq : Code → Code → Prop)
    (d : DiagonalTemplate (fun p => q (s p)))
    (verified : SourceEq d.index (q (s d.index)))
    (fixedCutAccepted : ∀ n, Accepted (q n))
    (transport : ∀ p z, SourceEq p z → Accepted z → Accepted p)
    (tooLarge : ∀ n, ¬ Embeds (q n) (r n)) :
    ¬ ∀ p, Accepted p → Embeds p (r (s p)) :=
  acceptedFixedIndexObstruction s q A r Accepted d
    (transport _ _ verified (fixedCutAccepted _)) tooLarge

/-- If the supplied admission domain is semantically invariant under
evaluation equality, the actual computable selector and cut-code constructor
already give the negative theorem. This stronger assumption should NOT be
silently imposed on a syntactic source proof checker. -/
theorem extensionalAcceptanceObstruction
    (s : Code → Nat) (q : Nat → Code) (hs : Computable s) (hq : Computable q)
    (A : Nat → Type*) (r : ∀ n, A n → A n → Prop)
    (Accepted : Code → Prop)
    (fixedCutAccepted : ∀ n, Accepted (q n))
    (transport : ∀ p z, eval p = eval z → Accepted z → Accepted p)
    (tooLarge : ∀ n, ¬ Embeds (q n) (r n)) :
    ¬ ∀ p, Accepted p → Embeds p (r (s p)) := by
  obtain ⟨d⟩ := diagonalTemplate_exists _ (hq.comp hs)
  exact verifiedFixedIndexObstruction s q A r Accepted
    (fun p z => eval p = eval z) d d.fixed fixedCutAccepted transport tooLarge

#print axioms selfCallPartrec
#print axioms DiagonalTemplate.fixed
#print axioms diagonalTemplate_exists
#print axioms noEmbedding_of_type_lt
#print axioms noEmbedding_successor
#print axioms acceptedFixedIndexObstruction
#print axioms verifiedFixedIndexObstruction
#print axioms extensionalAcceptanceObstruction

end OrdinalAnalysis.UniformSelectorObstruction
