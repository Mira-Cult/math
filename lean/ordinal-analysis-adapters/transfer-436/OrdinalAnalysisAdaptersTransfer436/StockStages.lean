import OrdinalAnalysisAdaptersTransfer436.StockTransfer
import OrdinalAnalysis.WeakBaseTransfer

/-!
# Finite sort bounds for sequences of Stock proofs

Search terms · Zω union | finite support | stage coherence | Stock extensionality

All statements concern the common source of the clock, Laver and collapse
analyses. Even on rejected proof trees we keep the exact output of `inferOmega`.
No reflection principle or numerical proof generator is assumed.
-/

set_option autoImplicit false
namespace OrdinalAnalysisAdapters.StockStages
open OrdinalAnalysis Z3Source Z3Source.Support

/-- `some g` is Z_(g+2), with the union at `none`. -/
def earlier : Option Nat → Option Nat → Prop
  | some i, some j => i < j
  | some _, none => True
  | none, _ => False

def provable : Option Nat → Seq → Prop
  | some g, q => ∃ p, infer (Ctx.empty (g + 2)) p = some q
  | none, q => ∃ p, inferOmega p = some q

/-- Omitting the two smallest ceilings loses no sequent. -/
theorem unionExact :
    Capability.Strength.LimitTheoryUnion earlier (· = none) provable := by
  constructor
  rintro _ rfl q
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨i, hi⟩ := (finiteSupport p q).mp hp
    exact ⟨some i, trivial, p, liftCheck hi (Nat.le_add_right i 2)⟩
  · rintro ⟨_ | i, h, hp⟩
    · exact False.elim h
    · obtain ⟨p, e⟩ := hp
      exact ⟨p, (finiteSupport p q).mpr ⟨i + 2, e⟩⟩

/-- At stage n the finite grade must suffice for all n+1 proof trees so far. -/
def agrees (p : Nat → Pf) (n g : Nat) : Prop :=
  ∀ i, i ≤ n → infer (Ctx.empty (g + 2)) (p i) = inferOmega (p i)

/-- An online choice of grade with exact update by the new support bound. -/
def coherentGrades (p : Nat → Pf) :
    Capability.Strength.StageCoherence (Candidate := fun _ => Nat) (agrees p)
      (fun n g h => h = max g (level (p (n+1)) - 2)) where
  select := Nat.rec (level (p 0) - 2) (fun n g => max g (level (p (n+1)) - 2))
  legal := by
    intro n i hi
    apply above
    induction n with
    | zero =>
      have : i = 0 := Nat.eq_zero_of_le_zero hi
      subst i
      exact Nat.sub_le_iff_le_add.mp (Nat.le_refl _)
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hi with e | lt
      · subst i
        exact Nat.sub_le_iff_le_add.mp (Nat.le_max_right _ _)
      · exact Nat.le_trans (ih (Nat.le_of_lt_succ lt)) (Nat.add_le_add_right (Nat.le_max_left _ _) 2)
  coherent _ := rfl

theorem feasibleGrades (p : Nat → Pf) :
    Capability.Strength.StageFeasibility (Candidate := fun _ => Nat) (agrees p) :=
  (coherentGrades p).feasible

/-- A single finite grade cannot work for the stream of higher extensionality axioms. -/
theorem noConstantGrade (g : Nat) :
    ¬ agrees (fun i => .ext (SortTy.ofLevel i)) (g + 1) g := by
  intro h
  have e := h (g + 1) (Nat.le_refl _)
  simp [inferOmega, level, proof, slots, infer, Ctx.allows, Ctx.empty,
    SortTy.level, SortTy.level_ofLevel] at e

section Finite
open OrdinalAnalysisAdapters.Stock Capability.Justification
variable (k : Nat)

def base : NamedBase :=
  (stock k).closedBase (checkerExact k) (fun a b => discharge k (a,b))

/-- The actual finite-sort checker on all closed comprehension instances. -/
def comprehensionProof (i : InstanceAt k) :
    BaseProof (base k) (comprehension k i) :=
  ⟨(object k i).proof,(object k i).accepted⟩

def conjunction (a b : Sentence k) : Sentence k :=
  ⟨.and a.val b.val, by simp [Fm.wf, a.property, b.property]⟩

/-- Executable implication introduction following the left conjunction rule. -/
def projectLeft (a b : Sentence k) :
    BaseImplication (base k) (conjunction k a b) a := by
  refine ⟨.impR (.andL1 b.val (.id a.val)), checkerRecognizes k _ _ ?_⟩
  change infer (Ctx.empty k) (.impR (.andL1 b.val (.id a.val))) =
    some ⟨[],[.imp (.and a.val b.val) a.val]⟩
  simp [infer,a.property,b.property]

variable (M : Diagram.Henkin k)

/-- Semantic laws are pointwise at a supplied Henkin diagram. -/
theorem baseSound : BaseSoundness (base k) ((semantics k).formula M) :=
  Calculus.closedBaseSound (checkerExact k) _ (fixedModelSoundness k M)
    (fun _ => Iff.rfl) (fun a b => dischargeMeaning k M (a,b))

theorem checkerSound : ObjectCheckerSound (base k) ((semantics k).formula M) :=
  (baseSound k M).sound

theorem implicationTruth : ImplicationSemantics (base k) ((semantics k).formula M) :=
  (baseSound k M).implication

theorem conjunctionTruth (a b : Sentence k) :
    FormulaMeaning ((semantics k).formula M) (conjunction k a b)
      (M.truth a.val ∧ M.truth b.val) :=
  ⟨(M.laws (c := Ctx.empty k) (by simp [Ctx.empty])).conj a.property b.property⟩

end Finite
end OrdinalAnalysisAdapters.StockStages
