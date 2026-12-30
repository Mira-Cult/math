import NativeCanonicalConstructors
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula Aperture.MarkerAddress
noncomputable section
variable {B : Base}

/-- Generic same-sort computation interface. Both predicates have
uniform formula witnesses, so a relatedness induction is genuinely
available in every original source model, rather than external logic. -/
structure CompRelation (B : Base) where
  value : Q B → Prop
  step : Q B → Q B → Prop
  valueWitness : ∀ {Y : Type} {a : Y → Assign.Map} {f : Y → Q B},
    Rich a → Term a f → Form B.table a (fun y => value (f y))
  stepWitness : ∀ {Y : Type} {a : Y → Assign.Map} {f g : Y → Q B},
    Rich a → Term a f → Term a g → Form B.table a (fun y => step (f y) (g y))
  valueNoStep : ∀ t u, value t → ¬ step t u

def RelClosed (R : CompRelation B) (C A : Nat) : Prop :=
  (∀ t : Q B, R.value t → setMem B C t → setMem B A t) ∧
    (∀ t : Q B, (∃ u, R.step t u) → (∀ u, R.step t u → setMem B A u) → setMem B A t)

def RelComp (R : CompRelation B) (C : Nat) (t : Q B) :=
  ∀ A, RelClosed R C A → setMem B A t

theorem relCompValue (R : CompRelation B) (C : Nat) (t : Q B)
    (hv : R.value t) (hc : setMem B C t) : RelComp R C t :=
  fun _A ha => ha.1 t hv hc

theorem relCompStep (R : CompRelation B) (C : Nat) (t : Q B)
    (hs : ∃ u, R.step t u) (h : ∀ u, R.step t u → RelComp R C u) :
    RelComp R C t :=
  fun A ha => ha.2 t hs (fun u hu => h u hu A ha)

theorem witnessRelClosed (R : CompRelation B) {Y : Type} {a : Y → Assign.Map} {C A : Y → Nat}
    (rich : Rich a) (c : Atom a (.set .nat) C) (d : Atom a (.set .nat) A) :
    Form B.table a (fun y => RelClosed R (C y) (A y)) := by
  apply Form.conj
  · apply allQ
    apply Form.arr
    · exact R.valueWitness (fun t n => (rich t n).old) (Term.here B _)
    · apply Form.arr
      · exact witnessMemberVar (Term.here B _) c.old
      · exact witnessMemberVar (Term.here B _) d.old
  · apply allQ
    apply Form.arr
    · apply someQ
      exact R.stepWitness (fun t n => (rich t n).old.old) (Term.here B a).old (Term.here B _)
    · apply Form.arr
      · apply allQ
        apply Form.arr
        · exact R.stepWitness (fun t n => (rich t n).old.old) (Term.here B a).old (Term.here B _)
        · exact witnessMemberVar (Term.here B _) d.old.old
      · exact witnessMemberVar (Term.here B _) d.old

theorem witnessRelComp (R : CompRelation B) {Y : Type} {a : Y → Assign.Map}
    {C : Y → Nat} {f : Y → Q B} (rich : Rich a) (c : Atom a (.set .nat) C) (u : Term a f) :
    Form B.table a (fun y => RelComp R (C y) (f y)) := by
  apply Form.every (s := .set .nat) B.enough
  apply Form.arr
  · exact witnessRelClosed R (fun t n => (rich t n).old) c.old (Atom.fresh (.set .nat) a)
  · exact witnessMemberVar u.old (Atom.fresh (.set .nat) a)

theorem relCompInduct (R : CompRelation B) (C : Nat) (P : Q B → Prop) (hp : Predicate B P)
    (hv : ∀ t, R.value t → setMem B C t → P t)
    (hs : ∀ t, (∃ u, R.step t u) → (∀ u, R.step t u → P u) → P t)
    (t : Q B) (hc : RelComp R C t) : P t := by
  obtain ⟨A,hA⟩ := hp.comprehension B.enough
  have cv (t : Q B) : setMem B A t ↔ P t := by
    unfold setMem; simpa only [lit_raw] using hA (raw t)
  have closed : RelClosed R C A :=
    ⟨fun t h1 h2 => (cv t).mpr (hv t h1 h2),fun t h1 h2 => (cv t).mpr (hs t h1 (fun u hu => (cv u).mp (h2 u hu)))⟩
  exact (cv t).mp (hc A closed)

def CValue (t : Q B) := Canon .term t ∧ ValueN t
def CStep (t u : Q B) := Canon .term t ∧ Canon .term u ∧ TaskStep t u

theorem witnessCanon {Y : Type} {a : Y → Assign.Map} {f : Y → Q B}
    (rich : Rich a) (s : SynSort) (u : Term a f) :
    Form B.table a (fun y => Canon s (f y)) :=
  same (termPRA1 (syntaxFlagPR s) u) (Term.fixed rich Aperture.PRA.O)

def canonicalCompRelation (B : Base) : CompRelation B where
  value := CValue
  step := CStep
  valueWitness rich u := Form.conj (witnessCanon rich .term u) (witnessValue rich u)
  stepWitness rich u v := Form.conj (witnessCanon rich .term u)
    (Form.conj (witnessCanon rich .term v) (witnessTaskStep rich u v))
  valueNoStep t u h hu := valueNoTaskStep t h.2 u hu.2.2

abbrev CComp (C : Nat) (t : Q B) := RelComp (canonicalCompRelation B) C t

theorem ccompCanon (C : Nat) (t : Q B) (h : CComp C t) : Canon .term t := by
  apply relCompInduct (canonicalCompRelation B) C (Canon .term) _ _ _ t h
  · exact witnessCanon (root.next _) .term (Term.here B _)
  · intro t h _; exact h.1
  · rintro t ⟨u,hu⟩ _
    exact hu.1

theorem canonicalEdgeStep (t u : Q B) (h : CanonicalSourceEdge t u) : CStep t u := by
  obtain ⟨z,hz,hs,rfl,rfl⟩ := h
  have h := canonSourceFields z hz
  exact ⟨h.1,h.2,actualTaskStep _ _ ⟨z,hs,rfl,rfl⟩⟩

theorem ccompNoPrune (q C : Nat) (h : CComp (B:=B) C (Aperture.PRA.lit q)) :
    ¬ ∃ A : Nat, CanonicalSourcePrune (B:=B) q A := by
  rintro ⟨A,hA⟩
  have hp := Form.neg (setMemPredicate B A)
  have hv : ∀ t : Q B, CValue t → setMem B C t → ¬ setMem B A t := by
    intro t h _ ha
    obtain ⟨u,he,_⟩ := hA.2 t ha
    exact (canonicalCompRelation B).valueNoStep t u h (canonicalEdgeStep _ _ he)
  have hs : ∀ t : Q B, (∃ u, CStep t u) → (∀u, CStep t u → ¬ setMem B A u) → ¬ setMem B A t := by
    intro t _ hu ht
    obtain ⟨u,he,hm⟩ := hA.2 t ht
    exact hu u (canonicalEdgeStep _ _ he) hm
  exact relCompInduct (canonicalCompRelation B) C _ hp hv hs _ h hA.1

theorem ccompToLiteralOrder (qu : PR 1) (q C : Nat)
    (h : CComp (B:=B) C (Aperture.PRA.lit q)) :
    Terminates B.table (beforeCodePR (canonicalI qu) q) :=
  canonicalSourceSNToKB qu q (ccompNoPrune q C h)

#print axioms relCompInduct
#print axioms ccompToLiteralOrder
end
end NativeLongAsk.FinitePlan.Numeric
