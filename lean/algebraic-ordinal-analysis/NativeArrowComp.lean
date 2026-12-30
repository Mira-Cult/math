import NativeTaskContexts
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

theorem witnessAppShape {Y : Type} {a : Y → Assign.Map} {t f x : Y → Q B}
    (rich : Rich a) (tt : Term a t) (tf : Term a f) (tx : Term a x) :
    Form B.table a (fun y => AppShape (t y) (f y) (x y)) := by
  apply Form.conj
  · exact same (termPRA1 (tagPR (.proj 0)) tt) (Term.fixed rich (Aperture.PRA.lit 2))
  · exact Form.conj (same (termPRA1 leftPR tt) tf) (same (termPRA1 leftPR (termPRA1 rightPR tt)) tx)

def ArrN (C D : Nat) (f : Q B) :=
    ValueN f ∧ ∀ x, ValueN x → setMem B C x → ∀ t, AppShape t f x → CompN D t

theorem witnessArr {Y : Type} {a : Y → Assign.Map}
    {C D : Y → Nat} {f : Y → Q B}
    (rich : Rich a) (c : Atom a (.set .nat) C) (d : Atom a (.set .nat) D) (u : Term a f) :
    Form B.table a (fun y => ArrN (C y) (D y) (f y)) := by
  apply Form.conj
  · exact witnessValue rich u
  · apply allQ
    apply Form.arr
    · exact witnessValue (fun t n => (rich t n).old) (Term.here B _)
    · apply Form.arr
      · exact witnessMemberVar (Term.here B _) c.old
      · apply allQ
        apply Form.arr
        · exact witnessAppShape (fun t n => (rich t n).old.old) (Term.here B _) u.old.old (Term.here B a).old
        · exact witnessComp (fun t n => (rich t n).old.old) d.old.old (Term.here B _)

theorem arrCandidate (C D : Nat) : ∃ E : Nat, ∀ f : Q B, setMem B E f ↔ ArrN C D f := by
  have p : Predicate B (ArrN C D) :=
    witnessArr (root.next _) ((Atom.fixed (.set .nat) C).old) ((Atom.fixed (.set .nat) D).old) (Term.here B _)
  obtain ⟨E,hE⟩ := p.comprehension B.enough
  exact ⟨E,fun f => by unfold setMem; simpa only [lit_raw] using hE (raw f)⟩

def AppliedN (D : Nat) (f a : Q B) := ∀ t, AppShape t f a → CompN D t
theorem witnessApplied {Y : Type} {a : Y → Assign.Map} {D : Y → Nat} {f x : Y → Q B}
    (rich : Rich a) (d : Atom a (.set .nat) D) (tf : Term a f) (tx : Term a x) :
    Form B.table a (fun y => AppliedN (D y) (f y) (x y)) := by
  apply allQ
  apply Form.arr
  · exact witnessAppShape (fun t n => (rich t n).old) (Term.here B _) tf.old tx.old
  · exact witnessComp (fun t n => (rich t n).old) d.old (Term.here B _)

/-- Actual internal call-by-value application lemma, using the
inductively defined source-receipt semantics and no external
normalization premise. -/
theorem compAppInternal (C D E : Nat)
    (hE : ∀ f : Q B, setMem B E f ↔ ArrN C D f)
    (f x : Q B) (hf : CompN E f) (hx : CompN C x) :
    AppliedN D f x := by
  apply compInductN E (fun f : Q B => AppliedN D f x) _ _ _ f hf
  · exact witnessApplied (root.next _) (Atom.fixed (.set .nat) D).old (Term.here B _)
      (Term.fixed (root.next _) x)
  · intro f hv hm
    have ha := (hE f).mp hm
    apply compInductN C (fun a : Q B => AppliedN D f a) _ _ _ x hx
    · exact witnessApplied (root.next _) (Atom.fixed (.set .nat) D).old (Term.fixed (root.next _) f)
        (Term.here B _)
    · intro a hav ham
      exact ha.2 a hav ham
    · intro a hsteps ih t ht
      obtain ⟨b,hb⟩ := hsteps
      have hnv : ¬ ValueN a := fun hv => valueNoTaskStep a hv b hb
      apply compStepN D t
      · exact ⟨appN f b,taskAppR t _ f a b hv ht (appShape _ _) hb⟩
      · intro u hu
        rcases appTaskCases t f a u ht hu with ⟨_,hav,_⟩|⟨g,hg,_⟩|⟨_,b,hb,hshape⟩
        · exact False.elim (hnv hav)
        · exact False.elim (valueNoTaskStep f hv g hg)
        · exact ih b hb u hshape
  · intro f hsteps ih t ht
    obtain ⟨g,hg⟩ := hsteps
    have hv : ¬ ValueN f := fun he => valueNoTaskStep f he g hg
    apply compStepN D t
    · exact ⟨appN g x,taskAppL t _ f g x ht (appShape _ _) hg⟩
    · intro u hu
      rcases appTaskCases t f x u ht hu with ⟨hf,_,_⟩|⟨g,hg,hshape⟩|⟨hval,_⟩
      · exact False.elim (hv (.inl hf))
      · exact ih g hg u hshape
      · exact False.elim (hv hval)

#print axioms arrCandidate
#print axioms compAppInternal
end
end NativeLongAsk.FinitePlan.Numeric
