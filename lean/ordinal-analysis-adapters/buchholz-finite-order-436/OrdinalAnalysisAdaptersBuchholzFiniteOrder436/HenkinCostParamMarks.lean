import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostGradeBlock
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinDecoratedNumericSupport
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinWordOrder
open FiniteOrderAnalysis.HenkinDecoratedWords FiniteOrderAnalysis.HenkinCollapseWellFounded
open FiniteOrderAnalysis.HenkinRelativeWordOrder
open ClassicalBuchholz.DecoratedWordNumeric
open FiniteTrace.LazyNumeric
open Aperture.PRA (Z O)
noncomputable section
variable {B : Base}

/-- Full finite mark syntax includes the two actual receipt fields. -/
def CanonReceipt (r : Q B) : Prop := r=nodeM 0 [fieldM 1 r,fieldM 2 r]
def CanonMark (a : Q B) : Prop :=
  CanonReceipt (fieldM 2 a) ∧
    (a=nodeM 0 [fieldM 1 a,fieldM 2 a]∨a=nodeM 1 [fieldM 1 a,fieldM 2 a])

theorem canonReceiptVisible : UnaryVisible B CanonReceipt := fun _ r=>
  same r (node2Seen 0 (fieldSeen 1 r) (fieldSeen 2 r))

theorem canonMarkVisible : UnaryVisible B CanonMark := fun h a=>
  Form.conj (canonReceiptVisible h (fieldSeen 2 a)) (Form.disj
    (same a (node2Seen 0 (fieldSeen 1 a) (fieldSeen 2 a)))
    (same a (node2Seen 1 (fieldSeen 1 a) (fieldSeen 2 a))))

def markSupport (M : Membership B) (p a : Q B) :=
  fieldM 0 a≠Z ∧ M.has (fieldM 1 a) p

def pathSupport (M : Membership B) (p w : Q B) := ∃ a,M.has w a∧markSupport M p a

theorem markSupportVisible (M : Membership B) : BinaryVisible B (markSupport M) := by
  intro Y e p a h pt aa
  exact Form.conj (same (fieldSeen 0 aa) (Term.fixed h Z)).neg
    (M.visible h (fieldSeen 1 aa) pt)

theorem pathSupportVisible (M : Membership B) : BinaryVisible B (pathSupport M) := by
  intro Y e p w h pt wt
  apply someQ
  let a:=Term.here B e
  let hr:=h.next .nat
  exact Form.conj (M.visible hr wt.old a) (markSupportVisible M hr pt.old a)

theorem markSupportIff (M : Membership B) {P : Q B→Prop} (a : Q B) :
    Supports (markSupport M) P a↔markAlphabet M P a := by
  by_cases h:fieldM 0 a=Z
  · simp [Supports,markSupport,markAlphabet,h]
  · simp [Supports,markSupport,markAlphabet,h,Membership.supports]

theorem pathSupportIff (M : Membership B) {P : Q B→Prop} (w : Q B) :
    Supports (pathSupport M) P w↔M.supports (markAlphabet M P) w := by
  constructor
  · intro h a ha
    exact (markSupportIff M a).mp (fun p hp=>h p ⟨a,ha,hp⟩)
  · rintro h p ⟨a,ha,hp⟩
    exact (markSupportIff M a).mpr (h a ha) p hp

def markBefore (H : Nat) (a b : Q B) :=
  fieldM 0 a<fieldM 0 b ∨ (fieldM 0 a=fieldM 0 b ∧
    ((fieldM 0 b=Z ∧ fieldM 1 a<fieldM 1 b) ∨
    (fieldM 0 b≠Z ∧ alphaBefore H (fieldM 1 a) (fieldM 1 b))))

theorem markBeforeSeen : RealVisible B markBefore := by
  intro Y e H a b h base aa bt
  let t:=fieldSeen 0 aa
  let u:=fieldSeen 0 bt
  let x:=fieldSeen 1 aa
  let y:=fieldSeen 1 bt
  let z:=same u (Term.fixed h Z)
  exact Form.disj (seenLt t u) (Form.conj (same t u)
    (Form.disj (Form.conj z (seenLt x y)) (Form.conj z.neg (alphaSeen h base x y))))

theorem markBeforeExact {H : Nat} (C : Lex false (BaseRel (B:=B) H)) (a b : Q B) :
    markBefore H a b↔MarkBefore C a b := by
  unfold markBefore MarkBefore alphaBefore Alphabet.before
  rw [ParamLex.exactCmp BaseRel false C.spec]
  rfl

theorem markBeforeCongr (M : Membership B) {H H' : Nat} {P : Q B→Prop} (pv : UnaryVisible B P)
    (eq : ∀ a b,P a→P b→(BaseRel (B:=B) H a b↔BaseRel H' a b))
    {a b : Q B} (ha : markAlphabet M P a) (hb : markAlphabet M P b) :
    markBefore H a b↔markBefore H' a b := by
  unfold markBefore
  by_cases z:fieldM 0 b=Z
  · simp [z]
  · simp only [z,false_and,true_and,not_false_eq_true,false_or]
    by_cases e:fieldM 0 a=fieldM 0 b
    · have za : fieldM 0 a≠Z := fun h=>z (e.symm.trans h)
      rcases ha with h|ha
      · contradiction
      rcases hb with h|hb
      · contradiction
      rw [alphaCongr M pv eq ha hb]
    · simp [e]

/-- All unequal tag/payload keys compare; equality here means only the
two fields in the key, not yet equality of encoded receipts. -/
theorem markTri {H : Nat} (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H)) (a b : Q B) :
    markBefore H a b∨(fieldM 0 a=fieldM 0 b∧fieldM 1 a=fieldM 1 b)∨markBefore H b a := by
  rcases Numerics.trichotomy (fieldM 0 a) (fieldM 0 b) with h|e|h
  · exact .inl (.inl h)
  · by_cases z:fieldM 0 b=Z
    · rcases Numerics.trichotomy (fieldM 1 a) (fieldM 1 b) with h|f|h
      · exact .inl (.inr ⟨e,.inl ⟨z,h⟩⟩)
      · exact .inr (.inl ⟨e,f⟩)
      · exact .inr (.inr (.inr ⟨e.symm,.inl ⟨e.trans z,h⟩⟩))
    · rcases (alphaLinear lin).total (fieldM 1 a) (fieldM 1 b) with h|f|h
      · exact .inl (.inr ⟨e,.inr ⟨z,h⟩⟩)
      · exact .inr (.inl ⟨e,f⟩)
      · exact .inr (.inr (.inr ⟨e.symm,.inr ⟨fun q=>z (e.symm.trans q),h⟩⟩))
  · exact .inr (.inr (.inl h))

theorem markBeforeTrans {H : Nat} (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H)) :
    ∀ a b c : Q B,markBefore H a b→markBefore H b c→markBefore H a c := by
  intro a b c h g
  rcases h with h|⟨e,h⟩ <;> rcases g with g|⟨f,g⟩
  · exact .inl (Numerics.lt_trans h g)
  · exact .inl (f ▸ h)
  · exact .inl (e.symm ▸ g)
  · refine .inr ⟨e.trans f,?_⟩
    rcases h with ⟨z,h⟩|⟨z,h⟩ <;> rcases g with ⟨w,g⟩|⟨w,g⟩
    · exact .inl ⟨w,Numerics.lt_trans h g⟩
    · exact False.elim (w (f.symm.trans z))
    · exact False.elim (z (f.trans w))
    · exact .inr ⟨w,(alphaLinear lin).trans _ _ _ h g⟩

theorem markBeforeIrrefl {H : Nat} (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H)) :
    ∀ a : Q B,¬markBefore H a a := by
  intro a h
  rcases h with h|⟨_,⟨_,h⟩|⟨_,h⟩⟩
  · exact Numerics.not_lt (Numerics.le_refl _) h
  · exact Numerics.not_lt (Numerics.le_refl _) h
  · exact (alphaLinear lin).irrefl _ h

end
end FiniteOrderAnalysis.HenkinCostAccessibility
