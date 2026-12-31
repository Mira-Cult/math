import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FullHenkinWords
import FiniteOrderAnalysis.HenkinNuCollapse
set_option autoImplicit false
open scoped Classical
namespace ClassicalBuchholz.FullObject.Frame
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinCollapseWellFounded FiniteOrderAnalysis.HenkinNuCollapse
open ClassicalBuchholz.FullNumeric.ModelSyntax
open ClassicalBuchholz.FullObject.Compare ClassicalBuchholz.FullObject.Generators
open ClassicalBuchholz.FullObject.Legality ClassicalBuchholz.FullObject.Exposure
open ClassicalBuchholz.FullObject.Words
noncomputable section
variable {B : Base}
local notation "arg" => Aperture.PRA.Packed.G
local notation "pairN" => Aperture.PRA.Packed.pairN

theorem tagExact (i j : Q B) : tagBefore i j ↔ i≠0 ∧ (j=0 ∨ i < j) := by
  unfold tagBefore
  rw [zeroExact,packedLT]

theorem tagWF : NoBad B tagBefore := by
  rintro ⟨A,⟨a,ha⟩,step⟩
  obtain ⟨b,hb,hba⟩ := step a ha
  let P (x : Q B) := Mem B A x ∧ x≠0
  have vis : UnaryVisible B P := fun h t=>Form.conj (memVisible A h t) (same t (Term.fixed h 0)).neg
  obtain ⟨c,⟨hc,hnz⟩,hmin⟩ := minimal (natNoBad B) vis (show ∃ b,P b from ⟨b,hb,(tagExact _ _).mp hba |>.1⟩)
  obtain ⟨d,hd,hdc⟩ := step c hc
  obtain ⟨h1,h2⟩ := (tagExact _ _).mp hdc
  exact hmin d ⟨hd,h1⟩ (h2.elim (fun h=>False.elim (hnz h)) id)

theorem tagTotal (i j : Q B) : tagBefore i j ∨ i=j ∨ tagBefore j i := by
  rcases tagTri i j with ⟨e,_,_⟩|⟨h,_⟩|⟨_,h⟩
  · exact Or.inr (Or.inl e)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

theorem supportSeen : BinaryVisible B (fun r t=>Children t r) :=
  fun h r t=>exSeen h (Term.fixed h 0) (Term.one Aperture.Code.second t) r

theorem argSeen : BinaryVisible B (fun t u=>Less (arg t) (arg u)) :=
  fun h t u=>lessSeen h (Term.one Aperture.Code.second t) (Term.one Aperture.Code.second u)

theorem eaSeen : TernaryVisible B Earg :=
  fun h i r p=>exSeen h i (Term.one Aperture.Code.second p) r

theorem elow (i r t : Q B) (h : tagBefore (Aperture.PRA.Packed.F t) i ∨ Aperture.PRA.Packed.F t=i) : E i r t ↔ r=t := by
  have hn : ¬tagBefore i (Aperture.PRA.Packed.F t) := by
    rcases h with h|h
    · exact tagAsymm h
    · rw [h]; exact tagIrrefl _
  unfold E
  rw [ite_eq_right hn]

theorem ehigh (i r t : Q B) (h : tagBefore i (Aperture.PRA.Packed.F t)) : E i r t ↔ Earg i r t := by
  unfold E
  rw [ite_eq_left h]

theorem elegal (i r t : Q B) (ht : PLegal t) (h : E i r t) :
    PLegal r ∧ (tagBefore (Aperture.PRA.Packed.F r) i ∨ Aperture.PRA.Packed.F r=i) := by
  by_cases hi : tagBefore i (Aperture.PRA.Packed.F t)
  · exact exLegal _ _ _ ht.1 ((ehigh _ _ _ hi).mp h)
  · have hj : tagBefore (Aperture.PRA.Packed.F t) i ∨ Aperture.PRA.Packed.F t=i := by
      rcases tagTotal (Aperture.PRA.Packed.F t) i with h|h|h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (hi h)
    have he := (elow _ _ _ hj).mp h
    subst r
    exact ⟨ht,hj⟩

/-- The genuine generalized ω+1 fixedpoint frame with the actual
numeric principal and exposure comparators. -/
def frame (B : Base) : FiniteOrderAnalysis.HenkinNuCollapse.Frame B where
  indexBefore := tagBefore
  indexVisible := tagSeen
  indexWF := tagWF
  indexTrans _ _ _ := tagTrans
  indexIrrefl := tagIrrefl
  indexTotal := tagTotal
  indexAdmitted := fun _=>True
  admittedUp := fun _ _ _ _=>trivial
  legal := PLegal
  legalVisible := plSeen
  idx := Aperture.PRA.Packed.F
  idxVisible := fun _ t=>Term.one Aperture.Code.first t
  legalIdx := fun _ _=>trivial
  before := PBefore
  beforeVisible := pbSeen
  argBefore := fun t u=>Less (arg t) (arg u)
  argVisible := argSeen
  support := fun r t=>Children t r
  supportVisible := supportSeen
  sub := fun r t=>r < t
  subVisible := fun _ t u=>seenLt t u
  subWF := natNoBad B
  subTrans _ _ _ := Numerics.lt_trans
  childSub r t h := eargSub 0 r t h
  sublegal r t ht h := (exLegal _ _ _ ht.1 h).1
  E := E
  EVisible := eSeen
  Earg := Earg
  EargVisible := eaSeen
  EargChildren i r t _ := exposedChildren (arg t) i r
  Elow i r t _ := elow i r t
  Ehigh i r t _ := ehigh i r t
  Elegal := elegal
  Esub i r t _ := eargSub i r t
  Ecompose i j r t z _ := exposeCompose (arg t) i j r z
  Ebefore := eBefore
  tagMonotone s t _ _ h := h.elim Or.inl (fun h=>Or.inr h.1)
  sameTag s t _ _ h := by
    unfold PBefore
    rw [h]
    simp [tagIrrefl]
  retag t i ht _ hi := by
    refine ⟨pairN i (arg t),retagLegal t i ht hi,?_,?_,?_,?_⟩
    · exact Aperture.PRA.Packed.fstPair _ _
    · intro x; rw [Aperture.PRA.Packed.sndPair]
    · intro x; rw [Aperture.PRA.Packed.sndPair]
    · intro j r; unfold Earg; rw [Aperture.PRA.Packed.sndPair]
  supportBound t _ := by
    refine ⟨0,fun r _=>?_⟩
    by_cases he : Aperture.PRA.Packed.F r=0
    · exact Or.inr he
    · exact Or.inl ((tagExact _ _).mpr ⟨he,Or.inl rfl⟩)
  beforeTrans _ _ _ := pTrans
  preserve := Words.preserve

theorem principalWF (B : Base) : NoBad B (Restrict PLegal PBefore) :=
  (frame B).wellFounded

#print axioms principalWF
end
end ClassicalBuchholz.FullObject.Frame
