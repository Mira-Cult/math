import OrdinalAnalysisMathlib.ReadingOrders
import OrdinalAnalysisMathlib.PrimeVector
import OrdinalAnalysisMathlib.ReadingSpectrum
import OrdinalAnalysisMathlib.SingleRanks
import OrdinalAnalysisMathlib.ReadingRecurrent

set_option autoImplicit false
namespace OrdinalAnalysisMathlib.CertifiedReading
open Ordinal Primrec ReadingOrders

noncomputable section

/-- A concrete all-N primitive-recursive well-order. The well-order
witness is independent of the later certificate predicate. -/
structure Presentation where
  rel : Nat→Nat→Prop
  dec : DecidableRel rel
  pr : PrimrecRel rel
  wo : IsWellOrder Nat rel

attribute [instance] Presentation.dec Presentation.wo

def Presentation.type (P : Presentation) : Ordinal.{0} := Ordinal.type P.rel

theorem Presentation.infinite (P : Presentation) : omega0≤P.type := by
  by_contra! h
  let : Finite (Set.Iio (Ordinal.type P.rel)) := Ordinal.finite_Iio_of_lt_omega0 h
  let : Finite Nat := Finite.of_equiv _ (Ordinal.enum P.rel).toEquiv
  exact not_finite Nat

def ordinary : Presentation :=
  ⟨(· < ·),inferInstance,Primrec.nat_lt,inferInstance⟩

theorem ordinaryType : ordinary.type=omega0 := Ordinal.type_nat_lt

def vector : Presentation where
  rel := PrimeVector.boundedLess
  dec := inferInstance
  pr := PrimeVector.boundedLessPR
  wo := (show PrimeVector.boundedLess ↪r PrimeVector.primeLess from
    ⟨⟨id,Function.injective_id⟩,by intro n m; exact (PrimeVector.bound_eq n m).symm⟩).isWellOrder

theorem vectorType : vector.type=omega0^omega0 := PrimeVector.boundedLessType

def product (P Q : Presentation) : Presentation :=
  ⟨productRel P.rel Q.rel,
    fun a b=>decidable_of_iff _ (productRel_iff P.rel Q.rel a b).symm,
    productPrimrec P.rel Q.rel P.pr Q.pr,productWellOrder P.rel Q.rel⟩

theorem productOrd (P Q : Presentation) : (product P Q).type=Q.type*P.type :=
  productType P.rel Q.rel

def blockSum (P : Presentation) (n : Nat) (hn : n≠0) : Presentation := by
  let : NeZero n := ⟨hn⟩
  exact ⟨blockSumRel n P.rel,fun a b=>inferInstanceAs
    (Decidable (a%n<b%n ∨ a%n=b%n ∧ P.rel (a/n) (b/n))),blockSumPR n P.rel P.pr,
    (blockSumIso n P.rel).toRelEmbedding.isWellOrder⟩

theorem blockSumOrd (P : Presentation) (n : Nat) (hn : n≠0) :
    (blockSum P n hn).type=P.type*(n : Ordinal.{0}) := by
  let : NeZero n := ⟨hn⟩
  exact blockSumType n P.rel

def cut (P : Presentation) (z x : Nat) : Presentation := by
  let : DecidablePred (interval P.rel z x) := fun n=>inferInstanceAs (Decidable (¬P.rel n z ∧ P.rel n x))
  exact ⟨cutRel P.rel z x,
    fun a b=>inferInstanceAs (Decidable
      ((¬interval P.rel z x a ∧ (interval P.rel z x b ∨ a<b ∧ ¬interval P.rel z x b)) ∨
       (interval P.rel z x a ∧ interval P.rel z x b ∧ P.rel a b))),
    cutPrimrec P.rel P.pr z x,cutWellOrder P.rel z x⟩

theorem cutOrd (P : Presentation) (z x : Nat) (zpos : Ordinal.typein P.rel z=omega0)
    (zx : P.rel z x) : (cut P z x).type=Ordinal.typein P.rel x :=
  cutType P.rel z x zpos zx

/-- Exactly the remaining source-theoretic obligations: certify two
fixed independently verified primitive-recursive presentations, and
preserve admissibility under three concrete operations. No desired
strategy rank or ordinal spectrum appears in these conditions. -/
structure CertificateClosure (admits : Presentation→Prop) where
  basic : admits ordinary
  vectors : admits vector
  sum : ∀ P, admits P → ∀ n hn, admits (blockSum P n hn)
  prod : ∀ P Q, admits P → admits Q → admits (product P Q)
  restrict : ∀ P, admits P → ∀ z x : Nat, admits (cut P z x)

def attained (admits : Presentation→Prop) (a : Ordinal.{0}) : Prop :=
  ∃ P, admits P ∧ P.type=a

theorem strictUpper {admits : Presentation→Prop} {alpha : Ordinal.{0}}
    (C : CertificateClosure admits)
    (upper : ∀ P, admits P → P.type≤alpha) (P : Presentation) (h : admits P) : P.type<alpha := by
  have e := upper (blockSum P 2 (by decide)) (C.sum P h 2 (by decide))
  rw [blockSumOrd] at e
  have double : P.type < P.type*2 := by
    rw [←one_add_one_eq_two,mul_add,mul_one]
    exact lt_add_of_pos_right _ (omega0_pos.trans_le P.infinite)
  exact double.trans_le e

theorem cutoff {admits : Presentation→Prop} (C : CertificateClosure admits)
    (P : Presentation) (h : admits P) (a : Ordinal.{0})
    (lo : omega0≤a) (hi : a<P.type) : attained admits a := by
  rcases lo.eq_or_lt with eq|lt
  · exact ⟨ordinary,C.basic,ordinaryType.trans eq⟩
  · let z := Ordinal.enum P.rel ⟨omega0,lt.trans hi⟩
    let x := Ordinal.enum P.rel ⟨a,hi⟩
    have zp : Ordinal.typein P.rel z=omega0 := Ordinal.typein_enum _ _
    have xp : Ordinal.typein P.rel x=a := Ordinal.typein_enum _ _
    have e : P.rel z x := (Ordinal.typein_lt_typein P.rel).mp (by rw [zp,xp];exact lt)
    exact ⟨cut P z x,C.restrict P h z x,(cutOrd P z x zp e).trans xp⟩

theorem attainedTypes {admits : Presentation→Prop} {alpha : Ordinal.{0}}
    (C : CertificateClosure admits)
    (upper : ∀ P, admits P → P.type≤alpha)
    (cofinal : ∀ a<alpha, ∃ P, admits P ∧ a<P.type) :
    ReadingSpectrum.AttainedTypes (attained admits) alpha where
  infinite := by rintro l ⟨P,_,rfl⟩; exact P.infinite
  strict := by rintro l ⟨P,h,rfl⟩; exact strictUpper C upper P h
  cofinal := by intro a h; obtain ⟨P,hp,gt⟩ := cofinal a h; exact ⟨P.type,⟨P,hp,rfl⟩,gt⟩
  cut := by rintro l ⟨P,h,rfl⟩ a lo hi; exact cutoff C P h a lo hi
  finiteSum := by
    intro n hn
    refine ⟨blockSum ordinary n (Nat.ne_of_gt hn),C.sum ordinary C.basic n _,?_⟩
    rw [blockSumOrd,ordinaryType]
  omegaProduct := by
    rintro l ⟨P,h,rfl⟩
    refine ⟨product P ordinary,C.prod P ordinary h C.basic,?_⟩
    rw [productOrd,ordinaryType]
  recurrentProduct := by
    rintro l ⟨P,h,rfl⟩
    refine ⟨product P vector,C.prod P vector h C.vectors,?_⟩
    rw [productOrd,vectorType]

/-- Exact rank spectra for every source-certification predicate that
proves the displayed independent numerical closure operations.
The host ordinal arithmetic and constructors are fully discharged. -/
theorem concreteSpectra {admits : Presentation→Prop} {alpha : Ordinal.{0}}
    (C : CertificateClosure admits) (upper : ∀ P, admits P → P.type≤alpha)
    (cofinal : ∀ a<alpha, ∃ P, admits P ∧ a<P.type) :
    (∀ b, (∃ P, admits P ∧ ReadingSpectrum.B P.type=b) ↔ 2≤b ∧ b<alpha) ∧
    (∀ u, (∃ P, admits P ∧ ReadingSpectrum.U P.type=u) ↔ omega0≤u ∧ u<alpha) := by
  have T := attainedTypes C upper cofinal
  constructor
  · intro b
    rw [←ReadingSpectrum.batchSpectrum T b]
    exact ⟨fun ⟨P,h,e⟩=>⟨P.type,⟨P,h,rfl⟩,e⟩,
      fun ⟨l,⟨P,h,e⟩,f⟩=>⟨P,h,e ▸ f⟩⟩
  · intro u
    rw [←ReadingSpectrum.singleSpectrum T u]
    exact ⟨fun ⟨P,h,e⟩=>⟨P.type,⟨P,h,rfl⟩,e⟩,
      fun ⟨l,⟨P,h,e⟩,f⟩=>⟨P,h,e ▸ f⟩⟩

def batchCost (P : Presentation) : Ordinal.{0} :=
  ReadingRanks.strategyRank P.rel (ReadingRanks.allInfiniteBatchOptimality P.rel P.infinite).strategy []

def singleCost (P : Presentation) : Ordinal.{0} :=
  ReadingRanks.strategyRank P.rel (SingleRanks.optimalSingleStrategy P.rel) []

theorem batchEq (P : Presentation) : batchCost P=ReadingSpectrum.B P.type :=
  ReadingRanks.allInfiniteBatchRank P.rel P.infinite

theorem singleEq (P : Presentation) : singleCost P=ReadingSpectrum.U P.type :=
  SingleRanks.allInfiniteSingleRank P.rel P.infinite

theorem realizedSpectra {admits : Presentation→Prop} {alpha : Ordinal.{0}}
    (C : CertificateClosure admits) (upper : ∀ P, admits P → P.type≤alpha)
    (cofinal : ∀ a<alpha, ∃ P, admits P ∧ a<P.type) :
    (∀ b, (∃ P, admits P ∧ batchCost P=b) ↔ 2≤b ∧ b<alpha) ∧
    (∀ u, (∃ P, admits P ∧ singleCost P=u) ↔ omega0≤u ∧ u<alpha) := by
  simp only [batchEq,singleEq]
  exact concreteSpectra C upper cofinal

/-- Cofinality of exact optimal strategy costs, with a cofinal family
whose two minima and actual chronological cost coincide. -/
theorem realizedCofinal {admits : Presentation→Prop} {alpha : Ordinal.{0}}
    (C : CertificateClosure admits) (upper : ∀ P, admits P → P.type≤alpha)
    (cofinal : ∀ a<alpha, ∃ P, admits P ∧ a<P.type) :
    (∀ P, admits P → batchCost P<alpha ∧ singleCost P<alpha) ∧
    (∀ a<alpha, ∃ P, admits P ∧ a<P.type ∧ batchCost P=P.type ∧ singleCost P=P.type) := by
  let T := attainedTypes C upper cofinal
  have h := ReadingSpectrum.cofinalCosts T
  constructor
  · intro P hp
    rw [batchEq,singleEq]
    exact h.1 _ ⟨P,hp,rfl⟩
  · intro a ha
    obtain ⟨l,⟨P,hp,e⟩,lt,b,u⟩ := h.2 a ha
    refine ⟨P,hp,e ▸ lt,?_⟩
    rw [batchEq,singleEq,e]
    exact ⟨b,u⟩

#print axioms realizedSpectra
#print axioms realizedCofinal
#print axioms concreteSpectra
#print axioms strictUpper
end
end OrdinalAnalysisMathlib.CertifiedReading
