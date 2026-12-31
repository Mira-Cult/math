import FiniteOrderAnalysis.HenkinWordOrder
import OrdinalAnalysisAdaptersReadingFiniteOrder436.WordOrdinal
import OrdinalAnalysisMathlib.ReadingOrders
import OrdinalAnalysisMathlib.ReadingSpectrum
import OrdinalAnalysisMathlib.SingleRanks
import OrdinalAnalysisMathlib.ProofOutputRanks
import ArithmeticCodingMathlib.PrimrecBridge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace OrdinalAnalysisAdaptersReadingFiniteOrder436.StockReadingSpectrum
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinWordOrder
open Ordinal Primrec OrdinalAnalysisMathlib OrdinalAnalysisMathlib.ReadingOrders
open OrdinalAnalysisMathlib.ReadingSpectrum
open OrdinalAnalysisMathlib.ReadingRanks OrdinalAnalysisMathlib.SingleRanks
open Aperture.ComputabilityBridge

noncomputable section

def rel (p : PR 2) (a b : Nat) : Prop := test p a b=1
instance (p : PR 2) : DecidableRel (rel p) := fun a b => inferInstanceAs (Decidable (test p a b=1))

/-- Same type of certificate for a fixed sort or for the union of
finite sorts. Every proof is an accepted source derivation, not a
separate host assertion of provability. -/
structure Certified (allowed : Nat→Prop) where
  k : Nat
  enough : 2≤k
  admitted : allowed k
  p : PR 2
  proof : ∃ f : Pf, infer (Ctx.empty k) f=some ⟨[],[WO (formula p)]⟩
  wo : IsWellOrder Nat (rel p)
attribute [instance] Certified.wo

def Certified.type {allowed : Nat→Prop} (D : Certified allowed) : Ordinal.{0} := Ordinal.type (rel D.p)

theorem Certified.infinite {allowed : Nat→Prop} (D : Certified allowed) : omega0≤D.type := by
  by_contra! h
  let : Finite (Set.Iio (Ordinal.type (rel D.p))) := Ordinal.finite_Iio_of_lt_omega0 h
  let : Finite Nat := Finite.of_equiv _ (Ordinal.enum (rel D.p)).toEquiv
  exact not_finite Nat

def exactIso {r s : Nat→Nat→Prop} (e : ∀ a b,r a b↔s a b) : r ≃r s :=
  ⟨Equiv.refl _,fun {a b}=> (e a b).symm⟩

def naturalIso : rel natOrderCode ≃r ((· < ·) : Nat→Nat→Prop) :=
  exactIso (fun a b=>by rw [rel,natOrderExact]; by_cases h : a<b <;> simp [h])

def vectorIso : rel wordOrderCode ≃r WordOrdinal.numericOrder :=
  exactIso (fun a b=>by
    classical
    rw [rel,wordOrderHostExact]
    unfold WordOrdinal.numericOrder WordOrdinal.wordLess
    split <;> simp_all)

def natural {allowed : Nat→Prop} (k : Nat) (hk : 2≤k) (h : allowed k) : Certified allowed :=
  ⟨k,hk,h,natOrderCode,natOrderStock hk,naturalIso.toRelEmbedding.isWellOrder⟩

theorem naturalType {allowed : Nat→Prop} (k : Nat) (hk : 2≤k) (h : allowed k) :
    (natural k hk h).type = omega0 := by
  let : IsWellOrder Nat (rel natOrderCode) := naturalIso.toRelEmbedding.isWellOrder
  exact naturalIso.ordinalType_congr.trans Ordinal.type_nat_lt

def vector {allowed : Nat→Prop} (k : Nat) (hk : 2≤k) (h : allowed k) : Certified allowed :=
  ⟨k,hk,h,wordOrderCode,wordOrderStock hk,vectorIso.toRelEmbedding.isWellOrder⟩

theorem vectorType {allowed : Nat→Prop} (k : Nat) (hk : 2≤k) (h : allowed k) :
    (vector k hk h).type = omega0^omega0 := by
  let : IsWellOrder Nat (rel wordOrderCode) := vectorIso.toRelEmbedding.isWellOrder
  exact vectorIso.ordinalType_congr.trans WordOrdinal.numericType

def sourcePair : Nat≃Nat×Nat :=
  ⟨Aperture.Batch.decode,fun p=>Aperture.Batch.encode p.1 p.2,
    Aperture.Batch.encoded,fun p=>Aperture.Batch.decoded p.1 p.2⟩

def productIso (p q : PR 2) [IsWellOrder Nat (rel p)] :
    rel (productCode p q) ≃r Prod.Lex (rel p) (rel q) := by
  refine ⟨sourcePair,?_⟩
  intro a b
  rw [Prod.lex_def]
  change rel p (sourcePair a).1 (sourcePair b).1 ∨
    (sourcePair a).1=(sourcePair b).1 ∧ rel q (sourcePair a).2 (sourcePair b).2 ↔
    test (productCode p q) a b=1
  rw [productCodeExact]
  by_cases eq : (Aperture.Batch.decode a).1=(Aperture.Batch.decode b).1
  · have np : ¬rel p (Aperture.Batch.decode a).1 (Aperture.Batch.decode b).1 := by
      rw [eq]
      exact irrefl _
    have nt : test p (Aperture.Batch.decode a).1 (Aperture.Batch.decode b).1 ≠ 1 := np
    simp [sourcePair,eq,rel] at nt ⊢
    exact fun n => False.elim (nt n)
  · simp [eq,rel,sourcePair]

def product {allowed : Nat→Prop} (D E : Certified allowed) (eq : D.k=E.k) : Certified allowed :=
  ⟨D.k,D.enough,D.admitted,productCode D.p E.p,
    productStock D.enough D.p E.p D.proof (eq ▸ E.proof),
    (productIso D.p E.p).toRelEmbedding.isWellOrder⟩

theorem productType {allowed : Nat→Prop} (D E : Certified allowed) (eq : D.k=E.k) :
    (product D E eq).type=E.type*D.type := by
  let : IsWellOrder Nat (rel (productCode D.p E.p)) := (productIso D.p E.p).toRelEmbedding.isWellOrder
  exact (productIso D.p E.p).ordinalType_congr.trans (Ordinal.type_prod_lex _ _)

def sourceCut (p : PR 2) (z x : Nat) := paddedCut p (intervalSelector p z x)

theorem cutRelExact (p : PR 2) (z x a b : Nat) :
    rel (sourceCut p z x) a b ↔ ReadingOrders.cutRel (rel p) z x a b := by
  rw [rel,sourceCut,paddedCutExact,intervalSelectorExact,intervalSelectorExact]
  by_cases ha : test p a z≠1 ∧ test p a x=1 <;>
    by_cases hb : test p b z≠1 ∧ test p b x=1 <;>
      simp [ha,hb,ReadingOrders.cutRel,interval,rel]

def cutIso (p : PR 2) (z x : Nat) :
    rel (sourceCut p z x) ≃r ReadingOrders.cutRel (rel p) z x :=
  exactIso (cutRelExact p z x)

def cut {allowed : Nat→Prop} (D : Certified allowed) (z x : Nat) : Certified allowed := by
  let : IsWellOrder Nat (ReadingOrders.cutRel (rel D.p) z x) :=
    cutWellOrder (rel D.p) z x
  exact ⟨D.k,D.enough,D.admitted,sourceCut D.p z x,
    cutStock D.enough D.p (intervalSelector D.p z x) D.proof,
    (cutIso D.p z x).toRelEmbedding.isWellOrder⟩

theorem cutType {allowed : Nat→Prop} (D : Certified allowed) (z x : Nat)
    (zp : Ordinal.typein (rel D.p) z=omega0) (zx : rel D.p z x) :
    (cut D z x).type=Ordinal.typein (rel D.p) x := by
  let : IsWellOrder Nat (ReadingOrders.cutRel (rel D.p) z x) := cutWellOrder (rel D.p) z x
  let : IsWellOrder Nat (rel (sourceCut D.p z x)) := (cutIso D.p z x).toRelEmbedding.isWellOrder
  exact (cutIso D.p z x).ordinalType_congr.trans (ReadingOrders.cutType (rel D.p) z x zp zx)

theorem literalUnary {f : Nat→Nat} (h : Primrec f) :
    ∃ p : PR 1, ∀ n, Aperture.Code.unary p n=f n := by
  obtain ⟨p,hp⟩ := literalPR (Nat.Primrec'.prim_iff₁.mpr h)
  exact ⟨p,fun n=>by rw [Aperture.Code.unary,hp];rfl⟩

theorem tagExact (key item : PR 1) (p : PR 2) (a b : Nat) :
    test (taggedSum key item p []) a b =
      if Aperture.Code.unary key a < Aperture.Code.unary key b then 1
      else if Aperture.Code.unary key a=Aperture.Code.unary key b
        then test p (Aperture.Code.unary item a) (Aperture.Code.unary item b) else 0 := by
  unfold test taggedSum dispatch imageRel
  simp only [Aperture.Code.runLt,Aperture.Code.runEq,Aperture.Code.runOne,Aperture.Code.runInc,Aperture.Code.runTwo]
  rfl

theorem finiteSumExists {allowed : Nat→Prop} (D : Certified allowed) (n : Nat) (hn : 0<n) :
    ∃ E : Certified allowed, E.type=D.type*(n : Ordinal.{0}) := by
  obtain ⟨key,hkey⟩ := literalUnary (Primrec.nat_mod.comp Primrec.id (Primrec.const n))
  obtain ⟨item,hitem⟩ := literalUnary (Primrec.nat_div.comp Primrec.id (Primrec.const n))
  let p := taggedSum key item D.p []
  have hExact : ∀ a b, rel p a b ↔ blockSumRel n (rel D.p) a b := by
    intro a b
    change test (taggedSum key item D.p []) a b=1 ↔ _
    rw [tagExact,hkey,hkey,hitem,hitem]
    unfold blockSumRel rel
    by_cases lt : a%n<b%n
    · simp [lt]
    · by_cases eq : a%n=b%n <;> simp [lt,eq]
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let : IsWellOrder Nat (blockSumRel n (rel D.p)) :=
    (blockSumIso n (rel D.p)).toRelEmbedding.isWellOrder
  let e := exactIso hExact
  let E : Certified allowed := ⟨D.k,D.enough,D.admitted,p,
    taggedSumStock D.enough key item D.p [] (by intro q h; rcases h with rfl|h; exact D.proof; simp at h),
    e.toRelEmbedding.isWellOrder⟩
  let : IsWellOrder Nat (rel p) := E.wo
  exact ⟨E,e.ordinalType_congr.trans (blockSumType n (rel D.p))⟩

/-- The actual supremum of literal source-certified well-orders on N.
The finite-order union is the family allowed=True. -/
def alpha (allowed : Nat→Prop) : Ordinal.{0} := ⨆ D : Certified allowed,D.type

def attained (allowed : Nat→Prop) (a : Ordinal.{0}) : Prop := ∃ D : Certified allowed,D.type=a

theorem certifiedAttained (allowed : Nat→Prop) (nonempty : ∃ k, 2≤k ∧ allowed k) :
    AttainedTypes (attained allowed) (alpha allowed) := by
  obtain ⟨k,hk,ha⟩ := nonempty
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rintro l ⟨D,rfl⟩; exact D.infinite
  · rintro l ⟨D,rfl⟩
    obtain ⟨E,e⟩ := finiteSumExists D 2 (by decide)
    have h : D.type<D.type*2 := by
      rw [←one_add_one_eq_two,mul_add,mul_one]
      exact lt_add_of_pos_right _ (omega0_pos.trans_le D.infinite)
    exact (h.trans_eq e.symm).trans_le (Ordinal.le_iSup _ E)
  · intro a ha
    obtain ⟨D,lt⟩ := Ordinal.lt_iSup_iff.mp ha
    exact ⟨D.type,⟨D,rfl⟩,lt⟩
  · rintro l ⟨D,rfl⟩ a lo hi
    rcases lo.eq_or_lt with eq|lt
    · exact ⟨natural k hk ha,(naturalType _ _ _).trans eq⟩
    · let z := Ordinal.enum (rel D.p) ⟨omega0,lt.trans hi⟩
      let x := Ordinal.enum (rel D.p) ⟨a,hi⟩
      have zp : Ordinal.typein (rel D.p) z=omega0 := Ordinal.typein_enum _ _
      have xp : Ordinal.typein (rel D.p) x=a := Ordinal.typein_enum _ _
      exact ⟨cut D z x,(cutType _ _ _ zp ((Ordinal.typein_lt_typein _).mp
        (by rw [zp,xp];exact lt))).trans xp⟩
  · intro n hn
    obtain ⟨E,e⟩ := finiteSumExists (natural k hk ha) n hn
    exact ⟨E,e.trans (by rw [naturalType])⟩
  · rintro l ⟨D,rfl⟩
    let E := natural D.k D.enough D.admitted
    exact ⟨product D E rfl,(productType D E rfl).trans (by rw [naturalType])⟩
  · rintro l ⟨D,rfl⟩
    let E := vector D.k D.enough D.admitted
    exact ⟨product D E rfl,(productType D E rfl).trans (by rw [vectorType])⟩

def batchCost {allowed : Nat→Prop} (D : Certified allowed) : Ordinal.{0} :=
  strategyRank (rel D.p) (allInfiniteBatchOptimality (rel D.p) D.infinite).strategy []

def singleCost {allowed : Nat→Prop} (D : Certified allowed) : Ordinal.{0} :=
  strategyRank (rel D.p) (optimalSingleStrategy (rel D.p)) []

theorem batchEq {allowed : Nat→Prop} (D : Certified allowed) :
    batchCost D=ReadingSpectrum.B D.type := allInfiniteBatchRank _ D.infinite

theorem singleEq {allowed : Nat→Prop} (D : Certified allowed) :
    singleCost D=ReadingSpectrum.U D.type := allInfiniteSingleRank _ D.infinite

theorem spectra (allowed : Nat→Prop) (h : ∃ k, 2≤k ∧ allowed k) :
    (∀ b, (∃ D : Certified allowed,batchCost D=b) ↔ 2≤b ∧ b<alpha allowed) ∧
    (∀ u, (∃ D : Certified allowed,singleCost D=u) ↔ omega0≤u ∧ u<alpha allowed) := by
  have T := certifiedAttained allowed h
  constructor
  · intro b
    rw [←ReadingSpectrum.batchSpectrum T b]
    exact ⟨fun ⟨D,h⟩=>⟨D.type,⟨D,rfl⟩,(batchEq D).symm.trans h⟩,
      fun ⟨l,⟨D,hD⟩,e⟩=>⟨D,(batchEq D).trans (congrArg ReadingSpectrum.B hD |>.trans e)⟩⟩
  · intro u
    rw [←ReadingSpectrum.singleSpectrum T u]
    exact ⟨fun ⟨D,h⟩=>⟨D.type,⟨D,rfl⟩,(singleEq D).symm.trans h⟩,
      fun ⟨l,⟨D,hD⟩,e⟩=>⟨D,(singleEq D).trans (congrArg ReadingSpectrum.U hD |>.trans e)⟩⟩

theorem cofinality (allowed : Nat→Prop) (h : ∃ k, 2≤k ∧ allowed k) :
    (∀ D : Certified allowed,batchCost D<alpha allowed ∧ singleCost D<alpha allowed) ∧
    (∀ a<alpha allowed,∃ D : Certified allowed,a<D.type ∧ batchCost D=D.type ∧ singleCost D=D.type) := by
  have H := cofinalCosts (certifiedAttained allowed h)
  constructor
  · intro D
    rw [batchEq,singleEq]
    exact H.1 _ ⟨D,rfl⟩
  · intro a ha
    obtain ⟨l,⟨D,rfl⟩,lt,b,u⟩ := H.2 a ha
    exact ⟨D,lt,(batchEq D).trans b,(singleEq D).trans u⟩

theorem finiteSpectra (k : Nat) (hk : 2≤k) :
    (∀ b, (∃ D : Certified (·=k),batchCost D=b) ↔ 2≤b ∧ b<alpha (·=k)) ∧
    (∀ u, (∃ D : Certified (·=k),singleCost D=u) ↔ omega0≤u ∧ u<alpha (·=k)) := spectra (fun n=>n=k) ⟨k,hk,rfl⟩
theorem unionSpectra :
    (∀ b, (∃ D : Certified (fun _=>True),batchCost D=b) ↔ 2≤b ∧ b<alpha (fun _=>True)) ∧
    (∀ u, (∃ D : Certified (fun _=>True),singleCost D=u) ↔ omega0≤u ∧ u<alpha (fun _=>True)) := spectra (fun _=>True) ⟨2,by decide,trivial⟩
theorem finiteCofinality (k : Nat) (hk : 2≤k) :
    (∀ D : Certified (·=k),batchCost D<alpha (·=k) ∧ singleCost D<alpha (·=k)) ∧
    (∀ a<alpha (·=k),∃ D : Certified (·=k),a<D.type ∧ batchCost D=D.type ∧ singleCost D=D.type) := cofinality (fun n=>n=k) ⟨k,hk,rfl⟩
theorem unionCofinality :
    (∀ D : Certified (fun _=>True),batchCost D<alpha (fun _=>True) ∧ singleCost D<alpha (fun _=>True)) ∧
    (∀ a<alpha (fun _=>True),∃ D : Certified (fun _=>True),a<D.type ∧ batchCost D=D.type ∧ singleCost D=D.type) := cofinality (fun _=>True) ⟨2,by decide,trivial⟩

/-- The cofinal witnesses work unchanged for proof outputs in any sound
cell calculus satisfying the displayed logical introduction rules.
This asserts equality of actual query costs, not extraction of an
arbitrary host proof family into a source code. -/
theorem proofOutputCofinality (allowed : Nat→Prop) (h : ∃ k, 2≤k ∧ allowed k)
    (C : ∀ D : Certified allowed, OrdinalAnalysis.ProofOutput.CellCalculus (rel D.p)) :
    ∀ a<alpha allowed,∃ D : Certified allowed,a<D.type ∧
      ProofOutputRanks.proofRank (C D)
        (ProofOutputRanks.batchProofOptimality (C D) D.infinite).strategy [] = D.type ∧
      ProofOutputRanks.proofRank (C D)
        (ProofOutputRanks.singleProofOptimality (C D) D.infinite).strategy [] = D.type ∧
      ProofOutputRanks.proofRank (C D)
        (OrdinalAnalysis.ProofOutput.toProof (C D)
          (ProofOutputRanks.dummy (C D))
          (OrdinalAnalysis.Chronological.strategy (rel D.p))) [] = D.type := by
  intro a ha
  obtain ⟨D,lt,b,u⟩ := (cofinality allowed h).2 a ha
  refine ⟨D,lt,?_,?_,ProofOutputRanks.chronologicalProofRank (C D) D.infinite⟩
  · rw [ProofOutputRanks.batchProofRank]
    exact (batchEq D).symm.trans b
  · rw [ProofOutputRanks.singleProofRank]
    exact (singleEq D).symm.trans u

#print axioms proofOutputCofinality
#print axioms finiteSpectra
#print axioms unionSpectra
#print axioms finiteCofinality
#print axioms unionCofinality
end
end OrdinalAnalysisAdaptersReadingFiniteOrder436.StockReadingSpectrum
