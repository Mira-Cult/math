import OrdinalAnalysis.TheoryNorm
import OrdinalAnalysisAdaptersTransfer436.StockCeiling
import OrdinalAnalysisAdaptersTransfer436.StockWellOrders
import OrdinalAnalysisAdaptersTransfer436.BattleRank
import OrdinalAnalysisAdaptersTransfer436.HilbertWitnesses

/-!
# Independent numerical-order norms and limits of promotion
Search terms · Stock gradeNorm | bar induction | single-battle rank |
arithmetical comprehension | successor closure | certified spectrum |
constant singleton | exact type at every index | proof coverage

The Stock comparison uses all binary strict linear PR programs on Nat
whose WO singleton is derivable at the selected finite ceiling. The BI
comparison uses all such programs with the L2 formula wfF. The latter
comparison cannot have norm ω, even though the atomic battle family has
exact supremum ω.
-/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysis.TheoryNorm
open Scoped

section
variable {T : JudgmentPresentation} {D : Source T}

/-- The numerical order is well founded by object soundness. -/
instance Certified.isWellOrder (i : Certified D) : IsWellOrder Nat i.before where
  wf := i.wf
  trichotomous x y h g := by
    rcases i.total x y with r|r|r
    · exact r
    · exact False.elim (h r)
    · exact False.elim (g r)

/-- On ordinary ordinals the abstract initial-segment test recognizes
exactly the Mathlib order type, with no cofinality shortcut. -/
theorem hasType_iff (i : Certified D) (a : Ordinal.{0}) :
    HasType (· < ·) i a ↔ Ordinal.type i.before = a := by
  constructor
  · rintro ⟨e,h⟩
    let f : Nat → Set.Iio a := fun n => ⟨e.embed n, (h _).mpr ⟨n,rfl⟩⟩
    have bij : Function.Bijective f := by
      constructor
      · exact fun x y r => e.injective x y (congrArg Subtype.val r)
      · intro b
        obtain ⟨x,hx⟩ := (h _).mp b.property
        exact ⟨x,Subtype.ext hx⟩
    let g : i.before ≃r (fun x y : Set.Iio a => x < y) :=
      ⟨Equiv.ofBijective f bij, e.exact _ _⟩
    exact (g.trans Ordinal.ToType.mk.toRelIsoLT).ordinalType_congr.trans (Ordinal.type_toType a)
  · rintro rfl
    exact ⟨⟨Ordinal.typein i.before, fun _ _ h => Ordinal.typein_injective i.before h,
      fun _ _ => Ordinal.typein_lt_typein i.before⟩,
      fun _ => (Ordinal.mem_range_typein_iff i.before).symm⟩

theorem ordinalScale : Scale (A := Ordinal.{0}) (· < ·) (· ≤ ·) :=
  ⟨wellFounded_lt, lt_trans, lt_trichotomy, fun _ _ => le_iff_lt_or_eq⟩

/-- The independent criterion on the standard scale. Every admitted code
appears without reference to the family the analyst wants to calibrate. -/
theorem isNorm_iff (D : Source T) (a : Ordinal.{0}) :
    IsNorm D (· < ·) (· ≤ ·) a ↔
      SupremumCalibration (· ≤ ·) (fun i : Certified D => Ordinal.type i.before) a := by
  constructor
  · intro n
    constructor
    intro b
    rw [n.exact]
    refine ⟨fun h i => h i _ ((hasType_iff i _).mpr rfl), ?_⟩
    intro h i v hv
    rw [← (hasType_iff i _).mp hv]
    exact h i
  · intro m
    refine ⟨ordinalScale, fun i => ⟨_,(hasType_iff i _).mpr rfl⟩, ?_⟩
    intro b
    rw [m.exact]
    constructor
    · intro h i v hv
      rw [← (hasType_iff i _).mp hv]
      exact h i
    · exact fun h i => h i _ ((hasType_iff i _).mpr rfl)

end

namespace Stock
open Aperture.Levels NativeLongAsk.HistoricalQuietGraph Aperture.Bridge
open OrdinalAnalysisAdapters.Stock OrdinalAnalysisAdapters.StockStages
open OrdinalAnalysisAdapters.StockCeiling
variable {k : Nat} (hk : 2 ≤ k)

def source : Source (.ofCalculus (stock k)) where
  Code := PR 2
  test := test
  sentence := woSentence hk
  truth := standard
  meaning := standardWO hk
  sound p h := by
    obtain ⟨pf,hpf⟩ := h
    exact standardSound.sound pf _ (checkerRecognizes k pf _ hpf)

def forget (j : Present k) : Certified (source hk) where
  code := j.code
  proof := ⟨j.proof,j.checked⟩
  binary := j.binary
  irrefl := j.irreflexive
  trans := j.transitive
  total := j.linear

/-- In the reverse direction we only need proof existence. No uniform
choice of proof from a derivability predicate is used. -/
theorem forget_surjective (i : Certified (source hk)) :
    ∃ j : Present k, forget hk j = i := by
  obtain ⟨pf,h⟩ := i.proof
  exact ⟨⟨⟨i.code,pf,h⟩,i.binary,i.irrefl,i.trans,i.total⟩,rfl⟩

theorem covers (i : Certified (source hk)) :
    ∃ j : Present k, presentRelation j = i.before := by
  obtain ⟨j,rfl⟩ := forget_surjective hk i
  exact ⟨j,rfl⟩

theorem identified : IsNorm (source hk) (· < ·) (· ≤ ·) (gradeNorm k) := by
  apply (isNorm_iff _ _).mpr
  constructor
  intro b
  rw [gradeNorm, Ordinal.iSup_le_iff]
  constructor
  · intro h i
    obtain ⟨j, e⟩ := covers hk i
    have g : presentRelation j ≃r i.before := ⟨Equiv.refl _, by intro x y; rw [e]; rfl⟩
    exact g.ordinalType_congr ▸ h j
  · exact fun h j => h (forget hk j)

def measured : Scope (Source (.ofCalculus (stock k))) (Type)
    (Measurement (Present k) Ordinal.{0}) :=
  Scope.measured (.theory (.ofCalculus (stock k))) (source hk)
    ⟨(· ≤ ·), fun j => Ordinal.type (presentRelation j), gradeNorm k⟩ .host none

/-- The source family itself, at the fixed finite ceiling. No result
about a derived machine's execution rank is implicit. -/
theorem calibrated : Calibration (source hk) (· < ·) (measured hk) where
  theory := rfl
  family := rfl
  sourceInhabited := by
    obtain ⟨i, _⟩ := inhabited hk
    exact ⟨forget hk i⟩
  familyInhabited := by
    obtain ⟨i, _⟩ := inhabited hk
    exact ⟨i⟩
  host := rfl
  external := rfl
  measured := ⟨fun _ => Ordinal.iSup_le_iff⟩
  identified := identified hk

def key (k : Nat) : Adapters.AdapterKey :=
  ⟨"Stock Z_" ++ toString k, "order type of a certified PR comparison", none⟩

instance dictionary :
    Adapters.Provides ((measured hk).profile (key k))
      (Fixed (measured hk) (Calibration (source hk) (· < ·))) :=
  Scoped.install _ _ _ (calibrated hk)

/-- Selection checks both the source and the supremum at this specific
presentation, independently of the textual discovery key. -/
theorem selected : Calibration (source hk) (· < ·) (measured hk) :=
  Scoped.read (measured hk) (key k) (Calibration (source hk) (· < ·))

/-- The certified program of a Present input is fixed before measuring
it. The map hits every program, including every distinct code for an
isomorphic order. -/
theorem spectrum : SourceSpectrum (source hk) (· < ·) (forget hk) (measured hk) where
  toCalibration := selected hk
  coverage := forget_surjective hk
  exactType j a := hasType_iff (forget hk j) a

instance spectrumDictionary :
    Adapters.Provides ((measured hk).profile (key k))
      (Fixed (measured hk) (SourceSpectrum (source hk) (· < ·) (forget hk))) :=
  Scoped.install _ _ _ (spectrum hk)

theorem selectedSpectrum :
    SourceSpectrum (source hk) (· < ·) (forget hk) (measured hk) :=
  Scoped.read (measured hk) (key k) (SourceSpectrum (source hk) (· < ·) (forget hk))

/-- Keep the actual theory and the correct independent norm. Replace
the family by a single item labeled with that norm. -/
def singleton : Scope (Source (.ofCalculus (stock k))) Type (Measurement Unit Ordinal.{0}) :=
  Scope.measured (.theory (.ofCalculus (stock k))) (source hk)
    ⟨(· ≤ ·), fun _ => gradeNorm k, gradeNorm k⟩ .host none

theorem singletonCalibrated : Calibration (source hk) (· < ·) (singleton hk) where
  theory := rfl
  family := rfl
  sourceInhabited := (selected hk).sourceInhabited
  familyInhabited := ⟨()⟩
  host := rfl
  external := rfl
  measured := ⟨fun _ => ⟨fun h _ => h, fun h => h ()⟩⟩
  identified := identified hk

/-- Here strictness is a separate Stock theorem from successor closure.
No certified comparison can justify the singleton label, whatever map
is proposed after the fact. -/
theorem singletonRejected (candidate : Unit → Certified (source hk)) :
    ¬ SourceSpectrum (source hk) (· < ·) candidate (singleton hk) := by
  intro h
  have miss : ∀ i : Certified (source hk), ¬ HasType (· < ·) i (gradeNorm k) := by
    intro i hi
    obtain ⟨j,rfl⟩ := forget_surjective hk i
    exact (stockCeilingStrict hk j).ne ((hasType_iff _ _).mp hi)
  exact h.omits miss () rfl

end Stock

namespace BI
open L2Logic L2Logic.L2 L2Logic.Pi11CABI LogicCommon.Hilbert
open PALogic.PAControls (freshVar freshVar_not_mem)
open Aperture.Bridge Aperture.Code
open L2Logic.ACA0.PRWellFoundedness
open ArithmeticWitnesses.BarInduction

private theorem selfSubst (p : Form) (Y : Nat) :
    SafeSubst1 Y Y p ∧ p.subst1 Y Y = p := by
  induction p with
  | mem t X => by_cases e : X = Y <;> simp [Form.subst1,SafeSubst1,e]
  | all1 X p ih => by_cases e : X = Y <;> simp [Form.subst1,SafeSubst1,e,ih]
  | _ => simp_all [Form.subst1,SafeSubst1]

/-- Remove the dummy universal set quantifier inside comprehension. -/
private theorem simplify (m p : Form) (Y : Nat) (hy : Y ∉ p.freeSetVars) :
    Derives (.imp (.iff m (.all1 Y p)) (.iff m p)) := by
  have r := Derives.all1Elim Y Y p (selfSubst p Y).1
  rw [(selfSubst p Y).2] at r
  let Γ := [Form.iff m (.all1 Y p)]
  let H := Context.under hilbert Γ
  have t : H.derives (H.iff m (.all1 Y p)) := Context.hyp hilbert (List.mem_cons_self)
  exact Context.iffIntro hilbert
    (H.imp_syl (H.iff_mp t) (Context.lift hilbert Γ r))
    (H.imp_syl (Context.lift hilbert Γ (Derives.all1Vacuous Y p hy)) (H.iff_mpr t))

private theorem arithComp (x X : Nat) (p : Form) (ha : IsArith p)
    (hf : X ∉ p.freeSetVars) : Derives (CodedOmega.arithCA x X p) := by
  let Y := freshVar (X :: p.freeSetVars)
  have fresh : Y ∉ X :: p.freeSetVars := freshVar_not_mem _
  have hy : Y ∉ p.freeSetVars := fun h => fresh (.tail _ h)
  have ne : X ≠ Y := fun e => fresh (by simp [e])
  let m := Form.mem (.var x) X
  have step := (Derives.all0Dist x _ _).mp (Derives.gen0 x (simplify m p Y hy))
  have n := hilbert.contrapos step
  have l := (Derives.all1Dist X _ _).mp (Derives.gen1 X n)
  exact Derives.mp (hilbert.contrapos l) (.pi11_ca x X Y p ha ne hf)

/-- Literal inclusion into Π¹₁-CA + BI. In particular this transports
the ACA₀ theorem adjoining a greatest point, including its premise. -/
theorem ofACA {p : Form} (d : ACA0.Derives (fun _ => False) p) : Derives p := by
  induction d with
  | extra h => exact h.elim
  | mp _ _ ih jh => exact .mp ih jh
  | gen0 x _ ih => exact .gen0 x ih
  | gen1 X _ ih => exact .gen1 X ih
  | ax a =>
    cases a with
    | k1 p q => exact .k1 p q
    | k2 p q r => exact .k2 p q r
    | k3 p q => exact .k3 p q
    | all0Dist x p q => exact .all0Dist x p q
    | all0Vacuous x p h => exact .all0Vacuous x p h
    | all0Elim x t p h => exact .all0Elim x t p h
    | all1Dist x p q => exact .all1Dist x p q
    | all1Vacuous x p h => exact .all1Vacuous x p h
    | all1Elim x y p h => exact .all1Elim x y p h
    | eqRefl t => exact .eqRefl t
    | eqSubst x t u p h g => exact .eqSubst x t u p h g
    | pa1 t => exact .pa1 t
    | pa2 t u => exact .pa2 t u
    | pa3 t => exact .pa3 t
    | pa4 t u => exact .pa4 t u
    | pa5 t => exact .pa5 t
    | pa6 t u => exact .pa6 t u
    | ltZero t => exact .ltZero t
    | ltSucc t u => exact .ltSucc t u
    | ind x p _ h g => exact .ind x p h g
    | arithComp x X p ha hf => exact arithComp x X p ha hf

private theorem full (p : Form) (a : PALogic.Spec.PA.Env) (s : SetEnv) :
    p.holdsIndexed standardMember a s ↔ p.holds a s := by
  induction p generalizing a s <;>
    simp_all only [Form.holdsIndexed,Form.holds,standardMember]
  rfl

abbrev source : Source presentation where
  Code := PR 2
  test := test
  sentence := wfF
  truth := SentenceTrue
  meaning p := by
    constructor
    · intro h
      exact (wfFStandardExact p _ _).mp ((full _ _ _).mpr (h (fun _ => 0) (fun _ _ => False)))
    · exact fun h a s => (full _ a s).mp ((wfFStandardExact p _ _).mpr h)
  sound _ h := pi11_cabi_sound h

/-- An actual BI derivation for the literal successor program follows by
modus ponens. The order conditions do not depend on proof existence. -/
def successor (i : Certified source) : Certified source where
  code := adjoinTop i.code
  proof := Derives.mp (ofACA (addTopPreservesWF i.code)) i.proof
  binary x y := by
    change test (adjoinTop i.code) x y = 0 ∨ test (adjoinTop i.code) x y = 1
    rw [adjoinTopExact]
    split
    · exact .inl rfl
    split
    · exact .inr rfl
    exact i.binary _ _
  irrefl x := by
    change test (adjoinTop i.code) x x ≠ 1
    rw [adjoinTopExact]
    by_cases h : x = 0
    · simp [h]
    · simpa [h] using i.irrefl (x - 1)
  trans := by
    intro x y z h g
    change test (adjoinTop i.code) x y = 1 at h
    change test (adjoinTop i.code) y z = 1 at g
    change test (adjoinTop i.code) x z = 1
    simp only [adjoinTopExact] at *
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0 <;>
      simp [hx,hy,hz] at *
    exact i.trans h g
  total x y := by
    change x = y ∨ test (adjoinTop i.code) x y = 1 ∨ test (adjoinTop i.code) y x = 1
    cases x <;> cases y <;> simp [adjoinTopExact]
    exact i.total _ _

theorem successorType (i : Certified source) :
    Ordinal.type (successor i).before = Ordinal.type i.before + 1 := by
  let e : Sum.Lex i.before (@emptyRelation _root_.Unit) ≃r (successor i).before :=
    NativeLongAsk.HistoricalQuietGraph.successorCodeIso i.code
  rw [← e.ordinalType_congr, Ordinal.type_sum_lex, Ordinal.type_unit]

/-- No computation of the BI ordinal is needed. If the spectrum were
empty, its least upper bound would be zero. Otherwise adjoining a top
gives a certified order strictly above ω. -/
theorem notOmega : ¬ IsNorm source (· < ·) (· ≤ ·) Ordinal.omega0.{0} := by
  intro h
  have g := (isNorm_iff _ _).mp h
  apply Ordinal.omega0_pos.not_ge
  apply (g.exact _).mpr
  intro i
  have infinite : Ordinal.omega0 ≤ Ordinal.type i.before := by
    apply le_trans _ (Cardinal.ord_card_le (Ordinal.type i.before))
    apply Cardinal.omega0_le_ord.mpr
    rw [Ordinal.card_type, Cardinal.mk_nat]
  have upper := (g.exact _).mp le_rfl (successor i)
  rw [successorType] at upper
  exact False.elim ((lt_add_one _).not_ge (upper.trans infinite))

open OrdinalAnalysisAdaptersBuchholzProof436.Reduction

/-- Even relabeling the deterministic battle family as a theory-level
analysis cannot promote its exact atomic supremum to the BI norm. -/
theorem noBattleCalibration (u : Nat → Nat) {P : Type} (p : P) (c : Ordinal.{0}) :
    ¬ Calibration source (· < ·)
      (Scope.measured (.theory presentation) p
        ⟨(· ≤ ·), launchRank u, c⟩ .host none) := by
  intro h
  have g : SupremumCalibration (· ≤ ·) (launchRank u) c := h.measured
  have eq : c = Ordinal.omega0 :=
    le_antisymm ((g.exact _).mpr (((calibrated u).exact _).mp le_rfl))
      (((calibrated u).exact _).mpr ((g.exact _).mp le_rfl))
  subst c
  exact notOmega h.identified

end BI
end OrdinalAnalysis.TheoryNorm
end
