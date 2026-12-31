import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralIndexEval
import OrdinalAnalysisAdaptersOrbitPositions436.PositionCollapse
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open Aperture.Bridge Aperture.Code
open ClassicalBuchholz GeneralNumeric
open ParameterFreeReaders.Buchholz (code uncode uncode_code code_uncode)
open scoped Classical

/-- Same concrete admitted numerical labels and same comparison on
admitted labels; outside, actual PR padding may differ deliberately. -/
structure PRIndexPresentation (I : Index) where
  cmp : PR 2
  valid : PR 1
  validExact : ∀ n, unary valid n=1 ↔ I.valid n=true
  compareExact : ∀ a b,I.valid a=true→I.valid b=true→(test cmp a b=1 ↔ I.before a b=true)
  cmpIrrefl : ∀ a,test cmp a a≠1

variable {I : Index} (P : PRIndexPresentation I)

theorem before_irrefl (t : RawTerm) : GeneralNumeric.before P.cmp t t=false := by
  induction t with
  | zero=>simp [GeneralNumeric.before]
  | cons i a t _ it=>simp [GeneralNumeric.before,tagLT,P.cmpIrrefl,it]

theorem before_raw (a b : RawTerm) (ha : rawLabels I a) (hb : rawLabels I b) :
    GeneralNumeric.before P.cmp a b=rawBefore I a b := by
  induction a generalizing b with
  | zero=>cases b <;> simp [GeneralNumeric.before,rawBefore]
  | cons i a t ia it =>
    cases b with
    | zero=>simp [GeneralNumeric.before,rawBefore]
    | cons j b u =>
      have e : tagLT P.cmp i j ↔ I.before i j=true := P.compareExact i j ha.1 hb.1
      by_cases hij : I.before i j=true
      · simp [GeneralNumeric.before,rawBefore,e,hij]
      · by_cases eq : i=j
        · subst j
          by_cases h : a=b
          · subst b
            have e' := before_irrefl P a
            rw [ia a ha.2.1 hb.2.1] at e'
            simp [GeneralNumeric.before,rawBefore,e,hij,e',it u ha.2.2 hb.2.2]
          · simp [GeneralNumeric.before,rawBefore,e,hij,h,ia b ha.2.1 hb.2.1]
        · simp [GeneralNumeric.before,rawBefore,e,hij,eq]

theorem generators_raw (i : Nat) (hi : I.valid i=true) (t : RawTerm) (ht : rawLabels I t) :
    GeneralNumeric.G P.cmp i t=generators I i t := by
  induction t with
  | zero=>rfl
  | cons j a t ia it =>
    have e : tagLT P.cmp j i ↔ I.before j i=true := P.compareExact j i ht.1 hi
    simp [GeneralNumeric.G,generators,e,ia ht.2.1,it ht.2.2]

theorem rawGenLabels (i : Nat) (t : RawTerm) (ht : rawLabels I t) :
    ∀ g∈generators I i t,rawLabels I g := by
  induction t with
  | zero=>simp [generators]
  | cons j a t ia it =>
    intro g hg
    rw [generators] at hg
    rcases List.mem_append.mp hg with h|h
    · split at h
      · simp at h
      · rcases List.mem_cons.mp h with rfl|h
        · exact ht.2.1
        · exact ia ht.2.1 g h
    · exact it ht.2.2 g h

theorem generalLegalLabels (t : RawTerm) (h : GeneralNumeric.Legal P.cmp P.valid t) :
    rawLabels I t := by
  induction t with
  | zero=>trivial
  | cons i a t ia it=>exact ⟨(P.validExact i).mp h.1,ia h.2.1,it h.2.2.1⟩

theorem head_raw (e : Encoding I) (i : Nat) (a t : RawTerm) (hi : I.valid i=true) (ha : rawLabels I a)
    (ht : rawLabels I t) :
    GeneralNumeric.headLE P.cmp i a t ↔ headOK I i a t=true := by
  cases t with
  | zero=>simp [GeneralNumeric.headLE,headOK]
  | cons j b u =>
    have h : tagLT P.cmp j i ↔ I.before j i=true := P.compareExact j i ht.1 hi
    rw [GeneralNumeric.headLE,headOK]
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',h]
    rw [before_raw P b a ht.2.1 ha]
    have tri : rawBefore I a b=true ∨ a=b ∨ rawBefore I b a=true := by
      rcases Key.trichotomy (rawEncode e a) (rawEncode e b) with l|he|r
      · exact Or.inl ((rawCompareExact e a b ha ht.2.1).mp l)
      · exact Or.inr (Or.inl (rawEncodeInj e ha ht.2.1 he))
      · exact Or.inr (Or.inr ((rawCompareExact e b a ht.2.1 ha).mp r))
    have e' : (rawBefore I b a=true ∨ b=a) ↔ rawBefore I a b=false := by
      constructor
      · rintro (h|rfl)
        · by_cases q : rawBefore I a b=true
          · exact False.elim (Key.irrefl _ (((rawCompareExact e a b ha ht.2.1).mpr q).trans
              ((rawCompareExact e b a ht.2.1 ha).mpr h)))
          · exact Bool.eq_false_iff.mpr q
        · exact Bool.eq_false_iff.mpr (fun h=>Key.irrefl _ ((rawCompareExact e _ _ ht.2.1 ht.2.1).mpr h))
      · intro h
        rcases tri with l|he|r
        · exact False.elim (Bool.false_ne_true (h ▸ l))
        · exact Or.inr he.symm
        · exact Or.inl r
    rw [e']

theorem legal_raw (e : Encoding I) (t : RawTerm) :
    GeneralNumeric.Legal P.cmp P.valid t ↔ rawLegal I t=true := by
  induction t with
  | zero=>simp [GeneralNumeric.Legal,rawLegal]
  | cons i a t ia it =>
    have eq (hi : I.valid i=true) (ha : rawLabels I a) :
        GeneralNumeric.O P.cmp i a ↔ ∀ g∈generators I i a,rawBefore I g a=true := by
      unfold GeneralNumeric.O
      rw [generators_raw P i hi a ha]
      constructor
      · intro h g hg
        rw [←before_raw P g a (rawGenLabels i a ha g hg) ha]
        exact h g hg
      · intro h g hg
        rw [before_raw P g a (rawGenLabels i a ha g hg) ha]
        exact h g hg
    constructor
    · intro h
      have hi := (P.validExact i).mp h.1
      have ha := generalLegalLabels P a h.2.1
      have ht := generalLegalLabels P t h.2.2.1
      simp only [rawLegal,Bool.and_eq_true,List.all_eq_true]
      exact ⟨⟨⟨⟨hi,ia.mp h.2.1⟩,it.mp h.2.2.1⟩,(eq hi ha).mp h.2.2.2.1⟩,
        (head_raw P e i a t hi ha ht).mp h.2.2.2.2⟩
    · intro h
      simp only [rawLegal,Bool.and_eq_true,List.all_eq_true] at h
      have hi:=h.1.1.1.1
      have ha:=rawLegalLabels a h.1.1.1.2
      have ht:=rawLegalLabels t h.1.1.2
      exact ⟨(P.validExact i).mpr hi,ia.mpr h.1.1.1.2,it.mpr h.1.1.2,
        (eq hi ha).mpr h.1.2,(head_raw P e i a t hi ha ht).mpr h.2⟩

theorem legalPR_raw (e : Encoding I) (n : Nat) :
    unary (GeneralNumeric.legalPR P.cmp P.valid) n=1 ↔ rawLegal I (uncode n)=true :=
  (GeneralNumeric.legalPRExact P.cmp P.valid n).trans (legal_raw P e (uncode n))

#print axioms legalPR_raw

end NativeLongAsk.OrderSemantic.OrbitPosition
