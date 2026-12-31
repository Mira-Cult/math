import ParameterFreeReadersCoding.ReaderConventionalLabels
import ParameterFreeReadersRank.FullHistoryRank
import ParameterFreeReadersRank.CutRank

namespace ParameterFreeReaders.Buchholz.ID
open ParameterFreeReaders.Buchholz Ordinal

def HistoryRelation (truth : Nat → List Nat → Bool) (r : Nat) (y x : Nat) : Prop :=
  truth r [y,x]=true

theorem HistoryValid.appendLast {truth : Nat → List Nat → Bool} {r : Nat} {xs : List Nat}
    {x y : Nat} (h : HistoryValid truth r (xs++[x])) (he : HistoryRelation truth r y x) :
    HistoryValid truth r ((xs++[x])++[y]) := by
  intro i a b ha hb
  have hib := getSomeBound hb
  simp only [List.length_append,List.length_singleton] at hib
  by_cases hi : i+1 < (xs++[x]).length
  · rw [List.getElem?_append_left (show i < (xs++[x]).length by omega)] at ha
    rw [List.getElem?_append_left hi] at hb
    exact h i a b ha hb
  · have hi' : i=xs.length := by simp at hi; omega
    subst i
    have hlt : xs.length < (xs++[x]).length := by simp
    rw [List.getElem?_append_left hlt,List.getElem?_append_right (Nat.le_refl _)] at ha
    rw [List.getElem?_append_right (by simp)] at hb
    simp at ha hb
    subst a; subst b
    exact he

def RootCut (B : Bank) {truth : Nat → List Nat → Bool}
    (d : StandardProof B truth [pointAtom 0]) :=
  {t : Term // Legal t ∧ LT t (D 0 (Buchholz.B B.operators.length (3+d.compileClosed.degree)))}

def RootCut.rel {B truth} (d : StandardProof B truth [pointAtom 0]) (a b : RootCut B d) : Prop :=
  LT a.val b.val

theorem RootCut.wo {B truth r} (d : StandardProof B truth [pointAtom 0]) (hOp : B.operator 0=accessibilityOperator r) :
    IsWellOrder (RootCut B d) (RootCut.rel d) where
  trichotomous a b ha hb := by
    rcases Buchholz.trichotomy a.val b.val with h|h|h
    · exact False.elim (ha h)
    · exact Subtype.ext h
    · exact False.elim (hb h)
  wf := finiteCutWF _ _ (B.accessibilityNonempty r hOp)

def historyCutPoint (B : Bank) (hB : B.scoped) (truth : Nat → List Nat → Bool)
    (r : Nat) (hOp : B.operator 0=accessibilityOperator r)
    (d : StandardProof B truth [pointAtom 0]) (xs : List Nat)
    (hx : 0∈xs) (hp : HistoryValid truth r xs) : RootCut B d :=
  let h := historyLabelLegal B hB truth r 0 hOp d xs hx hp
  ⟨historyLabel B hB truth r 0 hOp d xs hx hp,h.1,h.2.2⟩

/-- Every endpoint rank in the arithmetic comparison is bounded by
the conventional ordinal position of its actual supplied path label.
This directly bounds the KB-order type, not merely execution depth. -/
theorem historyRankBound (B : Bank) (hB : B.scoped) (truth : Nat → List Nat → Bool)
    (r : Nat) (hOp : B.operator 0=accessibilityOperator r)
    (d : StandardProof B truth [pointAtom 0])
    (wf : WellFounded (HistoryRelation truth r)) :
    let := RootCut.wo d hOp
    ∀ x xs (hx : 0∈xs++[x]) (hp : HistoryValid truth r (xs++[x])),
      @WellFounded.rank _ (HistoryRelation truth r) wf x ≤
        Ordinal.typein (RootCut.rel d) (historyCutPoint B hB truth r hOp d (xs++[x]) hx hp) := by
  let := RootCut.wo d hOp
  let := wf
  dsimp only
  intro x
  induction x using WellFounded.induction wf with
  | h x ih =>
    intro xs hx hp
    rw [WellFounded.rank_eq,Ordinal.iSup_le_iff]
    intro y
    have hp' := hp.appendLast y.property
    have hx' : 0∈(xs++[x])++[y.val] := List.mem_append.mpr (Or.inl hx)
    have hb := ih y.val y.property (xs++[x]) hx' hp'
    have hlt : RootCut.rel d
        (historyCutPoint B hB truth r hOp d ((xs++[x])++[y.val]) hx' hp')
        (historyCutPoint B hB truth r hOp d (xs++[x]) hx hp) :=
      historyLabelStrict B hB truth r 0 hOp d (xs++[x]) y.val hx hp hp'
    exact Order.succ_le_of_lt (hb.trans_lt ((Ordinal.typein_lt_typein (RootCut.rel d)).2 hlt))

#print axioms historyRankBound

end ParameterFreeReaders.Buchholz.ID

namespace ParameterFreeReaders.Numeric
open Aperture.Bridge Aperture.Code ParameterFreeReaders.Buchholz.ID

def PRHistoryRelation (p : PR 3) (t : Term) (y x : Nat) : Prop :=
  test (historyPR p t) y x=1

theorem positivePRHistoryWO (p : PR 3) {D t a}
    (bank : Acyclic D) (h : PositiveTyped D [] t a) :
    IsWellOrder Nat (PRHistoryRelation p t) where
  trichotomous x y hxy hyx := by
    rcases compare_linear (dispatch p) t x y with h|h|h
    · exact False.elim (hxy ((historyPRExact p t _ _).mpr h))
    · exact h
    · exact False.elim (hyx ((historyPRExact p t _ _).mpr h))
  wf := positiveHistoryPRWellFounded p bank h

theorem augmentedWF (p : PR 3) (t : Term) (truth : Nat → List Nat → Bool) (r : Nat)
    (hTruth : ∀ y x,truth r [y,x]=true ↔ test (augmentedHistoryPR p t) y x=1)
    (wf : WellFounded (PRHistoryRelation p t)) :
    WellFounded (HistoryRelation truth r) := by
  have lift : ∀ x, Acc (PRHistoryRelation p t) x → Acc (HistoryRelation truth r) (x+1) := by
    intro x h
    induction h with
    | intro x hs ih =>
      constructor
      intro y hy
      have he := (augmentedHistoryPRExact p t _ _).mp ((hTruth y (x+1)).mp hy)
      obtain ⟨hy',he⟩ := he
      rcases he with h|⟨hx,hh⟩
      · omega
      · have hpr : PRHistoryRelation p t (y-1) x :=
          (historyPRExact p t _ _).mpr (by simpa using hh)
        have ha := ih (y-1) hpr
        have hy0 : y-1+1=y := by omega
        rwa [hy0] at ha
  constructor
  intro x
  cases x with
  | zero =>
    constructor
    intro y hy
    have he := (augmentedHistoryPRExact p t _ _).mp ((hTruth y 0).mp hy)
    have h := lift (y-1) (wf.apply (y-1))
    have hy0 : y-1+1=y := by have := he.1; omega
    rwa [hy0] at h
  | succ x => exact lift x (wf.apply x)

open Ordinal ParameterFreeReaders.Buchholz in
/-- Exact conditional upper comparison for the augmented actual PR
reader history order. The sole unprovided source ingredient is an
ordinary finite-ID proof of its first accessibility row at the added
greatest point. No assumed rank estimate is in the interface. -/
theorem readerHistoryTypeBound (p : PR 3) {D t a} (bank : Acyclic D)
    (h : PositiveTyped D [] t a) (B : Bank) (hB : B.scoped)
    (truth : Nat → List Nat → Bool) (r : Nat)
    (hTruth : ∀ y x,truth r [y,x]=true ↔ test (augmentedHistoryPR p t) y x=1)
    (hOp : B.operator 0=accessibilityOperator r)
    (d : StandardProof B truth [pointAtom 0]) :
    let := positivePRHistoryWO p bank h
    let := RootCut.wo d hOp
    Ordinal.type (PRHistoryRelation p t)<Ordinal.type (RootCut.rel d) := by
  let := positivePRHistoryWO p bank h
  let := RootCut.wo d hOp
  let wf := augmentedWF p t truth r hTruth (positiveHistoryPRWellFounded p bank h)
  let := wf
  have hR : ∀ x y, PRHistoryRelation p t x y → HistoryRelation truth r (x+1) (y+1) := by
    intro x y hh
    apply (hTruth _ _).mpr
    apply (augmentedHistoryPRExact p t _ _).mpr
    exact ⟨by omega,Or.inr ⟨by omega,by simpa using (historyPRExact p t _ _).mp hh⟩⟩
  have hmap (x : Nat) :
      WellFounded.rank (PRHistoryRelation p t) x ≤ WellFounded.rank (HistoryRelation truth r) (x+1) :=
    rankBoundBy (PRHistoryRelation p t) (fun x=>WellFounded.rank (HistoryRelation truth r) (x+1))
      (fun _ _ h=>WellFounded.rank_lt_of_rel (hR _ _ h)) x
  have htop (x : Nat) : WellFounded.rank (PRHistoryRelation p t) x <
      WellFounded.rank (HistoryRelation truth r) 0 := by
    apply (hmap x).trans_lt
    apply WellFounded.rank_lt_of_rel
    exact (hTruth _ _).mpr ((augmentedHistoryPRExact p t _ _).mpr ⟨by omega,Or.inl rfl⟩)
  have htype : Ordinal.type (PRHistoryRelation p t) ≤ WellFounded.rank (HistoryRelation truth r) 0 := by
    by_contra hh
    have hlt : WellFounded.rank (HistoryRelation truth r) 0<Ordinal.type (PRHistoryRelation p t) :=
      lt_of_not_ge hh
    let x := Ordinal.enum (PRHistoryRelation p t) ⟨_,hlt⟩
    have ho := htop x
    rw [WellFounded.rank_eq_typein] at ho
    change Ordinal.typein (PRHistoryRelation p t) (Ordinal.enum (PRHistoryRelation p t) ⟨_,hlt⟩)<_ at ho
    rw [Ordinal.typein_enum] at ho
    exact (lt_irrefl _ ho)
  have hp : HistoryValid truth r [0] := by
    intro i x y hx hy
    cases i with
    | zero => cases hy
    | succ i => simp at hx
  have hr := historyRankBound B hB truth r hOp d wf 0 [] (by simp) hp
  exact (htype.trans hr).trans_lt (Ordinal.typein_lt_type (RootCut.rel d) _)

#print axioms readerHistoryTypeBound

end ParameterFreeReaders.Numeric
