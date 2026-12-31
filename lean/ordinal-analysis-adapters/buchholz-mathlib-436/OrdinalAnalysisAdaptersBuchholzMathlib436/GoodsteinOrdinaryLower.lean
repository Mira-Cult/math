import OrdinalAnalysisAdaptersBuchholzMathlib436.GoodsteinLowerArg
import OrdinalAnalysisAdaptersBuchholzMathlib436.GoodsteinOrdinaryUpper
import OrdinalAnalysisAdaptersBuchholzMathlib436.UBoundary
set_option autoImplicit false
universe u v
namespace OrdinalAnalysis.HereditaryGoodstein
open Ordinal Set ClassicalBuchholz ParameterFreeReaders.Buchholz ParameterFreeReaders.Buchholz.Relative
noncomputable section
variable {o : Ordinal.{0}} (C : GCollapse o)

theorem boundsMap {X : Type u} {Y : Type v} (f : X→Y) (w : Word X) (n : Nat) :
    Bounds n (ParameterFreeReaders.Buchholz.Relative.map f w) ↔ Bounds n w := by
  induction w with
  | zero=>rfl
  | atom x t it=>exact it
  | pos i a t ia it=>simp [Bounds,ParameterFreeReaders.Buchholz.Relative.map,ia,it]

theorem eraseLow (t : Term) (ht : CountableWord t) : Bounds 0 (erase t) := by
  induction t with
  | zero=>trivial
  | cons i a t ia it=>
    have e:=head_zero ht.2
    subst i
    have htail : CountableWord t :=
      ⟨ht.1.2.1,trans (legalTailLT _ _ _ ht.1) ht.2⟩
    simpa [erase,Bounds] using it htail

private theorem freshSupportCut (t : FreshCut 1) : ∀ x∈Support (erase t.val),
    ParameterFreeReaders.Buchholz.Legal (D 0 x) ∧ Bounded 1 x := by
  intro x hx
  have h := F_legal 0 t.val t.property.1 (erase_support_F _ _ hx)
  exact ⟨⟨h.1,trivial,h.2,trivial⟩,erase_support_bounded _ _ (fresh_bounded t.property) _ hx⟩

def freshArgs (t : FreshCut 1) : Word (CutArg 1) :=
  attach (fun x=>ParameterFreeReaders.Buchholz.Legal (D 0 x) ∧ Bounded 1 x)
    (erase t.val) (freshSupportCut t)

theorem freshArgsEq (t : FreshCut 1) :
    ParameterFreeReaders.Buchholz.Relative.map Subtype.val (freshArgs t)=erase t.val :=
  map_attach _ _ _

theorem freshArgsLegal (t : FreshCut 1) : ParameterFreeReaders.Buchholz.Relative.Legal 1 cutLT (freshArgs t) := by
  apply map_legal_reflect (f:=Subtype.val) (s:=LT) (r:=cutLT) (fun _ _ h=>Subtype.ext h) (fun _ _ h=>h)
  rw [freshArgsEq]
  exact erase_legal _ _ t.property.1 (fresh_bounded t.property)

theorem freshArgsBefore {a b : FreshCut 1} (h : LT a.val b.val) :
    ParameterFreeReaders.Buchholz.Relative.Before cutLT (freshArgs a) (freshArgs b) := by
  apply map_before_reflect Subtype.val (fun _ _ h=>Subtype.ext h) (s:=LT) (fun _ _ h=>h)
  rw [freshArgsEq,freshArgsEq]
  exact erase_before h

theorem freshArgsLow (t : FreshCut 1) : Bounds 0 (freshArgs t) := by
  apply (boundsMap Subtype.val _ _).mp
  rw [freshArgsEq]
  exact eraseLow _ (fresh_below_countable _ t.property)

def labelledFresh (t : FreshCut 1) : W1 o :=
  ⟨ParameterFreeReaders.Buchholz.Relative.map (lowValue C) (freshArgs t),
    map_legal (f:=lowValue C) (s:=fun x y : Set.Iio o=>x.val<y.val) (lowValueStrict C) _ (freshArgsLegal t)⟩

theorem labelledLow (t : FreshCut 1) : Bounds 0 (labelledFresh C t).val :=
  (boundsMap (lowValue C) _ _).mpr (freshArgsLow t)

theorem labelledBefore {a b : FreshCut 1} (h : LT a.val b.val) :
    ParameterFreeReaders.Buchholz.Relative.Before (fun x y : Set.Iio o=>x.val<y.val)
      (labelledFresh C a).val (labelledFresh C b).val :=
  map_before (lowValue C) (lowValueStrict C) (freshArgsBefore h)

def topLow : Word (Set.Iio o)→Set.Iio o
  | .atom x _=>x
  | _=>reserve C

theorem topSupport {w : Word (Set.Iio o)} (h : ParameterFreeReaders.Buchholz.Relative.Legal 1
    (fun x y : Set.Iio o=>x.val<y.val) w) (hb : Bounds 0 w) :
    ∀ x∈Support w, x.val≤(topLow C w).val := by
  induction w with
  | zero=>simp [Support]
  | pos i a t=>have hh:=hb.1;omega
  | atom y t it=>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact le_rfl
    · have hh := it h.1 hb x hx
      have ht : (topLow C t).val≤y.val := by
        cases t with
        | zero=>simp [Support] at hx
        | pos i a u=>have hh:=hb.1;omega
        | atom z u=>
          change z.val≤y.val
          rcases h.2 with h|h|h
          · cases h
          · change Word.atom z .zero=Word.atom y .zero at h;cases h;exact le_rfl
          · change ParameterFreeReaders.Buchholz.Relative.Before _ (.atom z .zero) (.atom y .zero) at h
            cases h with
            | atom h=>exact h.le
            | atomTail h=>cases h
      exact hh.trans ht

theorem topEarlier {w u : Word (Set.Iio o)} (hw : Bounds 0 w) (hu : Bounds 0 u)
    (h : ParameterFreeReaders.Buchholz.Relative.Before (fun x y : Set.Iio o=>x.val<y.val) w u) :
    (topLow C w).val≤(topLow C u).val ∨ topLow C w=reserve C := by
  cases h with
  | zeroAtom=>exact .inr rfl
  | zeroPos=>exact .inr rfl
  | atom h=>exact .inl h.le
  | atomTail=>exact .inl le_rfl
  | atomPos=>have hh:=hu.1;omega
  | index=>have hh:=hw.1;omega
  | arg=>have hh:=hw.1;omega
  | tail=>have hh:=hw.1;omega

def topLift (w : W1 o) : G (fun x y : Set.Iio o=>x.val<y.val) :=
  ⟨wrap (topLow C w.val) (wordLift C w).val,wrapLegal _ (wordLift C w).property⟩
def topTheta (w : W1 o) : Set.Iio o := C.theta (topLift C w)
theorem topThetaTop (w : W1 o) : (topLow C w.val).val<(topTheta C w).val :=
  C.support_lt _ _ (by simp [topLift,wrap,support])
theorem topThetaReserve (w : W1 o) : (reserve C).val<(topTheta C w).val :=
  C.support_lt _ _ (by simp [topLift,wordLift,wrap,support])

theorem topThetaStrict {w u : W1 o} (hw : Bounds 0 w.val) (hu : Bounds 0 u.val)
    (h : ParameterFreeReaders.Buchholz.Relative.Before (fun x y : Set.Iio o=>x.val<y.val) w.val u.val) :
    (topTheta C w).val<(topTheta C u).val := by
  apply C.comparison (topLift C w) (topLift C u) (.exp (.exp (wordEncBefore C w.property u.property h)))
  intro x hx
  have htop : (topLow C w.val).val<(topTheta C u).val := by
    rcases topEarlier C hw hu h with h|h
    · exact h.trans_lt (topThetaTop C u)
    · rw [h];exact topThetaReserve C u
  simp only [topLift,wordLift,wrap,support,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with (hx|rfl)|rfl
  · rcases wordEncSupportBound C _ _ hx with h|h
    · exact (topSupport C w.property hw x h).trans_lt htop
    · exact h.trans_lt (topThetaReserve C u)
  · exact topThetaReserve C u
  · exact htop

def freshLower (t : FreshCut 1) : Set.Iio o := topTheta C (labelledFresh C t)
theorem freshLowerStrict {a b : FreshCut 1} (h : LT a.val b.val) :
    (freshLower C a).val<(freshLower C b).val :=
  topThetaStrict C (labelledLow C a) (labelledLow C b) (labelledBefore C h)

theorem goodsteinLower (C : GCollapse o) : bachmannHoward≤o := by
  apply UBoundary.interval_le (fun x=>freshLower C (UBoundary.fromOrd 1 x))
  intro x y h
  exact freshLowerStrict C (UBoundary.fromOrd_strict 1 x y h)
theorem a4Lower (A : A4Collapse o) : bachmannHoward≤o := goodsteinLower A.toG

#print axioms goodsteinLower
theorem a4Least : Nonempty (A4Collapse bachmannHoward) ∧
    ∀ o : Ordinal.{0}, Nonempty (A4Collapse o) → bachmannHoward≤o := by
  obtain ⟨a,ha,⟨A⟩⟩:=a4Upper
  have e:a=bachmannHoward:=le_antisymm ha (a4Lower A)
  refine ⟨e ▸ ⟨A⟩,?_⟩
  intro b ⟨B⟩
  exact a4Lower B

theorem goodsteinLeast : Nonempty (GCollapse bachmannHoward) ∧
    ∀ o : Ordinal.{0}, Nonempty (GCollapse o) → bachmannHoward≤o :=
  ⟨(a4CollapseIff _).mp a4Least.1,fun _ ⟨B⟩=>goodsteinLower B⟩

theorem a4LeastOrdinal :
    sInf {o : Ordinal.{0} | Nonempty (A4Collapse o)}=bachmannHoward := by
  apply le_antisymm
  · exact csInf_le' (s := {o : Ordinal.{0} | Nonempty (A4Collapse o)}) a4Least.1
  · exact a4Least.2 _ (csInf_mem (s := {o : Ordinal.{0} | Nonempty (A4Collapse o)}) ⟨_,a4Least.1⟩)

#print axioms a4Lower
#print axioms a4Least
#print axioms goodsteinLeast
#print axioms a4LeastOrdinal
end
end OrdinalAnalysis.HereditaryGoodstein
