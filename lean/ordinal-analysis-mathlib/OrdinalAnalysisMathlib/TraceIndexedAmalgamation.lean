import OrdinalAnalysisMathlib.TraceIndexedComparison
import Mathlib.Data.Fintype.EquivFin

/-! A computable finite amalgamation of two increasing tuples. The
matrix-only rank computation feeds an actual finite trace table; the
ordinary ordinals enter only the proof of the rank-map semantics. -/
set_option autoImplicit false
namespace OrdinalAnalysis.OrdinaryBH.TraceIndexed
universe u
open Capability.Operator

abbrev Tag (k l : Nat) := Fin k ⊕ Fin l

variable {k l : Nat}

def tagBefore (d : Fin k → Fin l → Ordering) : Tag k l → Tag k l → Bool
  | .inl i,.inl j=>decide (i<j)
  | .inl i,.inr j=>d i j == .lt
  | .inr j,.inl i=>d i j == .gt
  | .inr i,.inr j=>decide (i<j)

/-- All left positions and just those right positions not identified
with a left position. All tests inspect the finite supplied matrix. -/
def representativeBit (d : Fin k→Fin l→Ordering) : Tag k l→Bool
  | .inl _=>true
  | .inr j=>!(List.finRange k).any (fun i=>d i j == .eq)

def representatives (d : Fin k → Fin l → Ordering) : Finset (Tag k l) :=
  Finset.univ.filter (fun t=>representativeBit d t=true)

theorem representativeLeft (d : Fin k→Fin l→Ordering) (i : Fin k) : .inl i∈representatives d :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩

theorem representativeRight (d : Fin k→Fin l→Ordering) (j : Fin l) :
    .inr j∈representatives d ↔ ∀ i,d i j≠.eq := by
  constructor
  · intro h i he
    have hm := (Finset.mem_filter.mp h).2
    change (!(List.finRange k).any (fun i=>d i j == Ordering.eq))=true at hm
    have hAny : (List.finRange k).any (fun i=>d i j == Ordering.eq)=true :=
      List.any_eq_true.mpr ⟨i,List.mem_finRange _,by simp [he]⟩
    rw [hAny] at hm
    contradiction
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change (!(List.finRange k).any (fun i=>d i j == Ordering.eq))=true
    cases hAny : (List.finRange k).any (fun i=>d i j == Ordering.eq)
    · rfl
    · obtain ⟨i,_,hi⟩:=List.any_eq_true.mp hAny
      exact False.elim (h i (beq_iff_eq.mp hi))

def lowerTags (d : Fin k → Fin l → Ordering) (t : Tag k l) : Finset (Tag k l) :=
  (representatives d).filter (fun a=>tagBefore d a t)

def tagRank (d : Fin k → Fin l → Ordering) (t : Tag k l) : Nat := (lowerTags d t).card

def tagValue (v : Fin k→OrdVal.{u}) (w : Fin l→OrdVal.{u}) : Tag k l→OrdVal.{u}
  | .inl i=>v i
  | .inr j=>w j

theorem diagram_eq_iff (v : Fin k→OrdVal.{u}) (w : Fin l→OrdVal.{u}) (i : Fin k) (j : Fin l) :
    ordinalDiagram v w i j=.eq ↔ v i=w j := by
  classical
  unfold ordinalDiagram
  rcases lt_trichotomy (v i) (w j) with h|h|h
  · simp [h,ne_of_lt h]
  · simp [h]
  · simp [h,not_lt_of_gt h,ne_of_gt h]

theorem tagBeforeExact (v : Fin k→OrdVal.{u}) (w : Fin l→OrdVal.{u}) (hv : StrictMono v) (hw : StrictMono w)
    (a b : Tag k l) : tagBefore (ordinalDiagram v w) a b=true ↔ tagValue v w a<tagValue v w b := by
  classical
  cases a <;> cases b <;> simp only [tagBefore,tagValue]
  · rw [decide_eq_true_eq]; exact hv.lt_iff_lt.symm
  · rename_i i j
    rcases lt_trichotomy (v i) (w j) with h|h|h
    · simp [ordinalDiagram,h]
    · simp [ordinalDiagram,h]
    · simp [ordinalDiagram,h,not_lt_of_gt h]
  · rename_i j i
    rcases lt_trichotomy (v i) (w j) with h|h|h
    · simp [ordinalDiagram,h,not_lt_of_gt h]
    · simp [ordinalDiagram,h]
    · simp [ordinalDiagram,h,not_lt_of_gt h]
  · rw [decide_eq_true_eq]; exact hw.lt_iff_lt.symm

/-- Every tag (even an overlap) has a selected representative of exactly
the same value. -/
theorem representativeExists (v : Fin k→OrdVal.{u}) (w : Fin l→OrdVal.{u}) (a : Tag k l) :
    ∃ b∈representatives (ordinalDiagram v w),tagValue v w b=tagValue v w a := by
  classical
  cases a with
  | inl i=>exact ⟨.inl i,representativeLeft _ _,rfl⟩
  | inr j=>
    by_cases h : ∃ i,v i=w j
    · obtain ⟨i,hi⟩:=h
      exact ⟨.inl i,representativeLeft _ _,hi⟩
    · refine ⟨.inr j,?_,rfl⟩
      apply (representativeRight _ _).mpr
      intro i hi
      exact h ⟨i,(diagram_eq_iff v w i j).mp hi⟩

/-- Selected representatives have distinct values. -/
theorem representativeInj (v : Fin k→OrdVal.{u}) (w : Fin l→OrdVal.{u}) (hv : StrictMono v) (hw : StrictMono w)
    {a b : Tag k l} (ha : a∈representatives (ordinalDiagram v w)) (hb : b∈representatives (ordinalDiagram v w))
    (eq : tagValue v w a=tagValue v w b) : a=b := by
  classical
  cases a <;> cases b
  · exact congrArg Sum.inl (hv.injective eq)
  · rename_i i j
    have : ¬v i=w j := by
      intro he
      exact (representativeRight _ _).mp hb i ((diagram_eq_iff v w i j).mpr he)
    exact False.elim (this eq)
  · rename_i j i
    have : ¬v i=w j := by
      intro he
      exact (representativeRight _ _).mp ha i ((diagram_eq_iff v w i j).mpr he)
    exact False.elim (this eq.symm)
  · exact congrArg Sum.inr (hw.injective eq)

variable (v : Fin k→OrdVal.{u}) (w : Fin l→OrdVal.{u}) (hv : StrictMono v) (hw : StrictMono w)
local notation "d" => ordinalDiagram v w
local notation "R" => representatives d
local notation "val" => tagValue v w
local notation "rank" => tagRank d

include hv hw in
theorem lowerTagsMem (a b : Tag k l) : b∈lowerTags d a ↔ b∈R ∧ val b<val a := by
  rw [lowerTags,Finset.mem_filter]
  exact and_congr_right (fun _=>tagBeforeExact v w hv hw b a)

include hv hw in
theorem rankEq (a b : Tag k l) (h : val a=val b) : rank a=rank b := by
  apply congrArg Finset.card
  ext x
  rw [lowerTagsMem v w hv hw,lowerTagsMem v w hv hw,h]

include hv hw in
theorem rankLt (a b : Tag k l) (h : val a<val b) : rank a<rank b := by
  apply Finset.card_lt_card
  have sub : lowerTags d a ⊆ lowerTags d b := by
    intro x hx
    obtain ⟨hr,hl⟩:=(lowerTagsMem v w hv hw a x).mp hx
    exact (lowerTagsMem v w hv hw b x).mpr ⟨hr,hl.trans h⟩
  apply (Finset.ssubset_iff_of_subset sub).mpr
  obtain ⟨q,hq,e⟩:=representativeExists v w a
  exact ⟨q,(lowerTagsMem v w hv hw b q).mpr ⟨hq,e.symm ▸ h⟩,
    fun hq'=>lt_irrefl _ (e ▸ (lowerTagsMem v w hv hw a q).mp hq' |>.2)⟩

include hv hw in
theorem rankBound (a : Tag k l) : rank a<(Finset.card R) := by
  apply Finset.card_lt_card
  have sub : lowerTags d a ⊆ R := fun x hx=>(lowerTagsMem v w hv hw a x).mp hx |>.1
  apply (Finset.ssubset_iff_of_subset sub).mpr
  obtain ⟨q,hq,e⟩:=representativeExists v w a
  exact ⟨q,hq,fun hq'=>lt_irrefl _ (e ▸ (lowerTagsMem v w hv hw a q).mp hq' |>.2)⟩

include hv hw in
theorem rankLtIff (a b : Tag k l) : rank a<rank b ↔ val a<val b := by
  constructor
  · intro h
    rcases lt_trichotomy (val a) (val b) with l|e|l
    · exact l
    · exact False.elim (Nat.lt_irrefl _ (rankEq v w hv hw a b e ▸ h))
    · exact False.elim (Nat.lt_irrefl _ (Nat.lt_trans h (rankLt v w hv hw b a l)))
  · exact rankLt v w hv hw a b

include hv hw in
theorem rankInjective : Function.Injective (fun x : R=> (⟨rank x.val,rankBound v w hv hw x.val⟩ : Fin (Finset.card R))) := by
  intro a b h
  have eq : rank a.val=rank b.val := congrArg Fin.val h
  apply Subtype.ext
  apply representativeInj v w hv hw a.property b.property
  rcases lt_trichotomy (val a.val) (val b.val) with l|e|l
  · exact False.elim (Nat.lt_irrefl _ (eq ▸ rankLt v w hv hw a.val b.val l))
  · exact e
  · exact False.elim (Nat.lt_irrefl _ (eq ▸ rankLt v w hv hw b.val a.val l))

/-- The exact finite amalgamation: every computed rank names the actual
selected value, via a strictly increasing tuple of length the number of
representatives. -/
theorem amalgamation : ∃ z : Fin (Finset.card R)→OrdVal.{u}, StrictMono z ∧
    ∀ a : Tag k l,z ⟨rank a,rankBound v w hv hw a⟩=val a := by
  classical
  let f (x : R) : Fin (Finset.card R) := ⟨rank x.val,rankBound v w hv hw x.val⟩
  let E : R ≃ Fin (Finset.card R) := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rankInjective v w hv hw,by simp⟩)
  let z : Fin (Finset.card R)→OrdVal.{u} := fun i=>val (E.symm i).val
  have hz : StrictMono z := by
    intro i j hij
    apply (rankLtIff v w hv hw _ _).mp
    have e (i : Fin (Finset.card R)) : rank (E.symm i).val=i.val := congrArg Fin.val (E.apply_symm_apply i)
    rw [e,e]
    exact hij
  refine ⟨z,hz,?_⟩
  intro a
  obtain ⟨b,hb,eq⟩ := representativeExists v w a
  have e : E ⟨b,hb⟩=⟨rank a,rankBound v w hv hw a⟩ := Fin.ext (rankEq v w hv hw b a eq)
  change val (E.symm _).val=val a
  rw [←e,E.symm_apply_apply]
  exact eq

section FiniteOracle
variable {F : OrderFunctor.{u+1}} {S : FiniteSupport F} {L : Alphabet S}

def finiteTupleEmbed {m n : Nat} (p : Fin m→Fin n) (hp : StrictMono p) :
    RelationalEmbedding (finiteInput.{u} m) (finiteInput.{u} n) where
  embed i:=⟨p i.down⟩
  injective _ _ h:=ULift.ext (hp.injective (congrArg ULift.down h))
  exact _ _:=hp.lt_iff_lt

/-- A finite table decides the comparison of two coded full traces
relabeled into one finite order. Inputs are numerical labels, finite
order size and numerical argument vectors; no ordinal object is passed. -/
structure FiniteDecision (L : Alphabet S) where
  admittedCheck : Nat→Bool
  admittedExact : ∀ r, admittedCheck r=true ↔ L.signature.admitted r
  beforeAt : (r s n : Nat) → (Fin (L.signature.arity r)→Nat) → (Fin (L.signature.arity s)→Nat) → Bool
  beforeExact : ∀ r s n (hr : L.signature.admitted r) (hs : L.signature.admitted s)
    (p : Fin (L.signature.arity r)→Fin n) (q : Fin (L.signature.arity s)→Fin n) (hp : StrictMono p) (hq : StrictMono q),
      beforeAt r s n (fun i=>(p i).val) (fun j=>(q j).val)=true ↔
      (F.obj (finiteInput.{u} n)).lt ((F.map (finiteTupleEmbed p hp)).embed (L.decode r hr).val)
        ((F.map (finiteTupleEmbed q hq)).embed (L.decode s hs).val)

/-- Compute the actual finite amalgamation directly from the cross matrix,
then ask the supplied finite trace table. Exactness uses functoriality
and the explicitly reconstructed increasing tuple, not a new oracle. -/
def FiniteDecision.pairDecision (Q : FiniteDecision L) : PairDecision L where
  admittedCheck:=Q.admittedCheck
  admittedExact:=Q.admittedExact
  labelBefore r s matrix:=Q.beforeAt r s (representatives matrix).card (fun i=>tagRank matrix (.inl i)) (fun j=>tagRank matrix (.inr j))
  labelExact := by
    intro r s hr hs v w hv hw
    let matrix:=ordinalDiagram v w
    let n:=(representatives matrix).card
    let p (i : Fin (L.signature.arity r)) : Fin n:=⟨tagRank matrix (.inl i),rankBound v w hv hw (.inl i)⟩
    let q (j : Fin (L.signature.arity s)) : Fin n:=⟨tagRank matrix (.inr j),rankBound v w hv hw (.inr j)⟩
    have hp : StrictMono p := fun i j h=>rankLt v w hv hw (.inl i) (.inl j) (hv h)
    have hq : StrictMono q := fun i j h=>rankLt v w hv hw (.inr i) (.inr j) (hw h)
    obtain ⟨z,hz,hzr⟩:=amalgamation v w hv hw
    have ep : RelationalEmbedding.comp (finiteTupleEmbed p hp) (tupleEmbed z hz)=tupleEmbed v hv :=
      RelationalEmbedding.extensional (fun i=>hzr (.inl i.down))
    have eq : RelationalEmbedding.comp (finiteTupleEmbed q hq) (tupleEmbed z hz)=tupleEmbed w hw :=
      RelationalEmbedding.extensional (fun j=>hzr (.inr j.down))
    change Q.beforeAt r s n (fun i=>(p i).val) (fun j=>(q j).val)=true ↔ _
    rw [Q.beforeExact r s n hr hs p q hp hq,←(F.map (tupleEmbed z hz)).exact,
      ←F.composition,←F.composition,ep,eq]

def FiniteDecision.syntaxDecisionOps (Q : FiniteDecision L)
    (C : MinimalCollapse S omegaOneOrder.{u}) : DecisionOps (hostOrder L C) :=
  decisionOps Q.pairDecision C

end FiniteOracle

end OrdinalAnalysis.OrdinaryBH.TraceIndexed

#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.amalgamation
#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.FiniteDecision.pairDecision
#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.FiniteDecision.syntaxDecisionOps
