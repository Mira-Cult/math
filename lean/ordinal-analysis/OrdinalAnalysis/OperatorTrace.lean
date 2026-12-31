import OrdinalAnalysis.OperatorClosure
import Std

/-! Canonical finite trace decomposition for finite-support functors:
each value has a full-support term on one finite order. -/
set_option autoImplicit false
namespace OrdinalAnalysis
universe u

namespace RelationalOrder
attribute [local instance] Classical.propDecidable

/-- Finite support enumeration, sorted strictly and duplicates removed. -/
noncomputable def insertPoint (A : RelationalOrder.{u}) (a : A.Carrier) :
    List A.Carrier → List A.Carrier
  | [] => [a]
  | b::bs =>
    if a=b then b::bs else if A.lt a b then a::b::bs else b::insertPoint A a bs

theorem mem_insertPoint (A : RelationalOrder.{u}) (a x : A.Carrier)
    (xs : List A.Carrier) :
    x ∈ insertPoint A a xs ↔ x=a ∨ x∈xs := by
  classical
  induction xs with
  | nil => simp [insertPoint]
  | cons b bs ih =>
    by_cases e : a=b
    · subst b
      simp [insertPoint]
    · by_cases l : A.lt a b
      · simp [insertPoint,e,l]
      · simp [insertPoint,e,l,ih,or_left_comm]

theorem insertPoint_sorted (A : RelationalOrder.{u}) (a : A.Carrier)
    {xs : List A.Carrier} (h : xs.Pairwise A.lt) :
    (insertPoint A a xs).Pairwise A.lt := by
  classical
  induction xs with
  | nil => simp [insertPoint]
  | cons b bs ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp h
    by_cases e : a=b
    · simp [insertPoint,e,h]
    · by_cases l : A.lt a b
      · simp only [insertPoint,e,l,ite_false,ite_true]
        refine List.pairwise_cons.mpr ⟨?_,h⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact l
        · exact A.trans _ _ _ l (h₁ c hc)
      · simp only [insertPoint,e,l,ite_false]
        refine List.pairwise_cons.mpr ⟨?_,ih h₂⟩
        intro c hc
        rcases (mem_insertPoint A a c bs).mp hc with rfl | hc
        · rcases A.total c b with h|h|h
          · exact False.elim (e h)
          · exact False.elim (l h)
          · exact h
        · exact h₁ c hc

noncomputable def supportSort (A : RelationalOrder.{u}) : List A.Carrier → List A.Carrier
  | [] => []
  | a::xs => insertPoint A a (supportSort A xs)

theorem supportSort_mem (A : RelationalOrder.{u}) (xs : List A.Carrier) (a : A.Carrier) :
    a ∈ supportSort A xs ↔ a ∈ xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [supportSort,mem_insertPoint,ih,List.mem_cons]

theorem supportSort_sorted (A : RelationalOrder.{u}) (xs : List A.Carrier) :
    (supportSort A xs).Pairwise A.lt := by
  induction xs with
  | nil => exact .nil
  | cons b xs ih => exact insertPoint_sorted A b ih

/-- Two strictly sorted lists representing the same finite set are equal. -/
theorem sorted_unique (A : RelationalOrder.{u}) (xs ys : List A.Carrier)
    (hx : xs.Pairwise A.lt) (hy : ys.Pairwise A.lt)
    (h : ∀ a, a ∈ xs ↔ a ∈ ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => exact False.elim (List.not_mem_nil ((h b).mpr (by simp)))
  | cons a xs ih =>
    cases ys with
    | nil => exact False.elim (List.not_mem_nil ((h a).mp (by simp)))
    | cons b ys =>
      obtain ⟨hx₁,hx₂⟩ := List.pairwise_cons.mp hx
      obtain ⟨hy₁,hy₂⟩ := List.pairwise_cons.mp hy
      have ea : a=b := by
        rcases (h a).mp (by simp) |> List.mem_cons.mp with e|ha
        · exact e
        · rcases (h b).mpr (by simp) |> List.mem_cons.mp with e|hb
          · exact e.symm
          · exact False.elim (A.irrefl _ (A.trans _ _ _ (hx₁ b hb) (hy₁ a ha)))
      subst b
      congr
      apply ih ys hx₂ hy₂
      intro c
      constructor
      · intro hc
        rcases List.mem_cons.mp ((h c).mp (List.mem_cons_of_mem _ hc)) with e|hh
        · subst c
          exact False.elim (A.irrefl _ (hx₁ _ hc))
        · exact hh
      · intro hc
        rcases List.mem_cons.mp ((h c).mpr (List.mem_cons_of_mem _ hc)) with e|hh
        · subst c
          exact False.elim (A.irrefl _ (hy₁ _ hc))
        · exact hh

def sortedEmbed (A : RelationalOrder.{u}) (xs : List A.Carrier)
    (h : xs.Pairwise A.lt) : RelationalEmbedding (finite xs.length) A where
  embed i := xs[i.down.val]'i.down.isLt
  injective := by
    intro a b hab
    have hh : ∀ {x y : A.Carrier}, A.lt x y → x ≠ y := by
      intro x y h e
      subst y
      exact A.irrefl _ h
    have pair : xs.Nodup := h.imp hh
    exact ULift.ext (Fin.ext (pair.eq_of_getElem_eq a.down.isLt b.down.isLt hab))
  exact := by
    intro a b
    constructor
    · intro lt
      change a.down.val < b.down.val
      rcases Nat.lt_trichotomy a.down.val b.down.val with l|e|l
      · exact l
      · have he : a=b := ULift.ext (Fin.ext e)
        subst b
        exact False.elim (A.irrefl _ lt)
      · have h' := h.rel_getElem_of_lt b.down.isLt a.down.isLt l
        exact False.elim (A.irrefl _ (A.trans _ _ _ lt h'))
    · intro l
      exact h.rel_getElem_of_lt a.down.isLt b.down.isLt l

theorem sortedEmbed_range (A : RelationalOrder.{u}) (xs : List A.Carrier)
    (h : xs.Pairwise A.lt) (b : A.Carrier) :
    (∃ i, (sortedEmbed A xs h).embed i = b) ↔ b ∈ xs := by
  constructor
  · rintro ⟨i,rfl⟩
    exact List.getElem_mem _
  · intro hb
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hb
    exact ⟨⟨⟨i,hi⟩⟩,e⟩

end RelationalOrder

namespace Capability.Operator

/-- A full-support finite trace and its actual embedding into the input
order, rather than an existentially supplied calibration identifier. -/
structure TraceDecomposition {F : OrderFunctor.{u}} (hF : FiniteSupport F)
    (A : RelationalOrder.{u}) (x : (F.obj A).Carrier) where
  n : Nat
  emb : RelationalEmbedding (RelationalOrder.finite n) A
  label : (F.obj (RelationalOrder.finite n)).Carrier
  full : ∀ i, i ∈ hF.support (RelationalOrder.finite n) label
  equation : (F.map emb).embed label = x

/-- Existence follows from sorting the actual support and the image law. -/
noncomputable def traceDecomposition {F : OrderFunctor.{u}} (hF : FiniteSupport F)
    (A : RelationalOrder.{u}) (x : (F.obj A).Carrier) :
    TraceDecomposition hF A x := by
  let xs := A.supportSort (hF.support A x)
  let h := A.supportSort_sorted (hF.support A x)
  let emb := A.sortedEmbed xs h
  have pre : ∃ y, (F.map emb).embed y = x :=
    (hF.range emb x).mpr (fun a ha => (A.sortedEmbed_range xs h a).mpr
      ((A.supportSort_mem _ a).mpr ha))
  let y := Classical.choose pre
  have hy := Classical.choose_spec pre
  refine ⟨xs.length,emb,y,?_,hy⟩
  intro i
  have hm : emb.embed i ∈ hF.support A x := (A.supportSort_mem _ _).mp
    ((A.sortedEmbed_range xs h _).mp ⟨i,rfl⟩)
  rw [← hy] at hm
  obtain ⟨j,hj,eq⟩ := (hF.natural emb y _).mp hm
  rw [← emb.injective _ _ eq]
  exact hj


def TraceDecomposition.trace {F : OrderFunctor.{u}} {hF : FiniteSupport F}
    {A : RelationalOrder.{u}} {x : (F.obj A).Carrier}
    (d : TraceDecomposition hF A x) : OperatorSupportTerm RelationalOrder.finite F :=
  ⟨d.n,d.label⟩

theorem TraceDecomposition.support_range {F : OrderFunctor.{u}} {hF : FiniteSupport F}
    {A : RelationalOrder.{u}} {x : (F.obj A).Carrier}
    (d : TraceDecomposition hF A x) (a : A.Carrier) :
    a ∈ hF.support A x ↔ ∃ i, d.emb.embed i = a := by
  constructor
  · intro h
    have hm : a ∈ hF.support A ((F.map d.emb).embed d.label) := by
      simpa only [d.equation] using h
    obtain ⟨i,_,e⟩ := (hF.natural d.emb d.label a).mp hm
    exact ⟨i,e⟩
  · rintro ⟨i,rfl⟩
    have hm := (hF.natural d.emb d.label _).mpr ⟨i,d.full i,rfl⟩
    simpa only [d.equation] using hm

/-- Increasing enumerations of the support are uniquely determined. -/
theorem TraceDecomposition.enumeration_eq {F : OrderFunctor.{u}} {hF : FiniteSupport F}
    {A : RelationalOrder.{u}} {x : (F.obj A).Carrier}
    (d e : TraceDecomposition hF A x) :
    List.ofFn (fun i : Fin d.n => d.emb.embed ⟨i⟩) =
    List.ofFn (fun i : Fin e.n => e.emb.embed ⟨i⟩) := by
  have sorted (z : TraceDecomposition hF A x) :
      (List.ofFn (fun i : Fin z.n => z.emb.embed ⟨i⟩)).Pairwise A.lt := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj h
    simp only [List.getElem_ofFn]
    exact (z.emb.exact _ _).mpr h
  apply A.sorted_unique _ _ (sorted d) (sorted e)
  intro a
  rw [List.mem_ofFn,List.mem_ofFn]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ := (e.support_range a).mp
      ((d.support_range a).mpr ⟨⟨i⟩,hi⟩)
    exact ⟨j.down,hj⟩
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ := (d.support_range a).mp
      ((e.support_range a).mpr ⟨⟨i⟩,hi⟩)
    exact ⟨j.down,hj⟩

/-- The trace label in the finite support is independent of all choices. -/
theorem TraceDecomposition.trace_unique {F : OrderFunctor.{u}} {hF : FiniteSupport F}
    {A : RelationalOrder.{u}} {x : (F.obj A).Carrier}
    (d e : TraceDecomposition hF A x) : d.trace = e.trace := by
  have hs := d.enumeration_eq e
  rcases d with ⟨n,di,dl,df,de⟩
  rcases e with ⟨m,ei,el,ef,ee⟩
  change List.ofFn (fun i : Fin n => di.embed ⟨i⟩) =
    List.ofFn (fun i : Fin m => ei.embed ⟨i⟩) at hs
  have hnm : n=m := by simpa using congrArg List.length hs
  subst m
  have he : di=ei := by
    apply RelationalEmbedding.extensional
    intro i
    have h := congrArg (fun l : List A.Carrier => l[i.down.val]?) hs
    have h' : i.down.val < n := i.down.isLt
    simp [h'] at h
    exact h
  subst ei
  have hl := (F.map di).injective dl el (de.trans ee.symm)
  subst el
  rfl

noncomputable def traceLabel {F : OrderFunctor.{u}} (hF : FiniteSupport F)
    (A : RelationalOrder.{u}) (x : (F.obj A).Carrier) :
    OperatorSupportTerm RelationalOrder.finite F :=
  (traceDecomposition hF A x).trace

/-- Changing the external order only changes the support embedding,
not the canonical full-support trace label. -/
theorem traceLabel_map {F : OrderFunctor.{u}} (hF : FiniteSupport F)
    {A B : RelationalOrder.{u}} (f : RelationalEmbedding A B)
    (x : (F.obj A).Carrier) :
    traceLabel hF B ((F.map f).embed x) = traceLabel hF A x := by
  let d := traceDecomposition hF A x
  let e : TraceDecomposition hF B ((F.map f).embed x) :=
    ⟨d.n,RelationalEmbedding.comp d.emb f,d.label,d.full,
      by rw [F.composition,d.equation]⟩
  exact (traceDecomposition hF B _).trace_unique e

/-- Transforming the operator transforms the canonical finite trace,
with full support preserved by the point-duplication theorem. -/
theorem traceLabel_transform {F G : OrderFunctor.{u}}
    (hF : FiniteSupport F) (hG : FiniteSupport G)
    (e : FunctorEmbedding F G) (A : RelationalOrder.{u})
    (x : (F.obj A).Carrier) :
    traceLabel hG A ((e.component A).embed x) =
      OperatorSupportTerm.transport e (traceLabel hF A x) := by
  let d := traceDecomposition hF A x
  let q : TraceDecomposition hG A ((e.component A).embed x) :=
    ⟨d.n,d.emb,(e.component _).embed d.label,
      fun i => (e.support_exact hF hG _ _ _).mpr (d.full i),
      by rw [← e.natural,d.equation]⟩
  exact (traceDecomposition hG A _).trace_unique q


def PredilatorHigherSupport.restrict {P : HigherOperator.{u}}
    (h : HigherFiniteSupport P RelationalOrder.finite (fun _ => True)) : PredilatorHigherSupport P where
  support := fun _ => h.support trivial
  natural := fun _ _ => h.natural trivial trivial
  range := fun _ _ => h.range trivial trivial

/-- The higher support of U(P)(D) consists of its outer canonical trace
and the higher supports of its finitely many argument positions. The
input D is required to be a predilator (finite support), as in the
ptyx category, rather than an arbitrary unsupported order functor. -/
noncomputable def composeInputSupport {P : HigherOperator.{u}}
    (hP : PredilatorHigherSupport P)
    {D : OrderFunctor.{u}} (hD : FiniteSupport D) (A : RelationalOrder.{u})
    (x : ((P.composeInput.obj D).obj A).Carrier) :
    List (OperatorSupportTerm RelationalOrder.finite D) :=
  traceLabel hD ((P.obj D).obj A) x ::
    (hD.support ((P.obj D).obj A) x).flatMap (hP.support hD A)

theorem composeInputSupport_natural {P : HigherOperator.{u}}
    (hP : PredilatorHigherSupport P)
    {D E : OrderFunctor.{u}} (hD : FiniteSupport D) (hE : FiniteSupport E)
    (e : FunctorEmbedding D E) (A : RelationalOrder.{u})
    (x : ((P.composeInput.obj D).obj A).Carrier)
    (t : OperatorSupportTerm RelationalOrder.finite E) :
    t ∈ composeInputSupport hP hE A (((P.composeInput.map e).component A).embed x) ↔
      ∃ s, s ∈ composeInputSupport hP hD A x ∧ OperatorSupportTerm.transport e s = t := by
  let X := (P.obj D).obj A
  let Y := (P.obj E).obj A
  let emb := (P.map e).component A
  change (D.obj X).Carrier at x
  let z := (e.component X).embed x
  have eqa : traceLabel hE Y ((E.map emb).embed z) =
      OperatorSupportTerm.transport e (traceLabel hD X x) := by
    rw [traceLabel_map,traceLabel_transform]
  have eqb (b : Y.Carrier) :
      b ∈ hE.support Y ((E.map emb).embed z) ↔
      ∃ a, a ∈ hD.support X x ∧ emb.embed a = b := by
    rw [hE.natural]
    constructor
    · rintro ⟨a,ha,e'⟩
      exact ⟨a,(e.support_exact hD hE X x a).mp ha,e'⟩
    · rintro ⟨a,ha,e'⟩
      exact ⟨a,(e.support_exact hD hE X x a).mpr ha,e'⟩
  change t ∈ traceLabel hE Y ((E.map emb).embed z) ::
    (hE.support Y ((E.map emb).embed z)).flatMap (hP.support hE A) ↔ _
  rw [eqa]
  simp only [composeInputSupport,List.mem_cons,List.mem_flatMap]
  constructor
  · rintro (rfl|⟨b,hb,ht⟩)
    · exact ⟨_,Or.inl rfl,rfl⟩
    · obtain ⟨a,ha,rfl⟩ := (eqb b).mp hb
      obtain ⟨s,hs,eq⟩ := (hP.natural hD hE e A a t).mp ht
      exact ⟨s,Or.inr ⟨a,ha,hs⟩,eq⟩
  · rintro ⟨s,(rfl|⟨a,ha,hs⟩),eq⟩
    · exact Or.inl eq.symm
    · exact Or.inr ⟨emb.embed a,(eqb _).mpr ⟨a,ha,rfl⟩,
        (hP.natural hD hE e A a t).mpr ⟨s,hs,eq⟩⟩

theorem composeInputSupport_range {P : HigherOperator.{u}}
    (hP : PredilatorHigherSupport P)
    {D E : OrderFunctor.{u}} (hD : FiniteSupport D) (hE : FiniteSupport E)
    (e : FunctorEmbedding D E) (A : RelationalOrder.{u})
    (y : ((P.composeInput.obj E).obj A).Carrier) :
    (∃ x, ((P.composeInput.map e).component A).embed x = y) ↔
      ∀ t, t ∈ composeInputSupport hP hE A y → ∃ s, OperatorSupportTerm.transport e s = t := by
  constructor
  · rintro ⟨x,rfl⟩ t ht
    obtain ⟨s,_,eq⟩ := (composeInputSupport_natural hP hD hE e A x t).mp ht
    exact ⟨s,eq⟩
  · intro h
    let X := (P.obj D).obj A
    let Y := (P.obj E).obj A
    let emb := (P.map e).component A
    change (E.obj Y).Carrier at y
    let d := traceDecomposition hE Y y
    have outer : ∃ l, (e.component (RelationalOrder.finite d.n)).embed l = d.label := by
      obtain ⟨⟨n,l⟩,eq⟩ := h (traceLabel hE Y y) (List.mem_cons_self ..)
      change (⟨n,(e.component (RelationalOrder.finite n)).embed l⟩ :
        OperatorSupportTerm RelationalOrder.finite E) = ⟨d.n,d.label⟩ at eq
      have H : n=d.n := congrArg Sigma.fst eq
      subst n
      exact ⟨l,eq_of_heq (Sigma.mk.inj eq).2⟩
    have pre (i : (RelationalOrder.finite d.n).Carrier) :
        ∃ a, emb.embed a = d.emb.embed i := by
      apply (hP.range hD hE e A (d.emb.embed i)).mpr
      intro t ht
      exact h t (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨d.emb.embed i,(d.support_range _).mpr ⟨i,rfl⟩,ht⟩))
    let k : RelationalEmbedding (RelationalOrder.finite d.n) X :=
      { embed := fun i => Classical.choose (pre i)
        injective := by
          intro i j h'
          apply d.emb.injective
          rw [← Classical.choose_spec (pre i), ← Classical.choose_spec (pre j)]
          exact congrArg emb.embed h'
        exact := by
          intro i j
          have ee : Y.lt (emb.embed (Classical.choose (pre i))) (emb.embed (Classical.choose (pre j))) =
              Y.lt (d.emb.embed i) (d.emb.embed j) :=
            congr (congrArg Y.lt (Classical.choose_spec (pre i))) (Classical.choose_spec (pre j))
          exact (emb.exact _ _).symm.trans ((Iff.of_eq ee).trans (d.emb.exact i j)) }
    have kh : RelationalEmbedding.comp k emb = d.emb :=
      RelationalEmbedding.extensional (fun i => Classical.choose_spec (pre i))
    obtain ⟨l,hl⟩ := outer
    refine ⟨(D.map k).embed l,?_⟩
    change (E.map emb).embed ((e.component X).embed ((D.map k).embed l)) = y
    rw [e.natural,hl,← E.composition,kh,d.equation]

end Capability.Operator
end OrdinalAnalysis

#print axioms OrdinalAnalysis.RelationalOrder.sorted_unique
#print axioms OrdinalAnalysis.Capability.Operator.traceDecomposition

#print axioms OrdinalAnalysis.Capability.Operator.TraceDecomposition.trace_unique
#print axioms OrdinalAnalysis.Capability.Operator.traceLabel_map
#print axioms OrdinalAnalysis.Capability.Operator.traceLabel_transform

#print axioms OrdinalAnalysis.Capability.Operator.composeInputSupport_natural
#print axioms OrdinalAnalysis.Capability.Operator.composeInputSupport_range
