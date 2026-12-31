import OrdinalAnalysis.OperatorTrace

/-!
Second-type finite-support calculus on predilators.
The support interface is restricted to functors equipped with their actual
finite support, not all functors on linear orders. This is the domain
on which the usual finite trace decomposition is available.
-/
set_option autoImplicit false
namespace OrdinalAnalysis
universe u
open Capability.Operator

namespace HigherOperator

def inputIdentity : HigherOperator.{u} where
  obj D := D
  map e := e
  identity _ _ _ := rfl
  composition _ _ _ _ := rfl

def constant (F : OrderFunctor.{u}) : HigherOperator.{u} where
  obj _ := F
  map _ := FunctorEmbedding.id F
  identity _ _ _ := rfl
  composition _ _ _ _ := rfl

def indexedSum (I : RelationalOrder.{u}) (P : I.Carrier → HigherOperator.{u}) :
    HigherOperator.{u} where
  obj D := OrderFunctor.indexedSum I (fun i => (P i).obj D)
  map e :=
    { component := fun A => RelationalOrder.indexedMap (fun i => ((P i).map e).component A)
      natural := by
        rintro A B f ⟨i,x⟩
        change @PSigma.mk I.Carrier (fun j => (((P j).obj _).obj B).Carrier) i
          ((((P i).map e).component B).embed ((((P i).obj _).map f).embed x)) =
          PSigma.mk i ((((P i).obj _).map f).embed ((((P i).map e).component A).embed x))
        rw [((P i).map e).natural f] }
  identity := by
    rintro F A ⟨i,x⟩
    change @PSigma.mk I.Carrier (fun j => (((P j).obj F).obj A).Carrier) i
      ((((P i).map (FunctorEmbedding.id F)).component A).embed x) = PSigma.mk i x
    rw [(P i).identity]
  composition := by
    intro F G H f g A x
    rcases x with ⟨i,x⟩
    change @PSigma.mk I.Carrier (fun j => (((P j).obj H).obj A).Carrier) i
      ((((P i).map (FunctorEmbedding.comp f g)).component A).embed x) =
        PSigma.mk i ((((P i).map g).component A).embed ((((P i).map f).component A).embed x))
    rw [(P i).composition]

def binarySum (P Q : HigherOperator.{u}) : HigherOperator.{u} :=
  indexedSum RelationalOrder.two (fun i => if i.down then Q else P)

def orbit {S : Type u} (s : S) (f : S → S) (p : S → HigherOperator.{u}) :
    HigherOperator.{u} :=
  indexedSum RelationalOrder.natural (fun i =>
    (p (OrderFunctor.orbitAt s f i.down)).binarySum
      (constant (OrderFunctor.constant RelationalOrder.singleton)))

end HigherOperator

namespace Capability.Operator

def PredilatorHigherSupport.constant (F : OrderFunctor.{u}) :
    PredilatorHigherSupport (HigherOperator.constant F) where
  support _ _ _ := []
  natural := by intros; simp
  range := by
    intro D E hD hE e A y
    exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),fun _ => ⟨y,rfl⟩⟩

noncomputable def PredilatorHigherSupport.inputIdentity :
    PredilatorHigherSupport (HigherOperator.inputIdentity.{u}) where
  support hD A x := [traceLabel hD A x]
  natural := by
    intro D E hD hE e A x t
    change (D.obj A).Carrier at x
    change t ∈ [traceLabel hE A ((e.component A).embed x)] ↔ _
    rw [traceLabel_transform]
    simp only [List.mem_singleton]
    constructor
    · intro h
      exact ⟨_,rfl,h.symm⟩
    · rintro ⟨_,rfl,e⟩
      exact e.symm
  range := by
    intro D E hD hE e A y
    change (∃ x, (e.component A).embed x = y) ↔
      ∀ t, t ∈ [traceLabel hE A y] → _
    constructor
    · rintro ⟨x,rfl⟩ t ht
      have eq := List.mem_singleton.mp ht
      exact ⟨traceLabel hD A x,(traceLabel_transform hD hE e A x).symm.trans eq.symm⟩
    · intro h
      let d := traceDecomposition hE A y
      obtain ⟨⟨n,l⟩,eq⟩ := h (traceLabel hE A y) (List.mem_singleton.mpr rfl)
      change (⟨n,(e.component (RelationalOrder.finite n)).embed l⟩ :
        OperatorSupportTerm RelationalOrder.finite E) = ⟨d.n,d.label⟩ at eq
      have en : n=d.n := congrArg Sigma.fst eq
      subst n
      have el := eq_of_heq (Sigma.mk.inj eq).2
      refine ⟨(D.map d.emb).embed l,?_⟩
      rw [e.natural,el,d.equation]

def PredilatorHigherSupport.indexedSum {I : RelationalOrder.{u}}
    {P : I.Carrier → HigherOperator.{u}} (h : ∀ i, PredilatorHigherSupport (P i)) :
    PredilatorHigherSupport (HigherOperator.indexedSum I P) where
  support hD A x := (h x.1).support hD A x.2
  natural := by
    rintro D E hD hE e A ⟨i,x⟩ t
    exact (h i).natural hD hE e A x t
  range := by
    rintro D E hD hE e A ⟨i,y⟩
    constructor
    · rintro ⟨⟨j,x⟩,eq⟩
      have hi : j=i := congrArg PSigma.fst eq
      subst j
      have he : (((P i).map e).component A).embed x = y := eq_of_heq (PSigma.mk.inj eq).2
      exact ((h i).range hD hE e A y).mp ⟨x,he⟩
    · intro h'
      obtain ⟨x,hx⟩ := ((h i).range hD hE e A y).mpr h'
      refine ⟨⟨i,x⟩,?_⟩
      change @PSigma.mk I.Carrier (fun j => (((P j).obj E).obj A).Carrier) i
        ((((P i).map e).component A).embed x) = PSigma.mk i y
      rw [hx]

def PredilatorHigherSupport.binarySum {P Q : HigherOperator.{u}}
    (hP : PredilatorHigherSupport P) (hQ : PredilatorHigherSupport Q) :
    PredilatorHigherSupport (P.binarySum Q) :=
  PredilatorHigherSupport.indexedSum (fun i => by
    rcases i with ⟨b⟩
    cases b
    · exact hP
    · exact hQ)

def PredilatorHigherSupport.orbit {S : Type u} {s : S} {f : S → S}
    {p : S → HigherOperator.{u}} (h : ∀ x, PredilatorHigherSupport (p x)) :
    PredilatorHigherSupport (HigherOperator.orbit s f p) :=
  PredilatorHigherSupport.indexedSum (fun i =>
    (h (OrderFunctor.orbitAt s f i.down)).binarySum
      (PredilatorHigherSupport.constant (OrderFunctor.constant RelationalOrder.singleton)))

noncomputable def PredilatorHigherSupport.composeInput {P : HigherOperator.{u}}
    (h : PredilatorHigherSupport P) : PredilatorHigherSupport P.composeInput where
  support := composeInputSupport h
  natural := composeInputSupport_natural h
  range := composeInputSupport_range h

theorem HigherWellOrderPreservation.inputIdentity :
    HigherWellOrderPreservation (HigherOperator.inputIdentity.{u}) :=
  ⟨fun _ h => h⟩

theorem HigherWellOrderPreservation.constant {F : OrderFunctor.{u}}
    (h : DilatorSpec F) : HigherWellOrderPreservation (HigherOperator.constant F) :=
  ⟨fun _ _ => ⟨h⟩⟩

theorem HigherWellOrderPreservation.indexedSum {I : RelationalOrder.{u}}
    {P : I.Carrier → HigherOperator.{u}} (hI : WellFounded I.lt)
    (h : ∀ i, HigherWellOrderPreservation (P i)) :
    HigherWellOrderPreservation (HigherOperator.indexedSum I P) := by
  classical
  constructor
  intro D hD
  exact ⟨DilatorSpec.indexedSum hI (fun i => Classical.choice ((h i).preserve D hD))⟩

theorem HigherWellOrderPreservation.binarySum {P Q : HigherOperator.{u}}
    (hP : HigherWellOrderPreservation P) (hQ : HigherWellOrderPreservation Q) :
    HigherWellOrderPreservation (P.binarySum Q) :=
  HigherWellOrderPreservation.indexedSum RelationalOrder.two_wf (fun i => by
    rcases i with ⟨b⟩
    cases b
    · exact hP
    · exact hQ)

theorem HigherWellOrderPreservation.orbit {S : Type u} {s : S} {f : S → S}
    {p : S → HigherOperator.{u}} (h : ∀ x, HigherWellOrderPreservation (p x)) :
    HigherWellOrderPreservation (HigherOperator.orbit s f p) :=
  HigherWellOrderPreservation.indexedSum RelationalOrder.natural_wf
    (fun i => (h (OrderFunctor.orbitAt s f i.down)).binarySum
      (HigherWellOrderPreservation.constant (DilatorSpec.constant RelationalOrder.singleton_wf)))

end Capability.Operator
end OrdinalAnalysis

#print axioms OrdinalAnalysis.Capability.Operator.PredilatorHigherSupport.inputIdentity
#print axioms OrdinalAnalysis.Capability.Operator.PredilatorHigherSupport.orbit
#print axioms OrdinalAnalysis.Capability.Operator.HigherWellOrderPreservation.orbit
