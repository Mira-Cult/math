import OrdinalAnalysis.OrdinaryBHMinimal
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.SuccPred

/-! The actual ordinary minimal Bachmann–Howard collapse on ω₁.
The hypotheses concern only countable well-orders and the sizes of
finite-order fibres, not a nominated rank or an already-existing collapse. -/
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace OrdinalAnalysis.OrdinaryBH
universe u
open Capability.Operator Ordinal

/-- Literal countable ordinals with their ordinary strict order. -/
noncomputable def omegaOneOrder : RelationalOrder.{u+1} where
  Carrier := Set.Iio (ω₁ : Ordinal.{u})
  lt a b := a.val < b.val
  irrefl _ := lt_irrefl _
  trans _ _ _ := lt_trans
  total a b := (lt_trichotomy a.val b.val).elim (fun h=>Or.inr (Or.inl h))
    (fun h=>h.elim (fun e=>Or.inl (Subtype.ext e)) (fun h=>Or.inr (Or.inr h)))

theorem omegaOneWF : WellFounded omegaOneOrder.{u}.lt :=
  InvImage.wf Subtype.val wellFounded_lt

noncomputable def omegaOneCut (δ : omegaOneOrder.{u}.Carrier) : RelationalOrder.{u+1} :=
  omegaOneOrder.suborder (fun x=>omegaOneOrder.lt x δ)

noncomputable def omegaOneInc (δ : omegaOneOrder.{u}.Carrier) : RelationalEmbedding (omegaOneCut δ) omegaOneOrder.{u} :=
  omegaOneOrder.subembed _

theorem omegaOneCutCountable (δ : omegaOneOrder.{u}.Carrier) : Countable (omegaOneCut δ).Carrier := by
  haveI : Countable (Set.Iio (δ.val : Ordinal.{u})) := (Cardinal.countable_Iio_of_lt_omega_one δ.property).to_subtype
  exact Function.Injective.countable (f := fun x : (omegaOneCut δ).Carrier => (⟨x.val.val,x.property⟩ : Set.Iio (δ.val : Ordinal.{u})))
    (fun a b h=>Subtype.ext (Subtype.ext (congrArg (fun z : Set.Iio (δ.val : Ordinal.{u}) => z.val) h)))

theorem omegaOneCutWF (δ : omegaOneOrder.{u}.Carrier) : WellFounded (omegaOneCut δ).lt :=
  InvImage.wf Subtype.val omegaOneWF

/-- Every countable family of countable ordinals has a strict bound below ω₁. -/
theorem countableBound {ι : Type*} [Countable ι] (f : ι → omegaOneOrder.{u}.Carrier) :
    ∃ δ : omegaOneOrder.{u}.Carrier,∀ i,omegaOneOrder.lt (f i) δ := by
  let g : ι → Ordinal.{u} := fun i=>(f i).val+1
  have hg (i:ι) : g i < ω₁ := (Cardinal.isSuccLimit_omega (1:Ordinal.{u})).add_one_lt (f i).property
  let δ : omegaOneOrder.{u}.Carrier := ⟨⨆ i,g i,Ordinal.iSup_lt_omega_one hg⟩
  exact ⟨δ,fun i=>lt_of_lt_of_le (lt_add_one (f i).val) (Ordinal.le_iSup g i)⟩

/-- Countability of every finite-order value implies countability on all
countable orders, using the literal finite-support range law. -/
theorem countableValue {F : OrderFunctor.{u+1}} (S : FiniteSupport F)
    (hF : ∀ A, Finite A.Carrier → Countable (F.obj A).Carrier)
    (A : RelationalOrder.{u+1}) (hA : Countable A.Carrier) : Countable (F.obj A).Carrier := by
  letI := hA
  let X (l : List A.Carrier) := A.suborder (fun x=>x∈l)
  letI (l : List A.Carrier) : Countable (F.obj (X l)).Carrier := hF (X l) l.finite_toSet.to_subtype
  let e (x : Σ l : List A.Carrier, (F.obj (X l)).Carrier) : (F.obj A).Carrier :=
    (F.map (A.subembed (fun a=>a∈x.1))).embed x.2
  apply Function.Surjective.countable (f := e)
  intro y
  let l := S.support A y
  obtain ⟨t,ht⟩ := (S.range (A.subembed (fun x=>x∈l)) y).mpr (fun x hx=>⟨⟨x,hx⟩,rfl⟩)
  exact ⟨⟨l,t⟩,ht⟩

/-- Full-support trace countability on finite orders is sufficient. The
inverse image on the actual support list has full support by naturality. -/
theorem countableValue_of_traceCountable {F : OrderFunctor.{u+1}} (S : FiniteSupport F)
    (hTr : ∀ A, Finite A.Carrier → Countable {t : (F.obj A).Carrier // ∀ a, a∈S.support A t})
    (A : RelationalOrder.{u+1}) (hA : Countable A.Carrier) : Countable (F.obj A).Carrier := by
  letI := hA
  let X (l : List A.Carrier) := A.suborder (fun x=>x∈l)
  let T (l : List A.Carrier) := {t : (F.obj (X l)).Carrier // ∀ a, a∈S.support (X l) t}
  letI (l : List A.Carrier) : Countable (T l) := hTr (X l) l.finite_toSet.to_subtype
  let e (x : Σ l : List A.Carrier, T l) : (F.obj A).Carrier :=
    (F.map (A.subembed (fun a=>a∈x.1))).embed x.2.val
  apply Function.Surjective.countable (f := e)
  intro y
  let l := S.support A y
  let i := A.subembed (fun x=>x∈l)
  obtain ⟨t,ht⟩ := (S.range i y).mpr (fun x hx=>⟨⟨x,hx⟩,rfl⟩)
  have full (a : (X l).Carrier) : a∈S.support (X l) t := by
    have h : i.embed a∈S.support A ((F.map i).embed t) := by rw [ht]; exact a.property
    obtain ⟨b,hb,eq⟩ := (S.natural i t _).mp h
    exact (i.injective _ _ eq) ▸ hb
  exact ⟨⟨l,⟨t,full⟩⟩,ht⟩

/-- Initiality on all finite orders implies initiality on every ambient
order, including ω₁; both compared labels are pulled to their finite
union of supports before using the finite initiality hypothesis. -/
theorem finiteInitialExtends {F G : OrderFunctor.{u+1}} (S : FiniteSupport F) (T : FiniteSupport G)
    (j : FunctorEmbedding F G)
    (hf : ∀ A, Finite A.Carrier → (j.component A).InitialImage)
    (B : RelationalOrder.{u+1}) : (j.component B).InitialImage := by
  intro a b hab
  let l := S.support B a ++ T.support B b
  let X := B.suborder (fun x=>x∈l)
  let e := B.subembed (fun x=>x∈l)
  obtain ⟨a',ha⟩ := (S.range e a).mpr (fun x hx=>⟨⟨x,List.mem_append.mpr (Or.inl hx)⟩,rfl⟩)
  obtain ⟨b',hb⟩ := (T.range e b).mpr (fun x hx=>⟨⟨x,List.mem_append.mpr (Or.inr hx)⟩,rfl⟩)
  have h : (G.obj X).lt b' ((j.component X).embed a') := by
    apply ((G.map e).exact _ _).mp
    rw [hb,←j.natural,ha]
    exact hab
  obtain ⟨c,hc⟩ := hf X l.finite_toSet.to_subtype _ _ h
  exact ⟨(F.map e).embed c,by rw [j.natural,hc,hb]⟩

variable {F : OrderFunctor.{u+1}} (S : FiniteSupport F)

include S in
/-- The ambient uncountable-order value is well-founded if the actual
functor preserves countable well-orders. A putative descending sequence
is pulled back into a single countable initial cut of ω₁. -/
theorem omegaOneValueWF
    (hF : ∀ A : RelationalOrder.{u+1}, Countable A.Carrier → WellFounded A.lt → WellFounded (F.obj A).lt) :
    WellFounded (F.obj omegaOneOrder.{u}).lt := by
  classical
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨chain,hchain⟩
  let Ix := Σ n : Nat,{x : omegaOneOrder.{u}.Carrier // x ∈ S.support omegaOneOrder (chain n)}
  haveI (n:Nat) : Countable {x : omegaOneOrder.{u}.Carrier // x ∈ S.support omegaOneOrder (chain n)} :=
    (S.support omegaOneOrder (chain n)).finite_toSet.countable.to_subtype
  obtain ⟨δ,hδ⟩ := countableBound (fun x : Ix=>x.2.val)
  have hpre (n:Nat) : ∃ t, (F.map (omegaOneInc δ)).embed t=chain n := by
    apply (S.range (omegaOneInc δ) (chain n)).mpr
    intro x hx
    exact ⟨⟨x,hδ ⟨n,⟨x,hx⟩⟩⟩,rfl⟩
  let back (n:Nat) := Classical.choose (hpre n)
  have hback (n:Nat) : (F.map (omegaOneInc δ)).embed (back n)=chain n := Classical.choose_spec (hpre n)
  have hb (n:Nat) : (F.obj (omegaOneCut δ)).lt (back (n+1)) (back n) := by
    apply ((F.map (omegaOneInc δ)).exact _ _).mp
    rw [hback,hback]
    exact hchain n
  exact (wellFounded_iff_isEmpty_descending_chain.mp (hF _ (omegaOneCutCountable δ) (omegaOneCutWF δ))).false ⟨back,hb⟩

/-- The actual label set supported below a countable ordinal is countable. -/
theorem supportedCountable (hF : ∀ A, Finite A.Carrier → Countable (F.obj A).Carrier)
    (δ : omegaOneOrder.{u}.Carrier) :
    Countable {a : (F.obj omegaOneOrder.{u}).Carrier // ∀ x, x∈S.support omegaOneOrder a → omegaOneOrder.lt x δ} := by
  letI := countableValue S hF (omegaOneCut δ) (omegaOneCutCountable δ)
  let e (t : (F.obj (omegaOneCut δ)).Carrier) : {a : (F.obj omegaOneOrder.{u}).Carrier // ∀ x, x∈S.support omegaOneOrder a → omegaOneOrder.lt x δ} :=
    ⟨(F.map (omegaOneInc δ)).embed t,by
      intro x hx
      obtain ⟨y,_,rfl⟩ := (S.natural (omegaOneInc δ) t x).mp hx
      exact y.property⟩
  apply Function.Surjective.countable (f := e)
  intro a
  obtain ⟨t,ht⟩ := (S.range (omegaOneInc δ) a.val).mpr (fun x hx=>⟨⟨x,a.property x hx⟩,rfl⟩)
  exact ⟨t,Subtype.ext ht⟩

/-- At one step, bound both the current ordinal and every earlier
collapse value whose finite support lies below it. The predecessor
assignment is arbitrary; its countable restriction is what matters. -/
theorem successorBound (hF : ∀ A, Finite A.Carrier → Countable (F.obj A).Carrier)
    (a : (F.obj omegaOneOrder.{u}).Carrier)
    (f : ∀ b, (F.obj omegaOneOrder.{u}).lt b a → omegaOneOrder.{u}.Carrier)
    (δ : omegaOneOrder.{u}.Carrier) :
    ∃ δ' : omegaOneOrder.{u}.Carrier, omegaOneOrder.lt δ δ' ∧
      ∀ b (hb : (F.obj omegaOneOrder.{u}).lt b a),
        (∀ x, x∈S.support omegaOneOrder b → omegaOneOrder.lt x δ) → omegaOneOrder.lt (f b hb) δ' := by
  let X := {b : (F.obj omegaOneOrder.{u}).Carrier // (F.obj omegaOneOrder).lt b a ∧
    ∀ x, x∈S.support omegaOneOrder b → omegaOneOrder.lt x δ}
  letI := supportedCountable S hF δ
  haveI : Countable X := Function.Injective.countable
    (f := fun b : X => (⟨b.val,b.property.2⟩ : {b : (F.obj omegaOneOrder.{u}).Carrier // ∀ x, x∈S.support omegaOneOrder b → omegaOneOrder.lt x δ}))
    (fun b c h=>Subtype.ext (congrArg (fun t : {b : (F.obj omegaOneOrder.{u}).Carrier // ∀ x, x∈S.support omegaOneOrder b → omegaOneOrder.lt x δ}=>t.val) h))
  let g : Option X → omegaOneOrder.{u}.Carrier := fun i=>match i with
    | none=>δ
    | some b=>f b.val b.property.1
  obtain ⟨δ',hδ'⟩ := countableBound g
  exact ⟨δ',hδ' none,fun b hb hs=>hδ' (some ⟨b,hb,hs⟩)⟩

/-- Finite support is decisive at the limit of a countable increasing
sequence: every finite family of lower points lies in one earlier cut. -/
theorem supportsEventually (seq : Nat → omegaOneOrder.{u}.Carrier)
    (hmono : Monotone (fun n=>(seq n).val))
    (xs : List omegaOneOrder.{u}.Carrier)
    (hxs : ∀ x∈xs, x.val < ⨆ n,(seq n).val) :
    ∃ n,∀ x∈xs,omegaOneOrder.lt x (seq n) := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons a as ih =>
    obtain ⟨i,hi⟩ := exists_lt_of_lt_ciSup (hxs a List.mem_cons_self)
    obtain ⟨j,hj⟩ := ih (fun x hx=>hxs x (List.mem_cons_of_mem _ hx))
    refine ⟨max i j,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact lt_of_lt_of_le hi (hmono (le_max_left _ _))
    · exact lt_of_lt_of_le (hj x hx) (hmono (le_max_right _ _))

/-- The actual nonempty closure-candidate theorem on ω₁, proved by
iterating the countable strict bound of earlier supported values. -/
theorem omegaOneFeasible (hF : ∀ A, Finite A.Carrier → Countable (F.obj A).Carrier) :
    MinimalCollapse.Feasible S omegaOneOrder.{u} := by
  classical
  intro a f
  haveI : Countable {x : omegaOneOrder.{u}.Carrier // x∈S.support omegaOneOrder a} :=
    (S.support omegaOneOrder a).finite_toSet.countable.to_subtype
  obtain ⟨δ0,hδ0⟩ := countableBound (fun x : {x : omegaOneOrder.{u}.Carrier // x∈S.support omegaOneOrder a}=>x.val)
  let next (δ : omegaOneOrder.{u}.Carrier) := Classical.choose (successorBound S hF a f δ)
  have hn (δ : omegaOneOrder.{u}.Carrier) := Classical.choose_spec (successorBound S hF a f δ)
  let seq : Nat → omegaOneOrder.{u}.Carrier := Nat.rec δ0 (fun _ δ=>next δ)
  have hstep (n:Nat) : omegaOneOrder.lt (seq n) (seq (n+1)) ∧
      ∀ b (hb : (F.obj omegaOneOrder.{u}).lt b a),
        (∀ x, x∈S.support omegaOneOrder b → omegaOneOrder.lt x (seq n)) → omegaOneOrder.lt (f b hb) (seq (n+1)) :=
    hn (seq n)
  have hmono : Monotone (fun n=>(seq n).val) := monotone_nat_of_le_succ (fun n=>(hstep n).1.le)
  let δ : omegaOneOrder.{u}.Carrier := ⟨⨆ n,(seq n).val,Ordinal.iSup_lt_omega_one (fun n=>(seq n).property)⟩
  have hsup (n:Nat) : (seq n).val≤δ.val := Ordinal.le_iSup (fun n=>(seq n).val) n
  refine ⟨δ,⟨?_ ,?_⟩⟩
  · intro x hx
    exact lt_of_lt_of_le (hδ0 ⟨x,hx⟩) (hsup 0)
  · intro b hb hs
    obtain ⟨n,hn⟩ := supportsEventually seq hmono (S.support omegaOneOrder b) hs
    exact lt_of_lt_of_le ((hstep n).2 b hb hn) (hsup (n+1))

/-- The minimal ordinary ordinal collapse exists from genuine countable
WOP and countable finite values, with no assumed collapse or rank bound. -/
noncomputable def omegaOneCollapse (hF : ∀ A, Finite A.Carrier → Countable (F.obj A).Carrier)
    (hW : ∀ A : RelationalOrder.{u+1}, Countable A.Carrier → WellFounded A.lt → WellFounded (F.obj A).lt) :
    MinimalCollapse S omegaOneOrder.{u} :=
  MinimalCollapse.ofFeasible S omegaOneOrder omegaOneWF (omegaOneValueWF S hW) (omegaOneFeasible S hF)

/-- The actual denotation of finite BH terms is an initial ordinal cut. -/
theorem omegaOneInitial (hF : ∀ A, Finite A.Carrier → Countable (F.obj A).Carrier)
    (hW : ∀ A : RelationalOrder.{u+1}, Countable A.Carrier → WellFounded A.lt → WellFounded (F.obj A).lt)
    {A : RelationalOrder.{u+1}} (T : Syntax S A) (onto : Function.Surjective T.label) :
    (T.embed (omegaOneCollapse S hF hW).toCollapse).InitialImage :=
  (omegaOneCollapse S hF hW).initial T onto omegaOneWF (omegaOneValueWF S hW)

/-- Same ordinary collapse, with precisely the countability hypothesis on
finite full-support traces instead of the whole finite value. -/
noncomputable def omegaOneCollapseFromTraces (hTr : ∀ A, Finite A.Carrier → Countable {t : (F.obj A).Carrier // ∀ a, a∈S.support A t})
    (hW : ∀ A : RelationalOrder.{u+1}, Countable A.Carrier → WellFounded A.lt → WellFounded (F.obj A).lt) :
    MinimalCollapse S omegaOneOrder.{u} :=
  omegaOneCollapse S (fun A hA=>countableValue_of_traceCountable S hTr A (letI := hA; inferInstance)) hW

/-- The upper endpoint of the generated ordinary ordinal interval. -/
noncomputable def denotationBound {A : RelationalOrder.{u+1}} (T : Syntax S A)
    (C : MinimalCollapse S omegaOneOrder.{u}) : Ordinal.{u} :=
  ⨆ a, ((T.embed C.toCollapse).embed a).val+1

theorem denotationBound_lt {A : RelationalOrder.{u+1}} (T : Syntax S A)
    (C : MinimalCollapse S omegaOneOrder.{u}) (hA : Countable A.Carrier) : denotationBound S T C < ω₁ := by
  letI := hA
  apply Ordinal.iSup_lt_omega_one
  intro a
  exact (Cardinal.isSuccLimit_omega (1:Ordinal.{u})).add_one_lt ((T.embed C.toCollapse).embed a).property

/-- The denotation range is precisely the complete ordinary ordinal
interval, not just an embedded well-order of the same supremum. -/
theorem denotationRange {A : RelationalOrder.{u+1}} (T : Syntax S A)
    (C : MinimalCollapse S omegaOneOrder.{u}) (onto : Function.Surjective T.label)
    (hFB : WellFounded (F.obj omegaOneOrder.{u}).lt) (hA : Countable A.Carrier)
    (α : Ordinal.{u}) :
    (∃ a,((T.embed C.toCollapse).embed a).val=α) ↔ α < denotationBound S T C := by
  letI := hA
  let e := T.embed C.toCollapse
  constructor
  · rintro ⟨a,rfl⟩
    exact Ordinal.lt_iSup_add_one (fun a=>(e.embed a).val) a
  · intro h
    have hω : α < ω₁ := h.trans (denotationBound_lt S T C hA)
    have h' : α < ⨆ a,(e.embed a).val+1 := h
    obtain ⟨a,ha⟩ := Ordinal.lt_iSup_iff.mp h'
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp ha) with l|eq
    · obtain ⟨b,hb⟩ := C.initial T onto omegaOneWF hFB a ⟨α,hω⟩ l
      exact ⟨b,congrArg (fun z : omegaOneOrder.{u}.Carrier=>z.val) hb⟩
    · exact ⟨a,eq.symm⟩

end OrdinalAnalysis.OrdinaryBH

#print axioms OrdinalAnalysis.OrdinaryBH.countableValue
#print axioms OrdinalAnalysis.OrdinaryBH.omegaOneValueWF
#print axioms OrdinalAnalysis.OrdinaryBH.omegaOneFeasible
#print axioms OrdinalAnalysis.OrdinaryBH.omegaOneCollapse
#print axioms OrdinalAnalysis.OrdinaryBH.omegaOneInitial

#print axioms OrdinalAnalysis.OrdinaryBH.countableValue_of_traceCountable
#print axioms OrdinalAnalysis.OrdinaryBH.finiteInitialExtends
#print axioms OrdinalAnalysis.OrdinaryBH.omegaOneCollapseFromTraces
#print axioms OrdinalAnalysis.OrdinaryBH.denotationRange
