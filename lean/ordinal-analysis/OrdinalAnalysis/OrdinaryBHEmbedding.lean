import OrdinalAnalysis.OrdinaryBH
import OrdinalAnalysis.IndexedReindex
set_option autoImplicit false
namespace OrdinalAnalysis.OrdinaryBH
universe u
open Capability.Operator
variable {F G : OrderFunctor.{u}} {SF : FiniteSupport F} {SG : FiniteSupport G}
variable {A B : RelationalOrder.{u}}

/-- The support-preserving part of a natural embedding between two actual
operator dictionaries. This only compares the support of the same label. -/
def PreservesSupport (I : FunctorEmbedding F G) (SF : FiniteSupport F) (SG : FiniteSupport G) : Prop :=
  ∀ A x,SG.support A ((I.component A).embed x)=SF.support A x

namespace Collapse

def restrict (C : Collapse SG B) (I : FunctorEmbedding F G)
    (hs : PreservesSupport I SF SG) : Collapse SF B where
  theta x:=C.theta ((I.component B).embed x)
  supportBelow:=by
    intro a x hx
    apply C.supportBelow
    rwa [hs]
  compareBelow:=by
    intro a b hab hsupp
    apply C.compareBelow _ _ ((I.component B).exact _ _ |>.mpr hab)
    intro x hx
    apply hsupp
    rwa [hs] at hx

end Collapse

namespace Syntax
variable (T : Syntax SF A) (U : Syntax SG B)
variable (I : FunctorEmbedding F G) (hs : PreservesSupport I SF SG)
variable (onto : Function.Surjective U.label)

/-- A genuine functor embedding induces an embedding of its exhaustive
ordinary BH term orders. The target's actual constructor map is used. -/
noncomputable def induced : RelationalEmbedding A B :=
  T.embed ((U.asCollapse onto).restrict I hs)

theorem inducedLabel (a : A.Carrier) :
    U.label ((T.induced U I hs onto).embed a)=
      (I.component B).embed ((F.map (T.induced U I hs onto)).embed (T.label a)) := by
  unfold induced
  rw [T.embedEval]
  change U.label ((U.asCollapse onto).theta _)=_
  exact Classical.choose_spec (onto _)

theorem inducedSupport (a : A.Carrier) (x : B.Carrier) :
    x ∈ SG.support B (U.label ((T.induced U I hs onto).embed a)) ↔
      ∃ b∈SF.support A (T.label a),(T.induced U I hs onto).embed b=x := by
  rw [inducedLabel,hs,SF.natural]

/-- Inclusion of actual initial functor images induces initial inclusion
of the least ordinary collapses. Exhaustiveness is required on both
syntaxes, not just order-type inequalities. -/
theorem inducedInitial (ontoT : Function.Surjective T.label)
    (hI : (I.component B).InitialImage) :
    (T.induced U I hs onto).InitialImage := by
  let E := T.induced U I hs onto
  intro a b h
  change B.lt b (E.embed a) at h
  generalize eq : T.size a+U.size b=n
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    rcases (U.law b (E.embed a)).mp h with ⟨lt,supp⟩|⟨x,hx,e|lt⟩
    · have ht : (G.obj B).lt (U.label b)
          ((I.component B).embed ((F.map E).embed (T.label a))) := by
        rw [←T.inducedLabel U I hs onto a]
        exact lt
      obtain ⟨v,hv⟩:=hI _ _ ht
      have reach : ∀ x, x∈SF.support B v→∃ y,E.embed y=x := by
        intro x hx
        have hG : x∈SG.support B (U.label b) := by
          rw [←hv,hs]
          exact hx
        have small := U.smaller b x hG
        exact ih _ (by omega) a x (supp x hG) rfl
      obtain ⟨v',hv'⟩:=(SF.range E v).mpr reach
      obtain ⟨a',ha'⟩:=ontoT v'
      refine ⟨a',U.labelInjective ?_⟩
      change U.label (E.embed a')=U.label b
      rw [show U.label (E.embed a')=(I.component B).embed ((F.map E).embed (T.label a')) from T.inducedLabel U I hs onto a',ha',hv',hv]
    · obtain ⟨y,hy,hy'⟩:=(T.inducedSupport U I hs onto a x).mp hx
      exact ⟨y,hy'.trans e.symm⟩
    · obtain ⟨y,hy,hy'⟩:=(T.inducedSupport U I hs onto a x).mp hx
      have small:=T.smaller a y hy
      exact ih _ (by omega) y b (hy'.symm ▸ lt) rfl
/-- Any embedding with the actual constructor equation is the induced
one. This is what makes independently verified numerical recoders
compatible with the abstract semantic construction. -/
theorem inducedUnique (E : RelationalEmbedding A B)
    (he : ∀ a,U.label (E.embed a)=
      (I.component B).embed ((F.map E).embed (T.label a))) :
    E=T.induced U I hs onto := by
  let M:=T.induced U I hs onto
  apply RelationalEmbedding.extensional
  intro a
  generalize hn:T.size a=n
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    apply U.labelInjective
    rw [he,show U.label (M.embed a)=
      (I.component B).embed ((F.map M).embed (T.label a)) from T.inducedLabel U I hs onto a]
    let x : (T.cut (n+1)).Carrier:=⟨a,hn ▸ Nat.lt_succ_self n⟩
    have eq : (F.map (T.inc n)).embed (T.pre n x)=T.label a := T.preExact n x
    have maps : RelationalEmbedding.comp (T.inc n) E=RelationalEmbedding.comp (T.inc n) M :=
      RelationalEmbedding.extensional (fun z=>ih _ z.property z.val rfl)
    rw [←eq,←F.composition,←F.composition,maps]

#print axioms inducedUnique
#print axioms inducedInitial
end Syntax
end OrdinalAnalysis.OrdinaryBH
