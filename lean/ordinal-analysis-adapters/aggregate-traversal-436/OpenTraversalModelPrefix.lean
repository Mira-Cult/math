import NumericBHModelRanks
import OpenTraversalModelReceipt
import OpenTraversalModelLocal

/-! Literal finite stage selection in every source model. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.TraversalPosition
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open NativeLongAsk.ReceiptProofPlan.Numeric NativeLongAsk.FinitePlan.Numeric NativeQuery.RawSourceOrder NativeQuery.NativeAnnotationErasure NativeLongAsk
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.KB Aperture.MarkerAddress Aperture.Batch
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
noncomputable section
variable {B : Base}
attribute [local irreducible] openLeastPosition openValidReceipt stageReceiptGuard prefixReceiptPR openStageTraversal

def StageFlatM (g b : Nat) (k a r : Q B) : Prop :=
  ∃ t,openStageTraversal g b=some t ∧ at2 openLeastPosition r (pairN (Aperture.PRA.lit (NativeLongAsk.OrderSemantic.TraversalPathHost.code t)) (pairN k a))=O

theorem stageGuardModel (g b : Nat) (j k a r : Q B) :
    eval4M (stageReceiptGuard g b) j k a r=O ↔ StageFlatM g b k a r := by
  unfold stageReceiptGuard StageFlatM
  cases e : openStageTraversal g b with
  | none =>
    simp only [eval4M,Equations.zero]
    exact ⟨fun h=>False.elim (Equations.nz _ h.symm),by rintro ⟨t,h,_⟩;contradiction⟩
  | some t =>
    simp only [eval4M,twoE,pairE,constantModel,Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ]
    exact ⟨fun h=>⟨t,rfl,h⟩,by rintro ⟨u,h,he⟩;cases h;exact he⟩

theorem boundedLit {M : Type} [Ops M] [Model M] (n : Nat) (x : M) (h : x≤ₚ lit n) :
    ∃ i≤n,x=lit i := by
  induction n generalizing x with
  | zero =>
    by_cases e:x=Z
    · exact ⟨0,by decide,e⟩
    · exact False.elim (noSuccZ (P x) ((pos e).symm ▸ h))
  | succ n ih =>
    by_cases e:x=Z
    · exact ⟨0,Nat.zero_le _,e⟩
    · have h' : S (P x)≤ₚ S (lit n) := (pos e).symm ▸ h
      obtain ⟨i,hi,eq⟩:=ih (P x) (lePred h')
      exact ⟨i+1,Nat.succ_le_succ hi,(pos e).symm.trans (congrArg Aperture.PRA.S eq)⟩

theorem stageAtModel (g n b : Nat) (k a r : Q B) (hb : b≤n) :
    eval4M (stageReceiptAtPR g n) (lit b) k a r=O ↔ StageFlatM g b k a r := by
  induction n with
  | zero =>
    have e:b=0:=by omega
    subst b
    exact stageGuardModel ..
  | succ n ih =>
    unfold stageReceiptAtPR eval4M
    by_cases e:b=n+1
    · subst b
      rw [Packed.eqIfSame _ _ _ _ _ (by rw [constantModel,Equations.proj];rfl)]
      exact stageGuardModel ..
    · rw [Packed.eqIfDiff _ _ _ _ _ (by rw [constantModel,Equations.proj];exact fun h=>e (Packed.litInjective _ _ h))]
      exact ih (by omega)

def PrefixReceiptData (g n : Nat) (k a r : Q B) : Prop :=
  let p:=payload a
  let i:=child0 p
  let t:=child1 p
  let b:=half i
  a≠Z ∧ p≠Z ∧ tag p=Aperture.PRA.lit 5 ∧ parity i=O ∧
    ((tag a=Z ∧ t=Z ∧ r=Z) ∨
      (tag a=O ∧ (∃ j≤n,b=Aperture.PRA.lit j) ∧ t≠Z ∧
        ((tag t=Z ∧ ∃ j≤n,b=Aperture.PRA.lit j ∧ StageFlatM g j k (payload t) r) ∨
          (tag t=O ∧ payload t=Z ∧ r=Z))))

theorem prefixReceiptSound (g n : Nat) (k a r : Q B) (h : at1 (prefixReceiptPR g n) (pairN k (pairN a r))=O) :
    PrefixReceiptData g n k a r := by
  unfold prefixReceiptPR at1 at h
  unfold PrefixReceiptData
  simp only [allCons,allNil,and_true,eqIfOne,nonzeroModel,eqBitModel,ltBitEval,fourCompModel,
    addrTagEval,addrPayloadEval,child0Eval,child1Eval,oneE,fE,gE,Equations.proj,
    Aperture.PRA.push,Fin.cases_zero,fstPair,sndPair,constantModel,Equations.zero] at h
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  rcases h.2.2.2.2 with ⟨ta,ht,hr⟩|⟨_,⟨ta,hb,ht,⟨tt,st⟩|⟨_,⟨tt,hp,hr⟩|⟨_,bad⟩⟩⟩|⟨_,bad⟩⟩
  · exact .inl ⟨ta,ht,hr⟩
  · obtain ⟨j,hj,ej⟩:=boundedLit n _ (lePred ((praLtBridge _ _).mpr hb))
    refine .inr ⟨ta,⟨j,hj,ej⟩,ht,Or.inl ⟨tt,j,hj,ej,?_⟩⟩
    rw [ej] at st
    exact (stageAtModel g n j _ _ _ hj).mp st
  · obtain ⟨j,hj,ej⟩:=boundedLit n _ (lePred ((praLtBridge _ _).mpr hb))
    exact .inr ⟨ta,⟨j,hj,ej⟩,ht,Or.inr ⟨tt,hp,hr⟩⟩
  · exact False.elim (Equations.nz _ bad.symm)
  · exact False.elim (Equations.nz _ bad.symm)

#print axioms prefixReceiptSound
#print axioms stageAtModel
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal

