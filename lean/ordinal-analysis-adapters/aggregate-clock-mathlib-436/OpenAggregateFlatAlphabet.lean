import OpenAggregateAlphabet
import NumericBHLegal

/-! The actual primitive-recursive trace labels interpreted by the
same independently generated finite-support functor. Only the
canonical finite receipt presentation differs from the earlier
bounded evaluator alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis Capability.Operator
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open OrdinalAnalysis.OrdinaryBH.TraceIndexed
universe u

def flatSignature (g n : Nat) : IndexedOrdinalSignature :=
  ⟨labelArity,fun r=>unary (flatLabelPR g n) r=1⟩

noncomputable def flatEncodeLabel (g n : Nat) (x : TraceLabel (S.{u} g n)) :
    {r : Nat // (flatSignature g n).admitted r} := by
  let a:=prefixName g n x.1 x.2.val
  have ha:=prefixNameValid g n x.1 x.2.val
  have hf:=(fullSupportExact g n x.1 x.2.val).mpr x.2.property
  let r:=Classical.choose (flatLabelCanonExists ha hf)
  exact ⟨labelCode x.1 a r,Classical.choose_spec (flatLabelCanonExists ha hf)⟩

theorem flatEncodeLabelFields (g n : Nat) (x : TraceLabel (S.{u} g n)) :
    labelArity (flatEncodeLabel g n x).val=x.1 ∧
    labelAddress (flatEncodeLabel g n x).val=some (prefixName g n x.1 x.2.val) := by
  unfold flatEncodeLabel
  exact ⟨(labelCodeFields _ _ _).1,(labelCodeFields _ _ _).2.1⟩

theorem flatEncodeLabelInjective (g n : Nat) : Function.Injective (flatEncodeLabel.{u} g n) := by
  rintro ⟨k,x⟩ ⟨l,y⟩ h
  have hx:=flatEncodeLabelFields g n ⟨k,x⟩
  have hy:=flatEncodeLabelFields g n ⟨l,y⟩
  rw [h] at hx
  have e : k=l:=hx.1.symm.trans hy.1
  subst l
  have e : x.val=y.val:=prefixNameInjective g n k _ _ (Option.some.inj (hx.2.symm.trans hy.2))
  cases Subtype.ext e
  rfl

theorem flatEncodeLabelSurjective (g n : Nat) : Function.Surjective (flatEncodeLabel.{u} g n) := by
  intro r
  obtain ⟨a,ha,hr,hf⟩:=(flatLabelRawExact _ _ _).mp r.property
  obtain ⟨x,hx⟩:=prefixNameComplete.{u+1} g n (labelArity r.val) a ((prefixFlatCanon _ _ _ _).mp ⟨_,hr⟩)
  have hfull : fullCheck (labelArity r.val) (prefixName g n (labelArity r.val) x)=true := hx.symm ▸ hf
  let X : TraceLabel (S.{u} g n) := ⟨labelArity r.val,⟨x,(fullSupportExact g n _ _).mp hfull⟩⟩
  let s:=flatEncodeLabel g n X
  have hs:=flatEncodeLabelFields g n X
  obtain ⟨a',ha',hr',_⟩:=(flatLabelRawExact _ _ _).mp s.property
  have e : a'=a := Option.some.inj (ha'.symm.trans (hs.2.trans (congrArg some hx)))
  subst a'
  have eAr : labelArity s.val=labelArity r.val:=hs.1
  rw [eAr] at hr'
  have eq:=prefixFlatUnique hr' hr
  refine ⟨X,Subtype.ext ?_⟩
  rw [←labelRecode ha',←labelRecode ha,eAr]
  exact congrArg (labelCode (labelArity r.val) a) eq

noncomputable def flatAlphabet (g n : Nat) : Alphabet (S.{u} g n) where
  signature:=flatSignature g n
  codec:=(Equiv.ofBijective (flatEncodeLabel g n) ⟨flatEncodeLabelInjective g n,flatEncodeLabelSurjective g n⟩).symm
  arityExact:=by
    intro r
    have h:=flatEncodeLabelFields g n ((Equiv.ofBijective (flatEncodeLabel g n) ⟨flatEncodeLabelInjective g n,flatEncodeLabelSurjective g n⟩).symm r)
    change _=labelArity r.val
    rw [←h.1]
    congr 1
    exact congrArg Subtype.val ((Equiv.ofBijective (flatEncodeLabel g n) ⟨flatEncodeLabelInjective g n,flatEncodeLabelSurjective g n⟩).apply_symm_apply r)

theorem flatDecodeLabelAddress (g n r : Nat) (h : (flatAlphabet.{u} g n).signature.admitted r) :
    labelAddress r=some (prefixName g n (labelArity r) ((flatAlphabet.{u} g n).decode r h).val) := by
  let x : TraceLabel (S.{u} g n) := ⟨labelArity r,(flatAlphabet g n).decode r h⟩
  have hx := (flatAlphabet.{u} g n).decodeSigma r h
  change x=(flatAlphabet g n).codec ⟨r,h⟩ at hx
  have e : flatEncodeLabel g n x=⟨r,h⟩ := by
    rw [hx]
    exact (Equiv.ofBijective (flatEncodeLabel g n) ⟨flatEncodeLabelInjective g n,flatEncodeLabelSurjective g n⟩).apply_symm_apply _
  have hf := (flatEncodeLabelFields g n x).2
  rw [e] at hf
  exact hf

theorem packedTupleLookup {k : Nat} (p : Fin k→Nat) (i : Nat) :
    ((List.ofFn p)[i]?).getD 0=extendTuple p i := by
  by_cases h:i<k
  · simp [List.getElem?_eq_getElem, List.getElem_ofFn,extendTuple,h]
  · simp [List.getElem?_eq_none,extendTuple,h]

def flatBeforeAt (r s _m : Nat) (p : Fin (labelArity r)→Nat) (q : Fin (labelArity s)→Nat) : Bool :=
  decide (eval4 flatLabelPairPR r s (pack (List.ofFn p)) (pack (List.ofFn q))=1)

noncomputable def flatDecision (g n : Nat) : FiniteDecision (flatAlphabet.{u} g n) where
  admittedCheck:=fun r=>decide (unary (flatLabelPR g n) r=1)
  admittedExact:=fun _=>decide_eq_true_iff
  beforeAt:=flatBeforeAt
  beforeExact:=by
    intro r s m hr hs p q hp hq
    change Fin (labelArity r)→Fin m at p
    change Fin (labelArity s)→Fin m at q
    let x : ((prefixFunctor.{u+1} g n).obj (RelationalOrder.finite (labelArity r))).Carrier := ((flatAlphabet.{u} g n).decode r hr).val
    let y : ((prefixFunctor.{u+1} g n).obj (RelationalOrder.finite (labelArity s))).Carrier := ((flatAlphabet.{u} g n).decode s hs).val
    have er : labelAddress r=some (prefixName g n (labelArity r) x):=flatDecodeLabelAddress g n r hr
    have es : labelAddress s=some (prefixName g n (labelArity s) y):=flatDecodeLabelAddress g n s hs
    change flatBeforeAt r s m (fun i=>(p i).val) (fun j=>(q j).val)=true ↔ _
    unfold flatBeforeAt
    rw [decide_eq_true_iff]
    have e := labelRecode er
    have e' := labelRecode es
    -- Recode only the first two PR arguments, preserving the supplied tuples.
    have eR:=congrArg (fun a=>eval4 flatLabelPairPR a s (pack (List.ofFn (fun i=>(p i).val))) (pack (List.ofFn (fun i=>(q i).val)))) e
    have eS:=congrArg (fun b=>eval4 flatLabelPairPR (labelCode (labelArity r) (prefixName g n (labelArity r) x) (labelFuel r))
      b (pack (List.ofFn (fun i=>(p i).val))) (pack (List.ofFn (fun i=>(q i).val)))) e'
    rw [←eR,←eS,flatLabelPairExact]
    simp only [packedTupleLookup]
    have e₁:=prefixNameMap.{u+1} g n (labelArity r) m
      (extendTuple (fun i=>(p i).val)) (finiteTupleEmbed p hp) (by intro i;simp [extendTuple,finiteTupleEmbed,i.isLt]) x
    have e₂:=prefixNameMap.{u+1} g n (labelArity s) m
      (extendTuple (fun i=>(q i).val)) (finiteTupleEmbed q hq) (by intro i;simp [extendTuple,finiteTupleEmbed,i.isLt]) y
    rw [←e₁,←e₂]
    exact prefixNameExact g n m _ _

#print axioms flatAlphabet
#print axioms flatDecision
end NativeLongAsk.OrderSemantic.OpenAggregate
