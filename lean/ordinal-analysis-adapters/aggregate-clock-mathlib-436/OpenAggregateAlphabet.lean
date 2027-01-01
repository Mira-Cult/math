import OrdinalAnalysisAdaptersAggregate436.OpenAggregateCodec
import OrdinalAnalysisMathlib.TraceIndexedAmalgamation
set_option autoImplicit false
set_option maxHeartbeats 60000
set_option maxRecDepth 200
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis Capability.Operator
open OrdinalAnalysis.OrdinaryBH.TraceIndexed
universe u

def signature (g n : Nat) : IndexedOrdinalSignature :=
  ⟨labelArity,fun r=>labelCheck g n r=true⟩

noncomputable abbrev S (g n : Nat) := (prefixSpec.{u+1} g n).support

theorem finiteInputExact (k : Nat) : finiteInput.{u} k=RelationalOrder.finite.{u+1} k := rfl

theorem fullSupportExact (g n k : Nat)
    (x : ((prefixFunctor.{u+1} g n).obj (finiteInput k)).Carrier) :
    fullCheck k (prefixName g n k x)=true ↔ ∀ a,a∈(S g n).support (finiteInput k) x := by
  change (((prefixFunctor.{u+1} g n).obj (RelationalOrder.finite k)).Carrier) at x
  change fullCheck k (prefixName g n k x)=true ↔ ∀ a,a∈(S g n).support (RelationalOrder.finite k) x
  rw [fullCheckExact,prefixNameSupport]
  constructor
  · intro h ⟨i⟩
    obtain ⟨⟨j⟩,hj,he⟩:=List.mem_map.mp (h i.val i.isLt)
    have e : j=i := Fin.ext he
    subst j
    exact hj
  · intro h i hi
    exact List.mem_map.mpr ⟨⟨⟨i,hi⟩⟩,h _,rfl⟩

noncomputable def encodeLabel (g n : Nat) (x : TraceLabel (S.{u} g n)) :
    {r : Nat // (signature g n).admitted r} := by
  let a:=prefixName g n x.1 x.2.val
  have h := prefixNameValid g n x.1 x.2.val
  let fuel:=Classical.choose (leastFuelExists h)
  have hf:=Classical.choose_spec (leastFuelExists h)
  have hc:= (fullSupportExact g n x.1 x.2.val).mpr x.2.property
  let r:=labelCode x.1 a fuel
  have he:=labelCodeFields x.1 a fuel
  exact ⟨r,(labelCheckExact).mpr ⟨a,he.2.1,by rw [he.1,he.2.2];exact hf,by rw [he.1];exact hc⟩⟩

theorem encodeLabelFields (g n : Nat) (x : TraceLabel (S.{u} g n)) :
    labelArity (encodeLabel g n x).val=x.1 ∧
    labelAddress (encodeLabel g n x).val=some (prefixName g n x.1 x.2.val) := by
  unfold encodeLabel
  exact ⟨(labelCodeFields _ _ _).1,(labelCodeFields _ _ _).2.1⟩

theorem encodeLabelInjective (g n : Nat) : Function.Injective (encodeLabel.{u} g n) := by
  rintro ⟨k,x⟩ ⟨l,y⟩ h
  have hx:=encodeLabelFields g n ⟨k,x⟩
  have hy:=encodeLabelFields g n ⟨l,y⟩
  rw [h] at hx
  have e : k=l := hx.1.symm.trans hy.1
  subst l
  have e : x.val=y.val := prefixNameInjective g n k _ _ (Option.some.inj (hx.2.symm.trans hy.2))
  cases Subtype.ext e
  rfl

theorem encodeLabelSurjective (g n : Nat) : Function.Surjective (encodeLabel.{u} g n) := by
  intro r
  obtain ⟨a,ha,hf,hc⟩:=labelCheckExact.mp r.property
  obtain ⟨x,hx⟩:=prefixNameComplete.{u+1} g n (labelArity r.val) a (prefixCheckSound ((leastFuelExact _ _ _ _ _).mp hf).1)
  have hfull : fullCheck (labelArity r.val) (prefixName g n (labelArity r.val) x)=true := hx.symm ▸ hc
  let X : TraceLabel (S.{u} g n):=⟨labelArity r.val,⟨x,(fullSupportExact g n _ _).mp hfull⟩⟩
  let s:=encodeLabel g n X
  have hs:=encodeLabelFields g n X
  obtain ⟨a',ha',hf',_⟩:=labelCheckExact.mp s.property
  have he : a'=a := by
    apply Option.some.inj
    exact ha'.symm.trans (hs.2.trans (congrArg some hx))
  subst a'
  have eAr : labelArity s.val=labelArity r.val := hs.1
  rw [eAr] at hf'
  have eFuel:=leastFuelUnique hf' hf
  apply Exists.intro X
  apply Subtype.ext
  rw [←labelRecode ha',←labelRecode ha,eAr,eFuel]

noncomputable def alphabet (g n : Nat) : Alphabet (S.{u} g n) where
  signature:=signature g n
  codec:=(Equiv.ofBijective (encodeLabel g n) ⟨encodeLabelInjective g n,encodeLabelSurjective g n⟩).symm
  arityExact:=by
    intro r
    have h:=encodeLabelFields g n ((Equiv.ofBijective (encodeLabel g n) ⟨encodeLabelInjective g n,encodeLabelSurjective g n⟩).symm r)
    change _ = labelArity r.val
    rw [←h.1]
    congr 1
    exact congrArg Subtype.val ((Equiv.ofBijective (encodeLabel g n) ⟨encodeLabelInjective g n,encodeLabelSurjective g n⟩).apply_symm_apply r)


theorem decodeLabelAddress (g n r : Nat) (h : (alphabet.{u} g n).signature.admitted r) :
    labelAddress r=some (prefixName g n (labelArity r) ((alphabet.{u} g n).decode r h).val) := by
  let x : TraceLabel (S.{u} g n) := ⟨labelArity r,(alphabet g n).decode r h⟩
  have hx := (alphabet.{u} g n).decodeSigma r h
  change x=(alphabet g n).codec ⟨r,h⟩ at hx
  have e : encodeLabel g n x=⟨r,h⟩ := by
    rw [hx]
    exact (Equiv.ofBijective (encodeLabel g n) ⟨encodeLabelInjective g n,encodeLabelSurjective g n⟩).apply_symm_apply _
  have hf := (encodeLabelFields g n x).2
  rw [e] at hf
  exact hf

def extendTuple {k : Nat} (p : Fin k→Nat) (i : Nat) : Nat :=
  if h : i<k then p ⟨i,h⟩ else 0

def beforeAt (r s _n : Nat) (p : Fin (labelArity r)→Nat) (q : Fin (labelArity s)→Nat) : Bool :=
  match labelAddress r,labelAddress s with
  | some a,some b=>Address.before (relabel (extendTuple p) a) (relabel (extendTuple q) b)
  | _,_=>false

noncomputable def decision (g n : Nat) : FiniteDecision (alphabet.{u} g n) where
  admittedCheck:=labelCheck g n
  admittedExact:=fun _=>Iff.rfl
  beforeAt:=beforeAt
  beforeExact:=by
    intro r s m hr hs p q hp hq
    change Fin (labelArity r)→Fin m at p
    change Fin (labelArity s)→Fin m at q
    let x : ((prefixFunctor.{u+1} g n).obj (RelationalOrder.finite (labelArity r))).Carrier := ((alphabet.{u} g n).decode r hr).val
    let y : ((prefixFunctor.{u+1} g n).obj (RelationalOrder.finite (labelArity s))).Carrier := ((alphabet.{u} g n).decode s hs).val
    have er : labelAddress r=some (prefixName g n (labelArity r) x):=decodeLabelAddress g n r hr
    have es : labelAddress s=some (prefixName g n (labelArity s) y):=decodeLabelAddress g n s hs
    change beforeAt r s m (fun i=>(p i).val) (fun j=>(q j).val)=true ↔ _
    unfold beforeAt
    rw [er,es]
    simp only
    have e₁ := prefixNameMap.{u+1} g n (labelArity r) m
      (extendTuple (fun i=>(p i).val)) (finiteTupleEmbed p hp) (by intro i; simp [extendTuple,finiteTupleEmbed,i.isLt]) x
    have e₂ := prefixNameMap.{u+1} g n (labelArity s) m
      (extendTuple (fun i=>(q i).val)) (finiteTupleEmbed q hq) (by intro i; simp [extendTuple,finiteTupleEmbed,i.isLt]) y
    rw [←e₁,←e₂]
    exact prefixNameExact g n m _ _


noncomputable def ordinaryCollapse (g n : Nat) :
    OrdinalAnalysis.OrdinaryBH.MinimalCollapse (S.{u} g n) OrdinalAnalysis.OrdinaryBH.omegaOneOrder.{u} :=
  collapse (alphabet g n) (fun A _ h=>(prefixSpec g n).preserves.wf A h)

noncomputable def ordinaryNotation (g n : Nat) :=
  hostOrder (alphabet.{u} g n) (ordinaryCollapse g n)

theorem ordinaryNotationWF (g n : Nat) : WellFounded (ordinaryNotation.{u} g n).lt :=
  hostWF (alphabet g n) (ordinaryCollapse g n)

noncomputable def ordinaryDecision (g n : Nat) :=
  (decision.{u} g n).syntaxDecisionOps (ordinaryCollapse g n)

noncomputable def ordinaryConstantEmbedding (g n : Nat) :=
  constantEmbedding (alphabet.{u} g n) (ordinaryCollapse g n)

#print axioms alphabet
#print axioms decision
#print axioms ordinaryCollapse
#print axioms ordinaryNotationWF
#print axioms ordinaryDecision
#print axioms ordinaryConstantEmbedding

end NativeLongAsk.OrderSemantic.OpenAggregate
