import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.UniformIndexedWitness
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic
open Denumerable Encodable
open Aperture.ComputabilityBridge.ExplicitCode
open Aperture.ComputabilityBridge (evalComp leftEval rightEval)
open Aperture.Bridge Aperture.Code
open Aperture.Batch (decoded)

def productOutputPR : PR 2 := inc (pair (inc (inc .zero)) (pair (.proj 0) (.proj 1)))
def productOutput := test productOutputPR

theorem productPrimaryCode (a b : Address) : indexedNumber (Address.product a b).code=a.code := by
  unfold indexedNumber indexedNumberPR unary
  simp only [runOne,runFirst,runSecond,runPred]
  change (Aperture.Batch.decode (Aperture.Batch.decode ((Address.product a b).code-1)).2).1=a.code
  simp [Address.code,decoded]
theorem productSecondaryCode (a b : Address) : indexedChild (Address.product a b).code=b.code := by
  unfold indexedChild indexedChildPR unary
  simp only [runOne,runSecond,runPred]
  change (Aperture.Batch.decode (Aperture.Batch.decode ((Address.product a b).code-1)).2).2=b.code
  simp [Address.code,decoded]
theorem productOutputCode (a b : Address) : productOutput a.code b.code=(Address.product a b).code := by
  unfold productOutput productOutputPR test
  simp only [runInc,runPair,PR.eval,cons,Fin.cases_zero,Address.code]
  rfl
theorem productOutputComp : Computable₂ productOutput := (Aperture.ComputabilityBridge.binaryPrim _).to_comp

/-- Product positions are ordered in the original primary/secondary
order. The first component of the witness pair acts on the secondary
(left operand) address; the second acts on the primary address. -/
def productMapRuntime (w a : Nat) : Part Nat :=
  (evalIndex w.unpair.2 (indexedNumber a)).bind fun p=>
    (evalIndex w.unpair.1 (indexedChild a)).map (productOutput p)

theorem productMapRuntimePartrec : Partrec₂ productMapRuntime := by
  have h₁ : Partrec (fun q : Nat×Nat=>evalIndex q.1.unpair.2 (indexedNumber q.2)) :=
    evalIndexPartrec.comp (Computable.snd.comp (Computable.unpair.comp Computable.fst)) (indexedNumberComp.comp Computable.snd)
  have h₂ : Partrec (fun q : (Nat×Nat)×Nat=>evalIndex q.1.1.unpair.1 (indexedChild q.1.2)) :=
    evalIndexPartrec.comp (Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp Computable.fst)))
      (indexedChildComp.comp (Computable.snd.comp Computable.fst))
  have h₃ : Computable₂ (fun (q : (Nat×Nat)×Nat) (y : Nat)=>productOutput q.2 y) :=
    (productOutputComp.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂
  exact (Partrec.bind h₁ (Partrec.map h₂ h₃).to₂).to₂

theorem productMapRuntimeCode : ∃ c : RCode,∀ w a,c.eval (Nat.pair w a)=productMapRuntime w a := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp ((Partrec₂.unpaired').mpr productMapRuntimePartrec)
  exact ⟨c,fun w a=>by rw [hc];simp [Nat.unpaired,Nat.unpair_pair]⟩

def productLookupMachine : RCode :=
  applyIndexCode (.comp .right .left) (.comp (unaryMachine indexedNumberPR) .right)
def productApplyMachine : RCode :=
  applyIndexCode (.comp .left (.comp .left .left)) (.comp (unaryMachine indexedChildPR) (.comp .right .left))
def productFinishMachine : RCode :=
  binaryApply (binaryMachine productOutputPR) (.comp .right .left) .right
def productMapMachine : RCode :=
  bindCode productLookupMachine (bindCode productApplyMachine productFinishMachine)
theorem productMapMachineEval (w a : Nat) :
    productMapMachine.eval (Nat.pair w a)=productMapRuntime w a := by
  rw [productMapMachine,bindCodeEval]
  have h₁ : productLookupMachine.eval (Nat.pair w a)=evalIndex w.unpair.2 (indexedNumber a) :=
    applyIndexTotalArgs (evalComp (leftEval _ _) (rightOf w)) (evalComp (rightEval _ _) (unaryMachineEval _ _))
  rw [h₁]
  unfold productMapRuntime
  apply congrArg (Part.bind (evalIndex w.unpair.2 (indexedNumber a)))
  funext p
  rw [bindCodeEval]
  have h₂ : productApplyMachine.eval (Nat.pair (Nat.pair w a) p)=evalIndex w.unpair.1 (indexedChild a) :=
    applyIndexTotalArgs (evalComp (evalComp (leftEval _ _) (leftEval _ _)) (leftOf w)) (evalComp (evalComp (leftEval _ _) (rightEval _ _)) (unaryMachineEval _ _))
  rw [h₂,←Part.bind_some_eq_map]
  apply congrArg (Part.bind (evalIndex w.unpair.1 (indexedChild a)))
  funext y
  exact (binaryApplyTotal (evalComp (leftEval _ _) (rightEval _ _)) (rightEval _ _)).trans (binaryMachineEval _ _ _)

def productWitnessCode (w : Nat) : RCode := productMapMachine.curry w

theorem productWitnessCodeEval (w a : Nat) :
    (productWitnessCode w).eval a=productMapRuntime w a := by
  unfold productWitnessCode
  rw [Nat.Partrec.Code.eval_curry]
  exact productMapMachineEval w a
theorem productWitnessCodePrim : Primrec productWitnessCode :=
  Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const _) Primrec.id

theorem productMapImage {f g : RCode} {a b p q : Address}
    (ha : p.code∈g.eval a.code) (hb : q.code∈f.eval b.code) :
    (Address.product p q).code∈(productWitnessCode (Nat.pair (Encodable.encode f) (Encodable.encode g))).eval (Address.product a b).code := by
  rw [productWitnessCodeEval]
  unfold productMapRuntime
  rw [productPrimaryCode,productSecondaryCode,Nat.unpair_pair,evalIndexCode]
  apply Part.mem_bind ha
  rw [evalIndexCode]
  exact productOutputCode p q ▸ Part.mem_map (productOutput p.code) hb

theorem effectiveProductMap {a b a' b' : Value} {f g : RCode}
    (hf : EffectiveAddressEmbedding a a' f) (hg : EffectiveAddressEmbedding b b' g) :
    EffectiveAddressEmbedding (.product a b) (.product a' b') (productWitnessCode (Nat.pair (Encodable.encode f) (Encodable.encode g))) := by
  let c:=productWitnessCode (Nat.pair (Encodable.encode f) (Encodable.encode g))
  have pick : ∀ x y z : Address,Admits b x → Admits a y → z.code∈c.eval (Address.product x y).code → 
      ∃ p q,Admits b' p ∧ Admits a' q ∧ p.code∈g.eval x.code ∧ q.code∈f.eval y.code ∧ z=Address.product p q := by
    intro x y z hx hy hz
    obtain ⟨p,hp,hp'⟩:=hg.total x hx
    obtain ⟨q,hq,hq'⟩:=hf.total y hy
    exact ⟨p,q,hp,hq,hp',hq',Address.codeInjective (Part.mem_unique hz (productMapImage hp' hq'))⟩
  refine ⟨?_,?_,?_⟩
  · intro x hx
    cases hx with
    | product hx hy =>
      obtain ⟨p,hp,hp'⟩:=hg.total _ hx
      obtain ⟨q,hq,hq'⟩:=hf.total _ hy
      exact ⟨.product p q,.product hp hq,productMapImage hp' hq'⟩
  · intro x x' y y' hx hx' hy hy' e e'
    cases hx with
    | @product _ _ u v hu hv =>
      cases hx' with
      | @product _ _ u' v' hu' hv' =>
        obtain ⟨p,q,hp,hq,hp',hq',rfl⟩ := pick _ _ _ hu hv e
        obtain ⟨p',q',hp₂,hq₂,hp'₂,hq'₂,rfl⟩ := pick _ _ _ hu' hv' e'
        have huEq : u=u'↔p=p' := by
          constructor
          · rintro rfl;exact Address.codeInjective (Part.mem_unique hp' hp'₂)
          · exact hg.injective _ _ _ _ hu hu' hp hp₂ hp' hp'₂
        simp only [Address.before]
        rw [hg.exact _ _ _ _ hu hu' hp hp₂ hp' hp'₂,hf.exact _ _ _ _ hv hv' hq hq₂ hq' hq'₂]
        simp [huEq]
  · intro x x' y y' hx hx' hy hy' e e' h
    cases hx with
    | @product _ _ u v hu hv =>
      cases hx' with
      | @product _ _ u' v' hu' hv' =>
        obtain ⟨p,q,hp,hq,hp',hq',rfl⟩ := pick _ _ _ hu hv e
        obtain ⟨p',q',hp₂,hq₂,hp'₂,hq'₂,rfl⟩ := pick _ _ _ hu' hv' e'
        simp at h ⊢
        exact ⟨hg.injective _ _ _ _ hu hu' hp hp₂ hp' hp'₂ h.1,
          hf.injective _ _ _ _ hv hv' hq hq₂ hq' hq'₂ h.2⟩

#print axioms productWitnessCodePrim
#print axioms effectiveProductMap
end NativeLongAsk.OrderSemantic
