import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.UniformIndexedWitness
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic
open Denumerable Encodable
open Aperture.ComputabilityBridge.ExplicitCode
open Aperture.ComputabilityBridge (evalPair evalComp leftEval rightEval)
open Aperture.Code Aperture.Bridge
open Aperture.Batch (decoded)

def addressTagPR : PR 1 := one first (one pred (.proj 0))
def addressPayloadPR : PR 1 := one second (one pred (.proj 0))
def addressTaggedPR : PR 2 := inc (pair (.proj 0) (.proj 1))
def addressTag := unary addressTagPR
def addressPayload := unary addressPayloadPR
def addressTagged := test addressTaggedPR

theorem addressTagEval (n : Nat) : addressTag n=(Aperture.Batch.decode (n-1)).1 := by
  unfold addressTag addressTagPR unary
  simp only [runOne,runFirst,runPred]
  rfl
theorem addressPayloadEval (n : Nat) : addressPayload n=(Aperture.Batch.decode (n-1)).2 := by
  unfold addressPayload addressPayloadPR unary
  simp only [runOne,runSecond,runPred]
  rfl
theorem addressTaggedEval (n a : Nat) : addressTagged n a=Aperture.Batch.encode n a+1 := by
  unfold addressTagged addressTaggedPR test
  simp only [runInc,runPair,PR.eval,cons,Fin.cases_zero]
  rfl
theorem addressTagComp : Computable addressTag := (literalUnaryPrim _).to_comp
theorem addressPayloadComp : Computable addressPayload := (literalUnaryPrim _).to_comp
theorem addressTaggedComp : Computable₂ addressTagged := (Aperture.ComputabilityBridge.binaryPrim _).to_comp

def sumMapRuntime (w a : Nat) : Part Nat :=
  (evalIndex (if addressTag a=0 then w.unpair.1 else w.unpair.2) (addressPayload a)).map
    (addressTagged (addressTag a))

theorem sumMapRuntimePartrec : Partrec₂ sumMapRuntime := by
  have hc : Computable (fun p : Nat×Nat=>addressTag p.2==0) :=
    (Primrec.beq.to_comp.comp (addressTagComp.comp Computable.snd) (Computable.const 0))
  have h₁ : Computable (fun p : Nat×Nat=>if addressTag p.2=0 then p.1.unpair.1 else p.1.unpair.2) := by
    have h := Computable.cond hc (Computable.fst.comp (Computable.unpair.comp Computable.fst))
      (Computable.snd.comp (Computable.unpair.comp Computable.fst))
    exact h.of_eq (fun p=>by by_cases e:addressTag p.2=0 <;> simp [e])
  have h : Partrec (fun p : Nat×Nat=>evalIndex (if addressTag p.2=0 then p.1.unpair.1 else p.1.unpair.2) (addressPayload p.2)) :=
    evalIndexPartrec.comp h₁ (addressPayloadComp.comp Computable.snd)
  exact (Partrec.map h (addressTaggedComp.comp (addressTagComp.comp (Computable.snd.comp Computable.fst)) Computable.snd).to₂).to₂

theorem sumMapRuntimeCode : ∃ c : RCode,∀ w a,c.eval (Nat.pair w a)=sumMapRuntime w a := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp ((Partrec₂.unpaired').mpr sumMapRuntimePartrec)
  exact ⟨c,fun w a=>by rw [hc];simp [Nat.unpaired,Nat.unpair_pair]⟩

def sumSelectMachine : RCode :=
  .comp selectZeroMachine (.pair (.comp (unaryMachine addressTagPR) .right)
    (.pair (.comp .left .left) (.comp .right .left)))
def sumApplyMachine : RCode := applyIndexCode sumSelectMachine (.comp (unaryMachine addressPayloadPR) .right)
def sumFinishMachine : RCode :=
  binaryApply (binaryMachine addressTaggedPR) (.comp (unaryMachine addressTagPR) (.comp .right .left)) .right
def sumMapMachine : RCode := bindCode sumApplyMachine sumFinishMachine

theorem sumSelectMachineEval (w a : Nat) :
    sumSelectMachine.eval (Nat.pair w a)=Part.some (if addressTag a=0 then w.unpair.1 else w.unpair.2) := by
  exact evalComp (evalPair (evalComp (rightEval _ _) (unaryMachineEval _ _))
    (evalPair (evalComp (leftEval _ _) (leftOf w)) (evalComp (leftEval _ _) (rightOf w)))) (selectZeroMachineEval _ _ _)

theorem sumMapMachineEval (w a : Nat) :
    sumMapMachine.eval (Nat.pair w a)=sumMapRuntime w a := by
  rw [sumMapMachine,bindCodeEval]
  have h : sumApplyMachine.eval (Nat.pair w a)=evalIndex (if addressTag a=0 then w.unpair.1 else w.unpair.2) (addressPayload a) :=
    applyIndexTotalArgs (sumSelectMachineEval w a) (evalComp (rightEval _ _) (unaryMachineEval _ _))
  rw [h]
  unfold sumMapRuntime
  rw [←Part.bind_some_eq_map]
  congr 1
  funext y
  exact (binaryApplyTotal (evalComp (evalComp (leftEval _ _) (rightEval _ _)) (unaryMachineEval _ _)) (rightEval _ _)).trans
    (binaryMachineEval _ _ _)

def sumWitnessCode (w : Nat) : RCode := sumMapMachine.curry w

theorem sumWitnessCodeEval (w a : Nat) :
    (sumWitnessCode w).eval a=sumMapRuntime w a := by
  unfold sumWitnessCode
  rw [Nat.Partrec.Code.eval_curry]
  exact sumMapMachineEval w a
theorem sumWitnessCodePrim : Primrec sumWitnessCode :=
  Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const _) Primrec.id

theorem sumMapLeft {f g : RCode} {a b : Address} (h : b.code∈f.eval a.code) :
    (Address.left b).code∈(sumWitnessCode (Nat.pair (Encodable.encode f) (Encodable.encode g))).eval (Address.left a).code := by
  rw [sumWitnessCodeEval]
  unfold sumMapRuntime
  simp only [addressTagEval,addressPayloadEval,Address.code,Nat.add_sub_cancel,decoded,Nat.unpair_pair,ite_true,evalIndexCode]
  have h' := Part.mem_map (addressTagged 0) h
  rwa [addressTaggedEval] at h'

theorem sumMapRight {f g : RCode} {a b : Address} (h : b.code∈g.eval a.code) :
    (Address.right b).code∈(sumWitnessCode (Nat.pair (Encodable.encode f) (Encodable.encode g))).eval (Address.right a).code := by
  rw [sumWitnessCodeEval]
  unfold sumMapRuntime
  simp only [addressTagEval,addressPayloadEval,Address.code,Nat.add_sub_cancel,decoded,Nat.unpair_pair,Nat.one_ne_zero,ite_false,evalIndexCode]
  have h' := Part.mem_map (addressTagged 1) h
  rwa [addressTaggedEval] at h'

theorem effectiveSumMap {a b a' b' : Value} {f g : RCode}
    (hf : EffectiveAddressEmbedding a a' f) (hg : EffectiveAddressEmbedding b b' g) :
    EffectiveAddressEmbedding (.add a b) (.add a' b') (sumWitnessCode (Nat.pair (Encodable.encode f) (Encodable.encode g))) := by
  let c:=sumWitnessCode (Nat.pair (Encodable.encode f) (Encodable.encode g))
  have first : ∀ x y : Address,Admits a x→y.code∈c.eval (Address.left x).code→
      ∃ p,Admits a' p ∧ p.code∈f.eval x.code ∧ y=.left p := by
    intro x y hx hy
    obtain ⟨p,hp,hr⟩ := hf.total x hx
    exact ⟨p,hp,hr,Address.codeInjective (Part.mem_unique hy (sumMapLeft (g:=g) hr))⟩
  have second : ∀ x y : Address,Admits b x→y.code∈c.eval (Address.right x).code→
      ∃ p,Admits b' p ∧ p.code∈g.eval x.code ∧ y=.right p := by
    intro x y hx hy
    obtain ⟨p,hp,hr⟩ := hg.total x hx
    exact ⟨p,hp,hr,Address.codeInjective (Part.mem_unique hy (sumMapRight (f:=f) hr))⟩
  refine ⟨?_,?_,?_⟩
  · intro x hx
    cases hx with
    | left hx =>
      obtain ⟨y,hy,hr⟩ := hf.total _ hx
      exact ⟨.left y,.left hy,sumMapLeft hr⟩
    | right hx =>
      obtain ⟨y,hy,hr⟩ := hg.total _ hx
      exact ⟨.right y,.right hy,sumMapRight hr⟩
  · intro x x' y y' hx hx' hy hy' e e'
    cases hx <;> cases hx'
    · obtain ⟨p,hp,hf',rfl⟩ := first _ _ ‹_› e
      obtain ⟨q,hq,hg',rfl⟩ := first _ _ ‹_› e'
      simp only [Address.before]
      exact hf.exact _ _ _ _ ‹_› ‹_› hp hq hf' hg'
    · obtain ⟨p,hp,hf',rfl⟩ := first _ _ ‹_› e
      obtain ⟨q,hq,hg',rfl⟩ := second _ _ ‹_› e'
      simp [Address.before]
    · obtain ⟨p,hp,hf',rfl⟩ := second _ _ ‹_› e
      obtain ⟨q,hq,hg',rfl⟩ := first _ _ ‹_› e'
      simp [Address.before]
    · obtain ⟨p,hp,hf',rfl⟩ := second _ _ ‹_› e
      obtain ⟨q,hq,hg',rfl⟩ := second _ _ ‹_› e'
      simp only [Address.before]
      exact hg.exact _ _ _ _ ‹_› ‹_› hp hq hf' hg'
  · intro x x' y y' hx hx' hy hy' e e' h
    cases hx <;> cases hx'
    · obtain ⟨p,hp,hf',rfl⟩ := first _ _ ‹_› e
      obtain ⟨q,hq,hg',rfl⟩ := first _ _ ‹_› e'
      simp at h ⊢
      exact hf.injective _ _ _ _ ‹_› ‹_› hp hq hf' hg' h
    · obtain ⟨p,hp,hf',rfl⟩ := first _ _ ‹_› e
      obtain ⟨q,hq,hg',rfl⟩ := second _ _ ‹_› e'
      contradiction
    · obtain ⟨p,hp,hf',rfl⟩ := second _ _ ‹_› e
      obtain ⟨q,hq,hg',rfl⟩ := first _ _ ‹_› e'
      contradiction
    · obtain ⟨p,hp,hf',rfl⟩ := second _ _ ‹_› e
      obtain ⟨q,hq,hg',rfl⟩ := second _ _ ‹_› e'
      simp at h ⊢
      exact hg.injective _ _ _ _ ‹_› ‹_› hp hq hf' hg' h

#print axioms sumWitnessCodePrim
#print axioms effectiveSumMap
end NativeLongAsk.OrderSemantic
