import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.EffectiveAddresses
import ArithmeticCodingMathlib.ExplicitCodeProgram
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic
open Aperture.Code Aperture.Bridge
open Aperture.Batch (encode decode decoded)
open Nat.Partrec Denumerable Encodable

abbrev RCode := Nat.Partrec.Code

def evalIndex (w n : Nat) : Part Nat := (ofNat RCode w).eval n
theorem evalIndexCode (c : RCode) (n : Nat) : evalIndex (Encodable.encode c) n=c.eval n := by
  simp [evalIndex]

theorem evalIndexPartrec : Partrec₂ evalIndex :=
  Nat.Partrec.Code.eval_part.comp ((Computable.ofNat RCode).comp Computable.fst) Computable.snd

theorem literalUnaryPrim (p : PR 1) : Primrec (unary p) :=
  (Aperture.ComputabilityBridge.unaryPrim p).of_eq (fun n=>by
    unfold unary
    congr 1
    funext i
    exact Fin.cases rfl (fun j=>j.elim0) i)

def indexedNumberPR : PR 1 := one first (one second (one pred (.proj 0)))
def indexedChildPR : PR 1 := one second (one second (one pred (.proj 0)))
def indexedOutputPR : PR 2 := inc (pair (inc (inc (inc (inc (inc .zero))))) (pair (.proj 0) (.proj 1)))
def indexedNumber : Nat→Nat := unary indexedNumberPR
def indexedChild : Nat→Nat := unary indexedChildPR
def indexedOutput : Nat→Nat→Nat := test indexedOutputPR

theorem indexedNumberCode (n : Nat) (x : Address) :
    indexedNumber (Address.indexed n x).code=n := by
  unfold indexedNumber indexedNumberPR unary
  simp only [runOne,runFirst,runSecond,runPred]
  change (decode (decode ((Address.indexed n x).code - 1)).2).1=n
  simp [Address.code,decoded]

theorem indexedChildCode (n : Nat) (x : Address) :
    indexedChild (Address.indexed n x).code=x.code := by
  unfold indexedChild indexedChildPR unary
  simp only [runOne,runSecond,runPred]
  change (decode (decode ((Address.indexed n x).code - 1)).2).2=x.code
  simp [Address.code,decoded]

theorem indexedOutputCode (n : Nat) (x : Address) :
    indexedOutput n x.code=(Address.indexed n x).code := by
  unfold indexedOutput indexedOutputPR test
  simp only [runPair,runInc,PR.eval,cons,Fin.cases_zero,Address.code]
  rfl

theorem indexedNumberComp : Computable indexedNumber := (literalUnaryPrim _).to_comp
theorem indexedChildComp : Computable indexedChild := (literalUnaryPrim _).to_comp
theorem indexedOutputComp : Computable₂ indexedOutput := (Aperture.ComputabilityBridge.binaryPrim _).to_comp

/-- One fixed partial-recursive procedure on the code of the uniform
branch-witness generator and the structural source address. The
branch-realizer index is obtained by actual code evaluation, rather
than choosing one embedding independently for every natural. -/
def indexedMapRuntime (gen a : Nat) : Part Nat :=
  (evalIndex gen (indexedNumber a)).bind fun k=>
    (evalIndex k (indexedChild a)).map (indexedOutput (indexedNumber a))

theorem indexedMapRuntimePartrec : Partrec₂ indexedMapRuntime := by
  have h₁ : Partrec fun p : Nat×Nat => evalIndex p.1 (indexedNumber p.2) :=
    evalIndexPartrec.comp Computable.fst (indexedNumberComp.comp Computable.snd)
  have h₂ : Partrec fun q : (Nat×Nat)×Nat => evalIndex q.2 (indexedChild q.1.2) :=
    evalIndexPartrec.comp Computable.snd (indexedChildComp.comp (Computable.snd.comp Computable.fst))
  have h₃ : Computable₂ (fun (q : (Nat×Nat)×Nat) (y : Nat)=>indexedOutput (indexedNumber q.1.2) y) :=
    (indexedOutputComp.comp (indexedNumberComp.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))) Computable.snd).to₂
  exact (Partrec.bind h₁ (Partrec.map h₂ h₃).to₂).to₂

theorem indexedRuntimeCode : ∃ c : RCode,∀ gen a,c.eval (Nat.pair gen a)=indexedMapRuntime gen a := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp ((Partrec₂.unpaired').mpr indexedMapRuntimePartrec)
  exact ⟨c,fun gen a=>by rw [hc];simp [Nat.unpaired,Nat.unpair_pair]⟩

theorem indexedRuntimeMaps {gen n : Nat} {c : RCode} {a b : Address}
    (hc : Encodable.encode c ∈ evalIndex gen n) (h : b.code ∈ c.eval a.code) :
    (Address.indexed n b).code ∈ indexedMapRuntime gen (Address.indexed n a).code := by
  unfold indexedMapRuntime
  rw [indexedNumberCode,indexedChildCode]
  apply Part.mem_bind hc
  rw [evalIndexCode]
  exact indexedOutputCode n b ▸ Part.mem_map (indexedOutput n) h

/-- Uniform indexed sum closure with an actual recursive map on
branch evidence. This is precisely the uniformity missing from the
mere pointwise existence of host maps. -/
theorem effectiveIndexedWithCode {c : RCode} {f g : Value} {v w : Nat→Value}
    (hv : ∀ n,Apply f (numeral n) (v n)) (hw : ∀ n,Apply g (numeral n) (w n)) (gen : Nat)
    (hgen : ∀ n,∃ c : RCode, Encodable.encode c ∈ evalIndex gen n ∧ EffectiveAddressEmbedding (v n) (w n) c)
    (ec : ∀ a,c.eval a=indexedMapRuntime gen a) : EffectiveAddressEmbedding (.indexed f) (.indexed g) c := by
  have transfer : ∀ n a,Admits (v n) a→∃ b,Admits (w n) b ∧ (Address.indexed n b).code∈c.eval (Address.indexed n a).code := by
    intro n a ha
    obtain ⟨k,hk,hm⟩ := hgen n
    obtain ⟨b,hb,he⟩ := hm.total a ha
    exact ⟨b,hb,by rw [ec];exact indexedRuntimeMaps hk he⟩
  have transferPair : ∀ n a a',Admits (v n) a→Admits (v n) a'→
      ∃ b b',Admits (w n) b ∧ Admits (w n) b' ∧
        (Address.indexed n b).code ∈ c.eval (Address.indexed n a).code ∧
        (Address.indexed n b').code ∈ c.eval (Address.indexed n a').code ∧
        a.before a'=b.before b' ∧ (b=b'→a=a') := by
    intro n a a' ha ha'
    obtain ⟨k,hk,hm⟩ := hgen n
    obtain ⟨b,hb,he⟩ := hm.total a ha
    obtain ⟨b',hb',he'⟩ := hm.total a' ha'
    exact ⟨b,b',hb,hb',by rw [ec];exact indexedRuntimeMaps hk he,by rw [ec];exact indexedRuntimeMaps hk he',
      hm.exact _ _ _ _ ha ha' hb hb' he he',hm.injective _ _ _ _ ha ha' hb hb' he he'⟩
  refine ⟨?_,?_,?_⟩
  · intro x hx
    cases hx with
    | @indexed _ z n a hza ha =>
      have e := hza.unique (hv n)
      subst z
      obtain ⟨b,hb,hr⟩ := transfer n a ha
      exact ⟨.indexed n b,.indexed (hw n) hb,hr⟩
  · intro x x' y y' hx hx' hy hy' e e'
    cases hx with
    | @indexed _ z n a hz ha =>
      cases hx' with
      | @indexed _ z' m a' hz' ha' =>
        have h₁:=hz.unique (hv n)
        have h₂:=hz'.unique (hv m)
        subst z;subst z'
        by_cases hn:n=m
        · subst m
          obtain ⟨b,b',hb,hb',h,h',he,hi⟩ := transferPair n a a' ha ha'
          have yEq : y=Address.indexed n b := Address.codeInjective (Part.mem_unique e h)
          have yEq' : y'=Address.indexed n b' := Address.codeInjective (Part.mem_unique e' h')
          rw [yEq,yEq']
          simp [Address.before,he]
        · obtain ⟨b,hb,h⟩ := transfer n a ha
          obtain ⟨b',hb',h'⟩ := transfer m a' ha'
          have yEq : y=Address.indexed n b := Address.codeInjective (Part.mem_unique e h)
          have yEq' : y'=Address.indexed m b' := Address.codeInjective (Part.mem_unique e' h')
          rw [yEq,yEq']
          simp [Address.before,hn]
  · intro x x' y y' hx hx' hy hy' e e' ey
    cases hx with
    | @indexed _ z n a hz ha =>
      cases hx' with
      | @indexed _ z' m a' hz' ha' =>
        have h₁:=hz.unique (hv n)
        have h₂:=hz'.unique (hv m)
        subst z;subst z'
        by_cases hn:n=m
        · subst m
          obtain ⟨b,b',hb,hb',h,h',he,hi⟩ := transferPair n a a' ha ha'
          have yEq : y=Address.indexed n b := Address.codeInjective (Part.mem_unique e h)
          have yEq' : y'=Address.indexed n b' := Address.codeInjective (Part.mem_unique e' h')
          rw [yEq,yEq'] at ey
          simp at ey ⊢
          exact hi ey
        · obtain ⟨b,hb,h⟩ := transfer n a ha
          obtain ⟨b',hb',h'⟩ := transfer m a' ha'
          have yEq : y=Address.indexed n b := Address.codeInjective (Part.mem_unique e h)
          have yEq' : y'=Address.indexed m b' := Address.codeInjective (Part.mem_unique e' h')
          rw [yEq,yEq'] at ey
          simp [hn] at ey

/- A single fixed universal code, curried in the actual generator
index. Code generation is primitive recursive in that index. -/
open Aperture.ComputabilityBridge.ExplicitCode
open Aperture.ComputabilityBridge (evalComp leftEval rightEval)

def indexedLookupMachine : RCode :=
  applyIndexCode .left (.comp (unaryMachine indexedNumberPR) .right)
def indexedApplyMachine : RCode :=
  applyIndexCode .right (.comp (unaryMachine indexedChildPR) (.comp .right .left))
def indexedFinishMachine : RCode :=
  binaryApply (binaryMachine indexedOutputPR)
    (.comp (unaryMachine indexedNumberPR) (.comp .right (.comp .left .left))) .right
def indexedRuntimeMachine : RCode :=
  bindCode indexedLookupMachine (bindCode indexedApplyMachine indexedFinishMachine)

theorem indexedRuntimeMachineEval (gen a : Nat) :
    indexedRuntimeMachine.eval (Nat.pair gen a)=indexedMapRuntime gen a := by
  rw [indexedRuntimeMachine,bindCodeEval]
  have h₁ : indexedLookupMachine.eval (Nat.pair gen a)=evalIndex gen (indexedNumber a) :=
    applyIndexTotalArgs (leftEval _ _) (evalComp (rightEval _ _) (unaryMachineEval _ _))
  rw [h₁]
  unfold indexedMapRuntime
  apply congrArg (Part.bind (evalIndex gen (indexedNumber a)))
  funext k
  rw [bindCodeEval]
  have h₂ : indexedApplyMachine.eval (Nat.pair (Nat.pair gen a) k)=evalIndex k (indexedChild a) :=
    applyIndexTotalArgs (rightEval _ _) (evalComp (evalComp (leftEval _ _) (rightEval _ _)) (unaryMachineEval _ _))
  rw [h₂,←Part.bind_some_eq_map]
  apply congrArg (Part.bind (evalIndex k (indexedChild a)))
  funext y
  exact (binaryApplyTotal
    (evalComp (evalComp (evalComp (leftEval _ _) (leftEval _ _)) (rightEval _ _)) (unaryMachineEval _ _))
    (rightEval _ _)).trans (binaryMachineEval _ _ _)

def indexedWitnessCode (gen : Nat) : RCode := indexedRuntimeMachine.curry gen

theorem indexedWitnessCodeEval (gen a : Nat) :
    (indexedWitnessCode gen).eval a=indexedMapRuntime gen a := by
  unfold indexedWitnessCode
  rw [Nat.Partrec.Code.eval_curry]
  exact indexedRuntimeMachineEval gen a

theorem indexedWitnessCodePrim : Primrec indexedWitnessCode :=
  Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const _) Primrec.id

theorem effectiveIndexedUniform {f g : Value} {v w : Nat→Value}
    (hv : ∀ n,Apply f (numeral n) (v n)) (hw : ∀ n,Apply g (numeral n) (w n)) (gen : Nat)
    (hgen : ∀ n,∃ c : RCode, Encodable.encode c ∈ evalIndex gen n ∧ EffectiveAddressEmbedding (v n) (w n) c) :
    EffectiveAddressEmbedding (.indexed f) (.indexed g) (indexedWitnessCode gen) :=
  effectiveIndexedWithCode hv hw gen hgen (indexedWitnessCodeEval gen)

#print axioms indexedMapRuntimePartrec
#print axioms indexedWitnessCodePrim
#print axioms effectiveIndexedUniform
end NativeLongAsk.OrderSemantic
