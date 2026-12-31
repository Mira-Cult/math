import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.ChurchWitness
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.EffectiveExponentMap
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.EffectiveProductMap
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.WitnessAggregate
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk Denumerable Encodable OrderPotential OrderFormation
open NativeLongAsk.TypeDenotation

theorem totalUnaryCode {f : Nat→Nat} (h : Computable f) : ∃ c : RCode,∀ x,c.eval x=Part.some (f x) := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp (show Partrec (fun x=>Part.some (f x)) from h))
  exact ⟨c,congrFun hc⟩

noncomputable def unaryMaker {f : Nat→Nat} (h : Computable f) : RCode := Classical.choose (totalUnaryCode h)
theorem unaryMakerEval {f : Nat→Nat} (h : Computable f) (x : Nat) :
    (unaryMaker h).eval x=Part.some (f x) := Classical.choose_spec (totalUnaryCode h) x

noncomputable def binaryInner (f : Nat→RCode) (h : Primrec f) (x : Nat) : RCode :=
  (unaryMaker (Primrec.encode.to_comp.comp (h.to_comp.comp Computable.id))).curry x

-- Actual binary constructor map: one numerical constant code produces
-- the curry of a program which maps the second witness to the pair map.
theorem binaryMapCode {f : Nat→RCode} (h : Primrec f) :
    ∃ c : RCode,∀ x y,c.eval (Nat.pair x y)=Part.some (Encodable.encode (f (Nat.pair x y))) :=
  totalUnaryCode (Primrec.encode.to_comp.comp h.to_comp) |>.imp (fun _c hc x y=>hc (Nat.pair x y))

noncomputable def binaryMapInner {f : Nat→RCode} (h : Primrec f) (x : Nat) : RCode :=
  (Classical.choose (binaryMapCode h)).curry x

theorem binaryMapInnerEval {f : Nat→RCode} (h : Primrec f) (x y : Nat) :
    (binaryMapInner h x).eval y=Part.some (Encodable.encode (f (Nat.pair x y))) := by
  unfold binaryMapInner
  rw [Nat.Partrec.Code.eval_curry]
  exact Classical.choose_spec (binaryMapCode h) x y
theorem binaryMapInnerPrim {f : Nat→RCode} (h : Primrec f) : Primrec (binaryMapInner h) :=
  Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const _) Primrec.id

noncomputable def binaryMapOuter {f : Nat→RCode} (h : Primrec f) : RCode :=
  unaryMaker (Primrec.encode.to_comp.comp (binaryMapInnerPrim h).to_comp)

theorem binaryMapOuterEval {f : Nat→RCode} (h : Primrec f) (x : Nat) :
    (binaryMapOuter h).eval x=Part.some (Encodable.encode (binaryMapInner h x)) :=
  unaryMakerEval _ _

open Aperture.ComputabilityBridge.ExplicitCode
open Aperture.ComputabilityBridge (evalComp leftEval rightEval)

def binaryMapInnerFrom (base : RCode) (w : Nat) : RCode := (curryMaker base).curry w
def binaryMapOuterFrom (base : RCode) : RCode := curryMaker (curryMaker base)
theorem binaryMapInnerFromEval (base : RCode) (w u : Nat) :
    (binaryMapInnerFrom base w).eval u=Part.some (Encodable.encode (base.curry (Nat.pair w u))) := by
  rw [binaryMapInnerFrom,Nat.Partrec.Code.eval_curry,curryMakerEval]
theorem binaryMapOuterFromEval (base : RCode) (w : Nat) :
    (binaryMapOuterFrom base).eval w=Part.some (Encodable.encode (binaryMapInnerFrom base w)) :=
  curryMakerEval _ _

theorem witnessedIrefl {a : Value} (h : Isem.sourceOK a) :
    witnessedI.rel a a (Encodable.encode Nat.Partrec.Code.id) := by
  change effectiveGroundRel a a _
  exact ⟨h,h,by simpa using EffectiveAddressEmbedding.identity a⟩

theorem witnessedPlusRelated :
    (witnessedI.arrow (witnessedI.arrow witnessedI)).rel .plus .plus
      (Encodable.encode (binaryMapOuterFrom sumMapMachine)) := by
  refine ⟨plusOK,plusOK,?_⟩
  intro a c w ac
  refine ⟨_,_,Encodable.encode (binaryMapInnerFrom sumMapMachine w),.plus _,.plus _,?_,plusPartialOK a ac.1,plusPartialOK c ac.2.1,?_⟩
  · rw [evalIndexCode,binaryMapOuterFromEval];exact Part.mem_some _
  · intro b d u bd
    change effectiveGroundRel a c w at ac
    change effectiveGroundRel b d u at bd
    obtain ⟨⟨A,ma⟩,⟨C,mc⟩,he⟩ := ac
    obtain ⟨⟨B,mb⟩,⟨D,md⟩,hf⟩ := bd
    refine ⟨_,_,Encodable.encode (sumWitnessCode (Nat.pair w u)),.plusLeft _ _,.plusLeft _ _,?_,?_⟩
    · rw [evalIndexCode,binaryMapInnerFromEval];exact Part.mem_some _
    · change effectiveGroundRel _ _ _
      exact ⟨⟨_,.add ma mb⟩,⟨_,.add mc md⟩,by simpa using effectiveSumMap he hf⟩

theorem witnessedTimesRelated :
    (witnessedI.arrow (witnessedI.arrow witnessedI)).rel .times .times
      (Encodable.encode (binaryMapOuterFrom productMapMachine)) := by
  refine ⟨timesOK,timesOK,?_⟩
  intro a c w ac
  refine ⟨_,_,Encodable.encode (binaryMapInnerFrom productMapMachine w),.times _,.times _,?_,timesPartialOK a ac.1,timesPartialOK c ac.2.1,?_⟩
  · rw [evalIndexCode,binaryMapOuterFromEval];exact Part.mem_some _
  · intro b d u bd
    change effectiveGroundRel a c w at ac
    change effectiveGroundRel b d u at bd
    obtain ⟨⟨A,ma⟩,⟨C,mc⟩,he⟩ := ac
    obtain ⟨⟨B,mb⟩,⟨D,md⟩,hf⟩ := bd
    refine ⟨_,_,Encodable.encode (productWitnessCode (Nat.pair w u)),.timesLeft _ _,.timesLeft _ _,?_,?_⟩
    · rw [evalIndexCode,binaryMapInnerFromEval];exact Part.mem_some _
    · change effectiveGroundRel _ _ _
      exact ⟨⟨_,.product ma mb⟩,⟨_,.product mc md⟩,by simpa using effectiveProductMap he hf⟩

def powerWitness : RCode := curryMaker expMapMachine
theorem powerWitnessEval (w : Nat) : powerWitness.eval w=Part.some (Encodable.encode (expWitnessCode w)) :=
  curryMakerEval _ _

theorem witnessedPowerRelated : (witnessedI.arrow witnessedI).rel .power .power (Encodable.encode powerWitness) := by
  refine ⟨powerOK,powerOK,?_⟩
  intro a b w h
  change effectiveGroundRel a b w at h
  obtain ⟨⟨A,ha⟩,⟨B,hb⟩,he⟩ := h
  refine ⟨_,_,Encodable.encode (expWitnessCode w),.power _,.power _,?_,?_⟩
  · rw [evalIndexCode,powerWitnessEval];exact Part.mem_some _
  · change effectiveGroundRel _ _ _
    exact ⟨⟨_,.exp ha⟩,⟨_,.exp hb⟩,by simpa using effectiveExponentMap he⟩

theorem sumGenRuntimeCode : ∃ c : RCode,∀ w n,c.eval (Nat.pair w n)=evalIndex w (numeralWitness n) := by
  have h : Partrec₂ (fun w n=>evalIndex w (numeralWitness n)) :=
    (evalIndexPartrec.comp Computable.fst (numeralWitnessPrim.to_comp.comp Computable.snd)).to₂
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp ((Partrec₂.unpaired').mpr h)
  exact ⟨c,fun w n=>by rw [hc];simp [Nat.unpaired,Nat.unpair_pair]⟩

def sumGeneratorMachine : RCode := applyIndexCode .left (.comp numeralWitnessMachine .right)
def sumGeneratorCode (w : Nat) : RCode := sumGeneratorMachine.curry w
theorem sumGeneratorEval (w n : Nat) :
    (sumGeneratorCode w).eval n=evalIndex w (numeralWitness n) := by
  unfold sumGeneratorCode
  rw [Nat.Partrec.Code.eval_curry,sumGeneratorMachine]
  exact applyIndexTotalArgs (leftEval _ _) (evalComp (rightEval _ _) (numeralWitnessMachineEval _))
theorem sumGeneratorCodePrim : Primrec sumGeneratorCode :=
  Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const _) Primrec.id

def sumRootWitness : RCode := .comp (curryMaker indexedRuntimeMachine) (curryMaker sumGeneratorMachine)
theorem sumRootWitnessEval (w : Nat) :
    sumRootWitness.eval w=Part.some (Encodable.encode (indexedWitnessCode (Encodable.encode (sumGeneratorCode w)))) :=
  evalComp (curryMakerEval _ _) (curryMakerEval _ _)

theorem witnessedSumSource : ((witnessedN.arrow witnessedI).arrow witnessedI).sourceOK .sum := by
  intro f hf
  have h := fun n=>hf (numeral n) (witnessedNumeralSource n)
  let v : Nat→Value := fun n=>Classical.choose (h n)
  have hr : ∀ n,Apply f (numeral n) (v n) := fun n=>(Classical.choose_spec (h n)).1
  have ok : ∀ n,∃ A,Meaning (v n) A := fun n=>(Classical.choose_spec (h n)).2
  exact ⟨_,.sum _,_,.indexed hr (fun n=>Classical.choose_spec (ok n))⟩

theorem witnessedSumTarget : ((witnessedN.arrow witnessedI).arrow witnessedI).targetOK rootSumPotential := by
  intro f hf
  have h := fun n=>hf (numeralLift n (f::primitiveEnv)) (witnessedNumeralLiftTarget n _)
  let v : Nat→Value := fun n=>Classical.choose (h n)
  have hr : ∀ n,Apply (sumIndexer f) (numeral n) (v n) :=
    fun n=>indexerRun (Classical.choose_spec (h n)).1
  have ok : ∀ n,∃ A,Meaning (v n) A := fun n=>(Classical.choose_spec (h n)).2
  exact ⟨_,sumPotentialRun f,_,.indexed hr (fun n=>Classical.choose_spec (ok n))⟩

theorem witnessedSumRelated : ((witnessedN.arrow witnessedI).arrow witnessedI).rel .sum rootSumPotential (Encodable.encode sumRootWitness) := by
  refine ⟨witnessedSumSource,witnessedSumTarget,?_⟩
  intro f p w h
  have hs := fun n=>h.2.2 (numeral n) (numeralLift n (p::primitiveEnv)) (numeralWitness n) (witnessedNumeralLiftRelated n _)
  let a := fun n=>Classical.choose (hs n)
  let b := fun n=>Classical.choose (Classical.choose_spec (hs n))
  let u := fun n=>Classical.choose (Classical.choose_spec (Classical.choose_spec (hs n)))
  have hv := fun n=>Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hs n)))
  have ev : ∀ n,Apply f (numeral n) (a n) := fun n=>(hv n).1
  have ev' : ∀ n,Apply (sumIndexer p) (numeral n) (b n) := fun n=>indexerRun (hv n).2.1
  have hr : ∀ n,effectiveGroundRel (a n) (b n) (u n) := fun n=>(hv n).2.2.2
  let A := fun n=>Classical.choose (hr n).1
  let B := fun n=>Classical.choose (hr n).2.1
  have ma : ∀ n,Meaning (a n) (A n) := fun n=>Classical.choose_spec (hr n).1
  have mb : ∀ n,Meaning (b n) (B n) := fun n=>Classical.choose_spec (hr n).2.1
  let gen := Encodable.encode (sumGeneratorCode w)
  have hgen : ∀ n,∃ c : RCode,Encodable.encode c∈evalIndex gen n ∧ EffectiveAddressEmbedding (a n) (b n) c := by
    intro n
    refine ⟨ofNat RCode (u n),?_,(hr n).2.2⟩
    change Encodable.encode (ofNat RCode (u n))∈evalIndex (Encodable.encode (sumGeneratorCode w)) n
    rw [evalIndexCode,sumGeneratorEval]
    simpa [u] using (hv n).2.2.1
  refine ⟨_,_,Encodable.encode (indexedWitnessCode gen),.sum _,sumPotentialRun p,?_,?_⟩
  · rw [evalIndexCode,sumRootWitnessEval];exact Part.mem_some _
  · change effectiveGroundRel _ _ _
    exact ⟨⟨_,.indexed ev ma⟩,⟨_,.indexed ev' mb⟩,by simpa using effectiveIndexedUniform ev ev' gen hgen⟩

#print axioms witnessedPlusRelated
#print axioms witnessedTimesRelated
#print axioms witnessedPowerRelated
#print axioms witnessedSumRelated
end NativeLongAsk.OrderSemantic
