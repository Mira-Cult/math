import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.WitnessSpecies
import OrdinalAnalysisAdaptersAggregate436.RootPrimitives
import ArithmeticCodingMathlib.ExplicitCodeProgram
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk Denumerable Encodable OrderPotential
open Aperture.ComputabilityBridge.ExplicitCode
open Aperture.ComputabilityBridge (evalComp evalPair leftEval rightEval)

noncomputable def witnessedI : WitnessSpecies := effectiveGround.species
def witnessedCBody (S : WitnessSpecies) : WitnessSpecies := (S.arrow S).arrow (S.arrow S)
def witnessedN : WitnessSpecies := WitnessSpecies.universal .star witnessedCBody

/-- Iteration of genuine recursive argument evidence; the numerical
count is an input to one interpreter, not an indexed choice of
arbitrary existential witnesses. -/
def iterateEvidence (w : Nat) : Nat → Nat → Part Nat
  | 0,u=>Part.some u
  | n+1,u=>(iterateEvidence w n u).bind (fun a=>evalIndex w a)

theorem iterateEvidencePartrec :
    Partrec (fun p : (Nat×Nat)×Nat=>iterateEvidence p.1.1 p.1.2 p.2) := by
  have h : Partrec (fun p : (Nat×Nat)×Nat =>
    p.1.2.rec (Part.some p.2) (fun n ih=>ih.bind (fun a=>evalIndex p.1.1 a))) :=
    Partrec.nat_rec (Computable.snd.comp Computable.fst)
      (Partrec.some.comp Computable.snd)
      (evalIndexPartrec.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.snd)).to₂
  exact h.of_eq (fun p=>by
    obtain ⟨⟨w,n⟩,u⟩:=p
    induction n with
    | zero=>rfl
    | succ n ih=>simp only [iterateEvidence,ih])

theorem iterateEvidencePacked : Partrec₂ (fun (p a : Nat)=>iterateEvidence p.unpair.1 p.unpair.2 a) :=
  ((iterateEvidencePartrec).comp ((Computable.unpair.comp Computable.fst).pair Computable.snd)).to₂

theorem iterateEvidenceRuntimeCode : ∃ c : RCode,∀ w n u,
    c.eval (Nat.pair (Nat.pair w n) u)=iterateEvidence w n u := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp ((Partrec₂.unpaired').mpr iterateEvidencePacked)
  exact ⟨c,fun w n u=>by rw [hc];simp [Nat.unpaired,Nat.unpair_pair]⟩

def iterateStepMachine : RCode := applyIndexCode (.comp .left .left) (.comp .right .right)
def iterateLoopMachine : RCode := .prec .right iterateStepMachine
def iterateEvidenceMachine : RCode :=
  .comp iterateLoopMachine (.pair (.pair (.comp .left .left) .right) (.comp .right .left))

theorem iterateLoopMachineEval (w n u : Nat) :
    iterateLoopMachine.eval (Nat.pair (Nat.pair w u) n)=iterateEvidence w n u := by
  induction n with
  | zero=>
    rw [iterateLoopMachine,Nat.Partrec.Code.eval_prec_zero,iterateEvidence]
    exact rightEval _ _
  | succ n ih =>
    unfold iterateLoopMachine
    rw [Nat.Partrec.Code.eval_prec_succ,show (Nat.Partrec.Code.prec .right iterateStepMachine).eval (Nat.pair (Nat.pair w u) n)=iterateEvidence w n u from ih]
    change (iterateEvidence w n u).bind (fun a=>iterateStepMachine.eval (Nat.pair (Nat.pair w u) (Nat.pair n a)))=_
    rw [iterateEvidence]
    apply congrArg (Part.bind (iterateEvidence w n u))
    funext a
    exact applyIndexTotalArgs (evalComp (leftEval _ _) (leftEval _ _)) (evalComp (rightEval _ _) (rightEval _ _))

theorem iterateEvidenceMachineEval (w n u : Nat) :
    iterateEvidenceMachine.eval (Nat.pair (Nat.pair w n) u)=iterateEvidence w n u := by
  change ((Nat.Partrec.Code.pair (.pair (.comp .left .left) .right) (.comp .right .left)).eval _).bind iterateLoopMachine.eval=_
  rw [evalPair (evalPair (evalComp (leftEval _ _) (leftEval _ _)) (rightEval _ _)) (evalComp (leftEval _ _) (rightEval _ _)),Part.bind_some]
  exact iterateLoopMachineEval w n u

def numeralStepWitness (n w : Nat) : RCode :=
  iterateEvidenceMachine.curry (Nat.pair w n)

theorem numeralStepWitnessEval (n w u : Nat) :
    (numeralStepWitness n w).eval u=iterateEvidence w n u := by
  unfold numeralStepWitness
  rw [Nat.Partrec.Code.eval_curry]
  exact iterateEvidenceMachineEval w n u

theorem numeralStepWitnessPrim : Primrec₂ numeralStepWitness :=
  Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const _) (Primrec₂.natPair.comp Primrec.snd Primrec.fst)

theorem numeralSpecWitnessRuntimeCode : ∃ c : RCode,∀ n w,
    c.eval (Nat.pair n w)=Part.some (Encodable.encode (numeralStepWitness n w)) := by
  have h : Computable₂ (fun n w=>Encodable.encode (numeralStepWitness n w)) :=
    Primrec.encode.to_comp.comp₂ numeralStepWitnessPrim.to_comp
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp ((Partrec₂.unpaired').mpr (show Partrec₂ (fun n w=>Part.some (Encodable.encode (numeralStepWitness n w))) from h))
  exact ⟨c,fun n w=>by rw [hc];simp [Nat.unpaired,Nat.unpair_pair]⟩

def numeralSpecRuntimeMachine : RCode := .comp (curryMaker iterateEvidenceMachine) (.pair .right .left)
def numeralSpecWitness (n : Nat) : RCode := numeralSpecRuntimeMachine.curry n
theorem numeralSpecWitnessEval (n w : Nat) :
    (numeralSpecWitness n).eval w=Part.some (Encodable.encode (numeralStepWitness n w)) := by
  unfold numeralSpecWitness
  rw [Nat.Partrec.Code.eval_curry]
  exact evalComp (evalPair (rightEval _ _) (leftEval _ _)) (curryMakerEval _ _)

theorem numeralSpecWitnessPrim : Primrec numeralSpecWitness :=
  Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const _) Primrec.id

def numeralWitness (n : Nat) : Nat :=
  Encodable.encode (Nat.Partrec.Code.const (Encodable.encode (numeralSpecWitness n)))

theorem numeralWitnessPrim : Primrec numeralWitness :=
  Primrec.encode.comp (Nat.Partrec.Code.primrec_const.comp (Primrec.encode.comp numeralSpecWitnessPrim))
def numeralWitnessMachine : RCode := .comp constIndexMachine (curryMaker numeralSpecRuntimeMachine)
theorem numeralWitnessMachineEval (n : Nat) :
    numeralWitnessMachine.eval n=Part.some (numeralWitness n) :=
  evalComp (curryMakerEval _ _) (constIndexEval _)

theorem numeralWitnessEval (n u : Nat) : evalIndex (numeralWitness n) u=Part.some (Encodable.encode (numeralSpecWitness n)) := by
  unfold numeralWitness
  rw [evalIndexCode,Nat.Partrec.Code.eval_const]

theorem witnessedIterateSource {S : WitnessSpecies} {f x : Value}
    (hf : (S.arrow S).sourceOK f) (hx : S.sourceOK x) (n : Nat) :
    ∃ y,Eval (iterateBody n) [x,f] y ∧ S.sourceOK y := by
  induction n with
  | zero=>exact ⟨x,.var rfl,hx⟩
  | succ n ih=>obtain ⟨a,ha,oka⟩:=ih;obtain ⟨b,hb,okb⟩:=hf a oka;exact ⟨b,.app (.var rfl) ha hb,okb⟩
theorem witnessedIterateTarget {S : WitnessSpecies} {f x : Value}
    (hf : (S.arrow S).targetOK f) (hx : S.targetOK x) (n : Nat) :
    ∃ y,Eval (iterateBody n) [x,f] y ∧ S.targetOK y := by
  induction n with
  | zero=>exact ⟨x,.var rfl,hx⟩
  | succ n ih=>obtain ⟨a,ha,oka⟩:=ih;obtain ⟨b,hb,okb⟩:=hf a oka;exact ⟨b,.app (.var rfl) ha hb,okb⟩

theorem witnessedIterateRelated {S : WitnessSpecies} {f g x y : Value} {w u : Nat}
    (hf : (S.arrow S).rel f g w) (hx : S.rel x y u) (n : Nat) :
    ∃ a b z,Eval (iterateBody n) [x,f] a ∧ Eval (iterateBody n) [y,g] b ∧
      z∈iterateEvidence w n u ∧ S.rel a b z := by
  induction n with
  | zero=>exact ⟨x,y,u,.var rfl,.var rfl,Part.mem_some _,hx⟩
  | succ n ih =>
    obtain ⟨a,b,z,ha,hb,hz,hab⟩ := ih
    obtain ⟨c,d,z',hc,hd,hz',ok⟩ := hf.2.2 a b z hab
    exact ⟨c,d,z',.app (.var rfl) ha hc,.app (.var rfl) hb hd,Part.mem_bind hz hz',ok⟩

theorem witnessedNumeralSpecSource (S : WitnessSpecies) (n : Nat) :
    (witnessedCBody S).sourceOK (numeralSpec n) := by
  intro f hf
  refine ⟨_,numeralStepRun _ _,?_⟩
  intro x hx
  obtain ⟨y,hy,ok⟩ := witnessedIterateSource hf hx n
  exact ⟨y,.closure hy,ok⟩

theorem witnessedNumeralSpecTarget (S : WitnessSpecies) (n : Nat) :
    (witnessedCBody S).targetOK (numeralSpec n) := by
  intro f hf
  refine ⟨_,numeralStepRun _ _,?_⟩
  intro x hx
  obtain ⟨y,hy,ok⟩ := witnessedIterateTarget hf hx n
  exact ⟨y,.closure hy,ok⟩

theorem witnessedNumeralSpecRelated (S : WitnessSpecies) (n : Nat) :
    (witnessedCBody S).rel (numeralSpec n) (numeralSpec n) (Encodable.encode (numeralSpecWitness n)) := by
  refine ⟨witnessedNumeralSpecSource S n,witnessedNumeralSpecTarget S n,?_⟩
  intro f g w hf
  refine ⟨_,_,Encodable.encode (numeralStepWitness n w),numeralStepRun _ _,numeralStepRun _ _,?_,?_,?_,?_⟩
  · rw [evalIndexCode,numeralSpecWitnessEval];exact Part.mem_some _
  · intro x hx
    obtain ⟨y,hy,ok⟩ := witnessedIterateSource hf.1 hx n
    exact ⟨y,.closure hy,ok⟩
  · intro x hx
    obtain ⟨y,hy,ok⟩ := witnessedIterateTarget hf.2.1 hx n
    exact ⟨y,.closure hy,ok⟩
  · intro x y u hxy
    obtain ⟨a,b,z,ha,hb,hz,ok⟩ := witnessedIterateRelated hf hxy n
    exact ⟨a,b,z,.closure ha,.closure hb,by rw [evalIndexCode,numeralStepWitnessEval];exact hz,ok⟩

theorem witnessedNumeralSource (n : Nat) : witnessedN.sourceOK (numeral n) :=
  fun x=>⟨_,numeralSpecialize n,witnessedNumeralSpecSource x.val.1 n⟩
theorem witnessedNumeralLiftTarget (n : Nat) (e : List Value) : witnessedN.targetOK (numeralLift n e) :=
  fun x=>⟨_,_,numeralLiftSpecialize n e,numeralLiftApply n e x.val.2.1,witnessedNumeralSpecTarget x.val.1 n⟩

theorem witnessedNumeralLiftRelated (n : Nat) (e : List Value) :
    witnessedN.rel (numeral n) (numeralLift n e) (numeralWitness n) :=
  ⟨witnessedNumeralSource n,witnessedNumeralLiftTarget n e,
    fun x=>⟨_,_,_,Encodable.encode (numeralSpecWitness n),numeralSpecialize n,numeralLiftSpecialize n e,
      numeralLiftApply n e x.val.2.1,by rw [numeralWitnessEval];exact Part.mem_some _,witnessedNumeralSpecRelated x.val.1 n⟩⟩

#print axioms iterateEvidencePartrec
#print axioms numeralWitnessPrim
#print axioms witnessedNumeralLiftRelated
end NativeLongAsk.OrderSemantic
