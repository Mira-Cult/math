import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.ActualUniversalWitness
import ArithmeticCoding.PrimitiveOps
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk Denumerable Encodable
open Aperture.ComputabilityBridge.ExplicitCode
open Aperture.ComputabilityBridge.RecursiveReceipt (explicitUniversalMachine explicitUniversalMachineExact)
open Aperture.ComputabilityBridge (evalPair evalComp)

/-- Witness environments use a separate ordinary numerical list
coding on independent partial-recursive code indices. -/
def witnessEnvCode : List Nat→Nat
  | []=>0
  | x::xs=>Nat.pair x (witnessEnvCode xs)+1

def predecessorWitnessCode : RCode := explicitPredecessor
theorem predecessorWitnessCodeEval (n : Nat) : predecessorWitnessCode.eval n=Part.some (n-1) := by
  exact explicitPredecessorEval n

def witnessLookupCode : Nat→RCode
  | 0 => .comp .left predecessorWitnessCode
  | n+1 => .comp (witnessLookupCode n) (.comp .right predecessorWitnessCode)

theorem witnessLookupCodeEval (xs : List Nat) (i x : Nat) (h : xs[i]?=some x) :
    (witnessLookupCode i).eval (witnessEnvCode xs)=Part.some x := by
  induction xs generalizing i with
  | nil=>simp at h
  | cons a xs ih =>
    cases i with
    | zero=>
      simp at h;subst x
      simp only [witnessLookupCode,witnessEnvCode,Nat.Partrec.Code.eval,predecessorWitnessCodeEval,Nat.add_sub_cancel]
      change (Part.some (Nat.pair a (witnessEnvCode xs))).bind (fun n=>Part.some n.unpair.1)=_
      rw [Part.bind_some,Nat.unpair_pair]
    | succ i=>
      simp only [witnessLookupCode,witnessEnvCode,Nat.Partrec.Code.eval,predecessorWitnessCodeEval,Nat.add_sub_cancel]
      change ((Part.some (Nat.pair a (witnessEnvCode xs))).bind (fun n=>Part.some n.unpair.2)).bind (fun n=>(witnessLookupCode i).eval n)=_
      rw [Part.bind_some,Nat.unpair_pair,Part.bind_some]
      exact ih i h

def witnessEnvConsCode : RCode := .comp .succ (.pair .right .left)
theorem witnessEnvConsCodeEval (e d : Nat) :
    witnessEnvConsCode.eval (Nat.pair e d)=Part.some (Nat.pair d e+1) := by
  simp only [witnessEnvConsCode,Nat.Partrec.Code.eval,Nat.unpair_pair,Seq.seq,PFun.coe_val]
  change ((Part.map Nat.pair (Part.some d)).bind (fun y=>Part.map y (Part.some e))).bind (fun n=>Part.some (n+1))=_
  simp [Part.bind_some,Part.map_some]

/-- Closure conversion for a numerical witness computation. The
closure is a real code built by s-m-n, not function-space choice. -/
def witnessClosure (B : RCode) (e : Nat) : RCode :=
  (Nat.Partrec.Code.comp B witnessEnvConsCode).curry e

theorem witnessClosureEval (B : RCode) (e d : Nat) :
    evalIndex (Encodable.encode (witnessClosure B e)) d=B.eval (Nat.pair d e+1) := by
  rw [evalIndexCode]
  simp only [witnessClosure,Nat.Partrec.Code.eval_curry,Nat.Partrec.Code.eval,witnessEnvConsCodeEval]
  change (Part.some (Nat.pair d e+1)).bind (fun n=>B.eval n)=_
  rw [Part.bind_some]

def witnessClosureRuntime (b e : Nat) : Nat := Encodable.encode (witnessClosure (ofNat RCode b) e)

theorem witnessClosureRuntimeComp : Computable₂ witnessClosureRuntime := by
  have h : Computable (fun p : Nat×Nat => witnessClosureRuntime p.1 p.2) :=
    Primrec.encode.to_comp.comp
      (Nat.Partrec.Code.primrec₂_curry.to_comp.comp
        (Nat.Partrec.Code.primrec₂_comp.to_comp.comp ((Computable.ofNat RCode).comp Computable.fst)
          (Computable.const _)) Computable.snd)
  exact h.to₂

theorem witnessClosureRuntimeCode : ∃ c : RCode,∀ b e,c.eval (Nat.pair b e)=Part.some (witnessClosureRuntime b e) := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp ((Partrec₂.unpaired').mpr (show Partrec₂ (fun b e=>Part.some (witnessClosureRuntime b e)) from witnessClosureRuntimeComp))
  exact ⟨c,fun b e=>by rw [hc];simp [Nat.unpaired,Nat.unpair_pair]⟩

def witnessClosureMaker (B : RCode) : RCode :=
  explicitClosureMaker.curry (Encodable.encode B)

theorem witnessClosureMakerEval (B : RCode) (e : Nat) :
    (witnessClosureMaker B).eval e=Part.some (Encodable.encode (witnessClosure B e)) := by
  unfold witnessClosureMaker
  rw [Nat.Partrec.Code.eval_curry]
  simpa [Aperture.ComputabilityBridge.ExplicitCode.witnessClosureRuntime,witnessClosure,witnessEnvConsCode,Aperture.ComputabilityBridge.ExplicitCode.witnessEnvConsCode] using explicitClosureMakerEval (Encodable.encode B) e

def witnessDictionaryCode (D : WitnessDatum) : Nat :=
  Nat.pair (Encodable.encode D.leftWitness) (Encodable.encode D.rightWitness)

def arrowWitnessRuntime (q : Nat) : Nat :=
  Nat.pair (Encodable.encode (composeWitnessCode (ofNat RCode q.unpair.1)))
    (Encodable.encode (composeWitnessCode (ofNat RCode q.unpair.2)))

theorem arrowWitnessRuntimeComp : Computable arrowWitnessRuntime := by
  exact Primrec₂.natPair.to_comp.comp
    (Primrec.encode.to_comp.comp (composeWitnessCodePrim.to_comp.comp ((Computable.ofNat RCode).comp (Computable.fst.comp Computable.unpair))))
    (Primrec.encode.to_comp.comp (composeWitnessCodePrim.to_comp.comp ((Computable.ofNat RCode).comp (Computable.snd.comp Computable.unpair))))

theorem allWitnessRuntimeComp : Computable (fun J : Nat=>
    Nat.pair (Encodable.encode (universalWitnessCode false J)) (Encodable.encode (universalWitnessCode true J))) :=
  Primrec₂.natPair.to_comp.comp
    (Primrec.encode.to_comp.comp (universalWitnessCodePrim false).to_comp)
    (Primrec.encode.to_comp.comp (universalWitnessCodePrim true).to_comp)

theorem totalWitnessCode {f : Nat→Nat} (h : Computable f) :
    ∃ c : RCode,∀ n,c.eval n=Part.some (f n) := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp h)
  exact ⟨c,congrFun hc⟩

def arrowWitnessMaker : RCode :=
  .pair (.comp (curryMaker compIndexMachine) .left) (.comp (curryMaker compIndexMachine) .right)
def allWitnessMaker : RCode :=
  .pair (curryMaker (universalWitnessMakerExplicit false)) (curryMaker (universalWitnessMakerExplicit true))

theorem arrowWitnessMakerEval (q : Nat) : arrowWitnessMaker.eval q=Part.some (arrowWitnessRuntime q) :=
  by simpa [arrowWitnessMaker,arrowWitnessRuntime,composeWitnessCode] using
    evalPair (evalComp (leftOf q) (curryMakerEval compIndexMachine q.unpair.1)) (evalComp (rightOf q) (curryMakerEval compIndexMachine q.unpair.2))

theorem allWitnessMakerEval (J : Nat) :
    allWitnessMaker.eval J=Part.some
      (Nat.pair (Encodable.encode (universalWitnessCode false J)) (Encodable.encode (universalWitnessCode true J))) :=
  evalPair (curryMakerEval _ J) (curryMakerEval _ J)

theorem witnessApplicationCode : ∃ c : RCode,∀ f a,c.eval (Nat.pair f a)=evalIndex f a := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp ((Partrec₂.unpaired').mpr evalIndexPartrec)
  exact ⟨c,fun f a=>by rw [hc];simp [Nat.unpaired,Nat.unpair_pair]⟩

def applyWitnessCode : RCode := explicitUniversalMachine

theorem applyWitnessCodeEval (f a : Nat) : applyWitnessCode.eval (Nat.pair f a)=evalIndex f a :=
  explicitUniversalMachineExact f a

/-- Structural compiler for witnesses of the actual type-level
dictionary. It ignores no higher-kind application: abstraction is
closure conversion and application is real numerical evaluation. -/
def witnessTypeCode : Ty→RCode
  | .var i => witnessLookupCode i
  | .arr _ b => .comp arrowWitnessMaker (witnessTypeCode b)
  | .all _ b => .comp allWitnessMaker (witnessClosureMaker (witnessTypeCode b))
  | .lam _ b => witnessClosureMaker (witnessTypeCode b)
  | .app f a => .comp applyWitnessCode (.pair (witnessTypeCode f) (witnessTypeCode a))

theorem witnessTypeVarEval (xs : List Nat) (i w : Nat) (h : xs[i]?=some w) :
    (witnessTypeCode (.var i)).eval (witnessEnvCode xs)=Part.some w := witnessLookupCodeEval xs i w h

theorem witnessTypeArrowEval (a b : Ty) (e : Nat) {q : Nat}
    (h : q∈(witnessTypeCode b).eval e) :
    arrowWitnessRuntime q ∈ (witnessTypeCode (.arr a b)).eval e := by
  apply Part.mem_bind h
  rw [arrowWitnessMakerEval]
  exact Part.mem_some _

theorem witnessTypeAllEval (k : Kind) (b : Ty) (e : Nat) :
    (witnessTypeCode (.all k b)).eval e=Part.some
      (Nat.pair (Encodable.encode (universalWitnessCode false (Encodable.encode (witnessClosure (witnessTypeCode b) e))))
        (Encodable.encode (universalWitnessCode true (Encodable.encode (witnessClosure (witnessTypeCode b) e))))) := by
  change ((witnessClosureMaker (witnessTypeCode b)).eval e).bind (allWitnessMaker.eval)=_
  rw [witnessClosureMakerEval]
  change (Part.some (Encodable.encode (witnessClosure (witnessTypeCode b) e))).bind (fun x=>allWitnessMaker.eval x)=_
  rw [Part.bind_some,allWitnessMakerEval]

theorem witnessTypeLamEval (k : Kind) (b : Ty) (e : Nat) :
    (witnessTypeCode (.lam k b)).eval e=Part.some (Encodable.encode (witnessClosure (witnessTypeCode b) e)) :=
  witnessClosureMakerEval _ _

theorem witnessTypeAppEval (f a : Ty) (e : Nat) {x y z : Nat}
    (hf : x∈(witnessTypeCode f).eval e) (ha : y∈(witnessTypeCode a).eval e)
    (hz : z∈evalIndex x y) : z∈(witnessTypeCode (.app f a)).eval e := by
  have hxy : Nat.pair x y∈(Nat.Partrec.Code.pair (witnessTypeCode f) (witnessTypeCode a)).eval e := by
    change Nat.pair x y∈Nat.pair <$> (witnessTypeCode f).eval e <*> (witnessTypeCode a).eval e
    change Nat.pair x y∈(((witnessTypeCode f).eval e).map Nat.pair).bind (fun g=>((witnessTypeCode a).eval e).map g)
    exact Part.mem_bind (Part.mem_map Nat.pair hf) (Part.mem_map (Nat.pair x) ha)
  apply Part.mem_bind hxy
  rw [applyWitnessCodeEval]
  exact hz

#print axioms witnessTypeAllEval
#print axioms witnessTypeAppEval
end NativeLongAsk.OrderSemantic
