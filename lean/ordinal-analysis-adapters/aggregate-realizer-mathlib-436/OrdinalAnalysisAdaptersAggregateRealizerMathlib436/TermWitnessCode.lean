import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.WitnessDictionary
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open Denumerable Encodable NativeLongAsk

def witnessInput (types terms : List Nat) : Nat :=
  Nat.pair (witnessEnvCode types) (witnessEnvCode terms)

def termExtendRuntime (n : Nat) : Nat :=
  let p := (n-1).unpair
  let env := p.2.unpair
  Nat.pair env.1 (Nat.pair p.1 env.2+1)

def typeExtendRuntime (n : Nat) : Nat :=
  let p := (n-1).unpair
  let env := p.2.unpair
  Nat.pair (Nat.pair p.1 env.1+1) env.2

theorem termExtendRuntimeComp : Computable termExtendRuntime := by
  let p : Nat→Nat×Nat := fun n=>(n-1).unpair
  let env : Nat→Nat×Nat := fun n=>(p n).2.unpair
  have pp : Computable p := Computable.unpair.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)).to_comp
  have pe : Computable env := Computable.unpair.comp (Computable.snd.comp pp)
  exact Primrec₂.natPair.to_comp.comp (Computable.fst.comp pe)
    (Primrec.succ.to_comp.comp (Primrec₂.natPair.to_comp.comp (Computable.fst.comp pp) (Computable.snd.comp pe)))

theorem typeExtendRuntimeComp : Computable typeExtendRuntime := by
  let p : Nat→Nat×Nat := fun n=>(n-1).unpair
  let env : Nat→Nat×Nat := fun n=>(p n).2.unpair
  have pp : Computable p := Computable.unpair.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)).to_comp
  have pe : Computable env := Computable.unpair.comp (Computable.snd.comp pp)
  exact Primrec₂.natPair.to_comp.comp
    (Primrec.succ.to_comp.comp (Primrec₂.natPair.to_comp.comp (Computable.fst.comp pp) (Computable.fst.comp pe)))
    (Computable.snd.comp pe)

noncomputable def termExtendCode : RCode := Classical.choose (totalWitnessCode termExtendRuntimeComp)
noncomputable def typeExtendCode : RCode := Classical.choose (totalWitnessCode typeExtendRuntimeComp)

theorem termExtendCodeEval (types terms : List Nat) (u : Nat) :
    termExtendCode.eval (Nat.pair u (witnessInput types terms)+1)=Part.some (witnessInput types (u::terms)) := by
  rw [show termExtendCode.eval _=Part.some (termExtendRuntime _) from Classical.choose_spec (totalWitnessCode termExtendRuntimeComp) _]
  simp [termExtendRuntime,witnessInput,witnessEnvCode,Nat.unpair_pair]

theorem typeExtendCodeEval (types terms : List Nat) (u : Nat) :
    typeExtendCode.eval (Nat.pair u (witnessInput types terms)+1)=Part.some (witnessInput (u::types) terms) := by
  rw [show typeExtendCode.eval _=Part.some (typeExtendRuntime _) from Classical.choose_spec (totalWitnessCode typeExtendRuntimeComp) _]
  simp [typeExtendRuntime,witnessInput,witnessEnvCode,Nat.unpair_pair]

/-- All term witnesses are codes on paired type/term evidence
environments. These constructors are independent of source proof
syntax and act uniformly on supplied evidence. -/
noncomputable def variableWitness (i : Nat) : RCode := .comp (witnessLookupCode i) .right
noncomputable def applicationWitness (f a : RCode) : RCode := .comp applyWitnessCode (.pair f a)
noncomputable def specializationWitness (f : RCode) (a : Ty) : RCode :=
  applicationWitness f (.comp (witnessTypeCode a) .left)
noncomputable def termLambdaWitness (b : RCode) : RCode :=
  witnessClosureMaker (.comp b termExtendCode)
noncomputable def typeLambdaWitness (b : RCode) : RCode :=
  witnessClosureMaker (.comp b typeExtendCode)

noncomputable def joinWitness (side : Bool) (a : Ty) (p : RCode) : RCode :=
  applicationWitness (.comp (if side then .right else .left) (.comp (witnessTypeCode a) .left)) p

theorem variableWitnessEval (types terms : List Nat) (i u : Nat) (h : terms[i]?=some u) :
    (variableWitness i).eval (witnessInput types terms)=Part.some u := by
  change (Part.some (witnessInput types terms).unpair.2).bind (fun n=>(witnessLookupCode i).eval n)=_
  rw [Part.bind_some]
  simp [witnessInput,Nat.unpair_pair,witnessLookupCodeEval _ _ _ h]

theorem applicationWitnessEval {f a : RCode} {e u v z : Nat}
    (hf : u∈f.eval e) (ha : v∈a.eval e) (hz : z∈evalIndex u v) :
    z∈(applicationWitness f a).eval e := by
  have hxy : Nat.pair u v∈(Nat.Partrec.Code.pair f a).eval e := by
    change Nat.pair u v∈((f.eval e).map Nat.pair).bind (fun g=>(a.eval e).map g)
    exact Part.mem_bind (Part.mem_map Nat.pair hf) (Part.mem_map (Nat.pair u) ha)
  apply Part.mem_bind hxy
  rw [applyWitnessCodeEval]
  exact hz

theorem specializationWitnessEval {f : RCode} {a : Ty} {types terms : List Nat} {u v z : Nat}
    (hf : u∈f.eval (witnessInput types terms))
    (ha : v∈(witnessTypeCode a).eval (witnessEnvCode types)) (hz : z∈evalIndex u v) :
    z∈(specializationWitness f a).eval (witnessInput types terms) := by
  apply applicationWitnessEval hf _ hz
  change v∈(Part.some (witnessInput types terms).unpair.1).bind (fun n=>(witnessTypeCode a).eval n)
  rw [Part.bind_some]
  simpa [witnessInput,Nat.unpair_pair] using ha

noncomputable def termLambdaValue (b : RCode) (types terms : List Nat) : Nat :=
  Encodable.encode (witnessClosure (.comp b termExtendCode) (witnessInput types terms))
noncomputable def typeLambdaValue (b : RCode) (types terms : List Nat) : Nat :=
  Encodable.encode (witnessClosure (.comp b typeExtendCode) (witnessInput types terms))

theorem termLambdaWitnessEval (b : RCode) (types terms : List Nat) :
    (termLambdaWitness b).eval (witnessInput types terms)=Part.some (termLambdaValue b types terms) :=
  witnessClosureMakerEval _ _
theorem typeLambdaWitnessEval (b : RCode) (types terms : List Nat) :
    (typeLambdaWitness b).eval (witnessInput types terms)=Part.some (typeLambdaValue b types terms) :=
  witnessClosureMakerEval _ _

theorem termLambdaValueEval (b : RCode) (types terms : List Nat) (u : Nat) :
    evalIndex (termLambdaValue b types terms) u=b.eval (witnessInput types (u::terms)) := by
  unfold termLambdaValue
  rw [witnessClosureEval]
  change ((termExtendCode.eval (Nat.pair u (witnessInput types terms)+1)).bind (fun n=>b.eval n))=_
  rw [termExtendCodeEval,Part.bind_some]

theorem typeLambdaValueEval (b : RCode) (types terms : List Nat) (u : Nat) :
    evalIndex (typeLambdaValue b types terms) u=b.eval (witnessInput (u::types) terms) := by
  unfold typeLambdaValue
  rw [witnessClosureEval]
  change ((typeExtendCode.eval (Nat.pair u (witnessInput types terms)+1)).bind (fun n=>b.eval n))=_
  rw [typeExtendCodeEval,Part.bind_some]

theorem joinWitnessLeftEval {a : Ty} {p : RCode} {types terms : List Nat} {D : WitnessDatum} {w z : Nat}
    (hd : witnessDictionaryCode D∈(witnessTypeCode a).eval (witnessEnvCode types))
    (hp : w∈p.eval (witnessInput types terms)) (hz : z∈D.leftWitness.eval w) :
    z∈(joinWitness false a p).eval (witnessInput types terms) := by
  refine applicationWitnessEval (u:=Encodable.encode D.leftWitness) ?_ hp ?_
  · change Encodable.encode D.leftWitness ∈
      (((Part.some (witnessInput types terms).unpair.1).bind (fun n=>(witnessTypeCode a).eval n)).bind (fun n=>Part.some n.unpair.1))
    rw [Part.bind_some]
    have h : witnessDictionaryCode D∈(witnessTypeCode a).eval (witnessInput types terms).unpair.1 := by
      simpa [witnessInput,Nat.unpair_pair] using hd
    exact Part.mem_bind h (by simp [witnessDictionaryCode,Nat.unpair_pair])
  · rwa [evalIndexCode]

theorem joinWitnessRightEval {a : Ty} {p : RCode} {types terms : List Nat} {D : WitnessDatum} {w z : Nat}
    (hd : witnessDictionaryCode D∈(witnessTypeCode a).eval (witnessEnvCode types))
    (hp : w∈p.eval (witnessInput types terms)) (hz : z∈D.rightWitness.eval w) :
    z∈(joinWitness true a p).eval (witnessInput types terms) := by
  refine applicationWitnessEval (u:=Encodable.encode D.rightWitness) ?_ hp ?_
  · change Encodable.encode D.rightWitness ∈
      (((Part.some (witnessInput types terms).unpair.1).bind (fun n=>(witnessTypeCode a).eval n)).bind (fun n=>Part.some n.unpair.2))
    rw [Part.bind_some]
    have h : witnessDictionaryCode D∈(witnessTypeCode a).eval (witnessInput types terms).unpair.1 := by
      simpa [witnessInput,Nat.unpair_pair] using hd
    exact Part.mem_bind h (by simp [witnessDictionaryCode,Nat.unpair_pair])
  · rwa [evalIndexCode]

#print axioms termLambdaValueEval
#print axioms typeLambdaValueEval
#print axioms joinWitnessLeftEval
end NativeLongAsk.OrderSemantic