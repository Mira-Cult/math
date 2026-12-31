import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.WitnessAggregate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderFormation
open Encodable

/-- Fixed, finite tuple of independently certified recursive code
constants. These do not depend on the grade, width, formation, or
semantic position. Passing them as numerical data leaves the compiler
itself executable, including the impredicative dictionary case. -/
structure WitnessCodeConstants where
  predecessor : RCode
  arrow : RCode
  all : RCode
  closure : RCode
  apply : RCode
  termExtend : RCode
  typeExtend : RCode

def actualWitnessConstants : WitnessCodeConstants :=
  ⟨predecessorWitnessCode,arrowWitnessMaker,allWitnessMaker,
    Aperture.ComputabilityBridge.ExplicitCode.explicitClosureMaker,applyWitnessCode,termExtendCode,typeExtendCode⟩

def witnessLookupWith (K : WitnessCodeConstants) : Nat→RCode
  | 0=>.comp .left K.predecessor
  | n+1=>.comp (witnessLookupWith K n) (.comp .right K.predecessor)

def witnessTypeWith (K : WitnessCodeConstants) : Ty→RCode
  | .var i=>witnessLookupWith K i
  | .arr _ b=>.comp K.arrow (witnessTypeWith K b)
  | .all _ b=>.comp K.all (K.closure.curry (Encodable.encode (witnessTypeWith K b)))
  | .lam _ b=>K.closure.curry (Encodable.encode (witnessTypeWith K b))
  | .app f a=>.comp K.apply (.pair (witnessTypeWith K f) (witnessTypeWith K a))

theorem witnessLookupWithExact (n : Nat) : witnessLookupWith actualWitnessConstants n=witnessLookupCode n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [witnessLookupWith,witnessLookupCode,ih];rfl

theorem witnessTypeWithExact (t : Ty) : witnessTypeWith actualWitnessConstants t=witnessTypeCode t := by
  induction t with
  | var i=>exact witnessLookupWithExact i
  | arr a b _ ih=>simp only [witnessTypeWith,witnessTypeCode,ih];rfl
  | all k b ih=>simp only [witnessTypeWith,witnessTypeCode,ih];rfl
  | lam k b ih=>simp only [witnessTypeWith,witnessTypeCode,ih];rfl
  | app f a iff ia=>simp only [witnessTypeWith,witnessTypeCode,iff,ia];rfl

def formationWitnessWith (K : WitnessCodeConstants) (s : Signature) (r : OrderFormation.Shape) :
    ((i : Fin (premises s r).length)→RCode)→RCode :=
  match r with
  | .var i=>fun _=>.comp (witnessLookupWith K i) .right
  | .lam _ _=>fun c=>K.closure.curry (Encodable.encode (Nat.Partrec.Code.comp (c ⟨0,by simp [premises]⟩) K.termExtend))
  | .app _=>fun c=>.comp K.apply (.pair (c ⟨0,by simp [premises]⟩) (c ⟨1,by simp [premises]⟩))
  | .gen _ _=>fun c=>K.closure.curry (Encodable.encode (Nat.Partrec.Code.comp (c ⟨0,by simp [premises]⟩) K.typeExtend))
  | .spec _ _ a=>fun c=>.comp K.apply (.pair (c ⟨0,by simp [premises]⟩) (.comp (witnessTypeWith K a) .left))
  | .conv _=>fun c=>c ⟨0,by simp [premises]⟩

def joinWitnessWith (K : WitnessCodeConstants) (side : Bool) (a : Ty) (p : RCode) : RCode :=
  .comp K.apply (.pair (.comp (if side then .right else .left) (.comp (witnessTypeWith K a) .left)) p)

theorem formationWitnessWithExact (s : Signature) (r : OrderFormation.Shape)
    (c : (i : Fin (premises s r).length)→RCode) :
    formationWitnessWith actualWitnessConstants s r c=formationWitness s r c := by
  cases r with
  | var i=>simp only [formationWitnessWith,formationWitness,variableWitness,witnessLookupWithExact]
  | lam a b=>rfl
  | app a=>rfl
  | gen k b=>rfl
  | spec k b a=>simp only [formationWitnessWith,formationWitness,specializationWitness,applicationWitness,witnessTypeWithExact];rfl
  | conv a=>rfl

theorem joinWitnessWithExact (side : Bool) (a : Ty) (p : RCode) :
    joinWitnessWith actualWitnessConstants side a p=joinWitness side a p := by
  simp only [joinWitnessWith,joinWitness,applicationWitness,witnessTypeWithExact];rfl

/-- Executable witness-enhanced synthesis with fixed numerical code
constants supplied as data. Only the correctness proof checks the
constants, so it is erased by the compiler. -/
def effectiveSemanticAlgebraWith (K : WitnessCodeConstants) (h : K=actualWitnessConstants)
    (g : Nat) : Aggregate.Algebra.{0,0,0,0,0} (formation g) where
  Source := WitnessSource g
  Potential := WitnessPotential g
  source r a := witnessedSourceRule g r a
  potential r p := witnessedPotentialRule g r p
  join := witnessedPotentialJoin g
  Related s t p := FormationRealizes s t.original.term p.original.term
  relatedRule r a p H := ⟨formationWitnessWith K _ r.val (fun i=>(H i).code),by
    rw [h,formationWitnessWithExact]
    exact witnessMajorRule r _ _ _ (fun i=>(a i).valid) (fun i=>(p i).valid) (fun i=>(H i).valid)⟩
  relatedLeft s _ _ q H := ⟨joinWitnessWith K false s.result H.code,by
    rw [h,joinWitnessWithExact]
    exact witnessMajorJoinLeft H.valid q.valid⟩
  relatedRight s _ p _ H := ⟨joinWitnessWith K true s.result H.code,by
    rw [h,joinWitnessWithExact]
    exact witnessMajorJoinRight p.valid H.valid⟩

theorem witnessedWithSynth {K : WitnessCodeConstants} (h : K=actualWitnessConstants) (g b n : Nat) (s : Signature) :
    (effectiveSemanticAlgebraWith K h g).synth b n s=(effectiveSemanticAlgebra g).synth b n s := by
  induction n generalizing s with
  | zero=>rfl
  | succ n ih =>
    simp only [Aggregate.Algebra.synth]
    change Aggregate.fold (witnessedPotentialJoin g s) ((formation g).alternatives b s |>.map ((effectiveSemanticAlgebraWith K h g).candidate ((effectiveSemanticAlgebraWith K h g).synth b n))) =
      Aggregate.fold (witnessedPotentialJoin g s) ((formation g).alternatives b s |>.map ((effectiveSemanticAlgebra g).candidate ((effectiveSemanticAlgebra g).synth b n)))
    congr 1
    apply List.map_congr_left
    intro r hr
    unfold Aggregate.Algebra.candidate
    change (Aggregate.collect (fun i=>(effectiveSemanticAlgebraWith K h g).synth b n ((formation g).premise r i))).map (witnessedPotentialRule g r) =
      (Aggregate.collect (fun i=>(effectiveSemanticAlgebra g).synth b n ((formation g).premise r i))).map (witnessedPotentialRule g r)
    congr 1
    apply congrArg Aggregate.collect
    funext i
    exact ih _

theorem witnessedWithEvaluate {K : WitnessCodeConstants} (h : K=actualWitnessConstants) (g b n : Nat) (s : Signature)
    (d : Aggregate.Derivation (formation g) b n s) :
    (effectiveSemanticAlgebraWith K h g).evaluate b d=(effectiveSemanticAlgebra g).evaluate b d := by
  induction n generalizing s with
  | zero=>exact PEmpty.elim d
  | succ n ih =>
    obtain ⟨i,cs⟩ := d
    simp only [Aggregate.Algebra.evaluate]
    change witnessedSourceRule g ((formation g).alternatives b s |>.get i) (fun j=>(effectiveSemanticAlgebraWith K h g).evaluate b (cs j)) =
      witnessedSourceRule g ((formation g).alternatives b s |>.get i) (fun j=>(effectiveSemanticAlgebra g).evaluate b (cs j))
    congr
    funext j
    exact ih _ _

/-- Exact code carried by the actual bounded derivation and actual
finite-stage join. No model choice enters this computation. -/
def boundedFormationWitness (K : WitnessCodeConstants) (h : K=actualWitnessConstants)
    {g b n : Nat} {s : Signature} (d : Aggregate.Derivation (formation g) b n s) : RCode :=
  let A := effectiveSemanticAlgebraWith K h g
  match e : A.synth b n s with
  | none => False.elim (by
    have hx := A.isPresent_ofDerivation b d
    rw [e] at hx
    contradiction)
  | some p => by
    have w := A.dominate b d
    rw [e] at w
    exact w.code

structure BoundedEffectiveResult {g b n : Nat} {s : Signature}
    (d : Aggregate.Derivation (formation g) b n s) where
  potential : SemanticPotential g s
  generated : (semanticAlgebra g).synth b n s = some potential
  code : RCode
  valid : WitnessMajorizes s ((semanticAlgebra g).evaluateTree d.tree).term potential.term code

/-- The actual stage and code can be computed together, on any
bounded derivation supplied as data. Correctness remains a Prop. -/
def boundedEffectiveResult (K : WitnessCodeConstants) (h : K=actualWitnessConstants)
    {g b n : Nat} {s : Signature} (d : Aggregate.Derivation (formation g) b n s) :
    BoundedEffectiveResult d :=
  let A := effectiveSemanticAlgebraWith K h g
  match e : A.synth b n s with
  | none => False.elim (by
    have hx := A.isPresent_ofDerivation b d
    rw [e] at hx
    contradiction)
  | some p => by
    have w := A.dominate b d
    rw [e] at w
    have he := witnessedSynthOriginal g b n s
    rw [←witnessedWithSynth h,e] at he
    let code : RCode := w.code
    have hv : WitnessMajorizes s (A.evaluate b d).original.term p.original.term code := w.valid
    rw [witnessedWithEvaluate h,(effectiveSemanticAlgebra g).evaluate_tree b d,witnessedEvaluateTreeOriginal] at hv
    exact ⟨p.original,he.symm,code,hv⟩

#print axioms boundedEffectiveResult
#print axioms witnessTypeWithExact
#print axioms formationWitnessWithExact
#print axioms witnessedWithSynth
#print axioms boundedFormationWitness
end NativeLongAsk.OrderSemantic
