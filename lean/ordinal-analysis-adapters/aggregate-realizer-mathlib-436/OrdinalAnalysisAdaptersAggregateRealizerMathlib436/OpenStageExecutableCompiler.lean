import OrdinalAnalysisAdaptersAggregate436.OpenTermSelection
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.ClosedOpenEffective

/-! Computable open-stage output from an exact external finite closed
term. The witness index is computed by the returned machine at
runtime, not selected by a noncomputable operation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis OrderFormation OrderPotential OrderGradedTyping
open NativeLongAsk.TypeDenotation Denumerable Encodable
open Aperture.Bridge Aperture.Code

structure OpenCompiledOutput where
  stage : Nat
  term : Term
  machine : RCode

def openWitnessNumbers : List Nat :=
  witnessedRootNumbers++[Encodable.encode Nat.Partrec.Code.id]

def openWitnessInput : Nat := witnessInput witnessedRootDictionaries openWitnessNumbers

def compileBoundedOpen (g b : Nat) (d : Aggregate.Derivation (formation g) b b openRoot) :
    OpenCompiledOutput :=
  let R := boundedEffectiveResult actualWitnessConstants rfl d
  ⟨b,R.potential.term,applicationWitness (.comp R.code (.const openWitnessInput)) .id⟩

def compileOpenTerm (g : Nat) (t : Term) (h : TreeRep g openRoot (renamedClosedTerm t)) :
    OpenCompiledOutput :=
  compileBoundedOpen g _ (selectOpenTermDerivation g (renamedClosedTerm t) h)

/-- Extending a deterministic partial graph does not change the
admitted-domain embedding. The proof is useful for staged code
application but contains no code selection. -/
theorem embeddingExtend {a b : Value} {f g : RCode} (h : EffectiveAddressEmbedding a b f)
    (ext : ∀ x y,y∈f.eval x→y∈g.eval x) : EffectiveAddressEmbedding a b g := by
  constructor
  · intro x hx
    obtain ⟨y,hy,ev⟩:=h.total x hx
    exact ⟨y,hy,ext _ _ ev⟩
  · intro x x' y y' hx hx' hy hy' ev ev'
    obtain ⟨u,hu,eu⟩:=h.total x hx
    obtain ⟨u',hu',eu'⟩:=h.total x' hx'
    have e: u=y := Address.codeInjective (Part.mem_unique (ext _ _ eu) ev)
    have e':u'=y' := Address.codeInjective (Part.mem_unique (ext _ _ eu') ev')
    exact h.exact x x' y y' hx hx' hy hy' (e ▸ eu) (e' ▸ eu')
  · intro x x' y y' hx hx' hy hy' ev ev' eq
    obtain ⟨u,hu,eu⟩:=h.total x hx
    obtain ⟨u',hu',eu'⟩:=h.total x' hx'
    have e:u=y := Address.codeInjective (Part.mem_unique (ext _ _ eu) ev)
    have e':u'=y' := Address.codeInjective (Part.mem_unique (ext _ _ eu') ev')
    exact h.injective x x' y y' hx hx' hy hy' (e ▸ eu) (e' ▸ eu') eq

theorem fixedWitnessRuntime {c : RCode} {k input : Nat} (hk : k∈c.eval input) :
    ∀ x y,y∈(Nat.Partrec.Code.comp (ofNat RCode k) .id).eval x→
      y∈(applicationWitness (.comp c (.const input)) .id).eval x := by
  intro x y h
  change y∈((Nat.Partrec.Code.id.eval x).bind (ofNat RCode k).eval) at h
  rw [Nat.Partrec.Code.eval_id,Part.bind_some] at h
  apply applicationWitnessEval (u:=k) (v:=x)
  · change k∈((Nat.Partrec.Code.const input).eval x).bind c.eval
    rw [Nat.Partrec.Code.eval_const,Part.bind_some]
    exact hk
  · simp
  · exact h

attribute [local irreducible] boundedEffectiveResult selectOpenTermStage selectOpenTermDerivation

theorem openWitnessRuntimeCorrect {g b n : Nat} {p : SemanticPotential g root} {q : SemanticPotential g openRoot}
    (h : (semanticAlgebra g).synth b b root=some p)
    (hq : (semanticAlgebra g).synth n n openRoot=some q) {c : RCode}
    (major : WitnessMajorizes openRoot (renamedClosedTerm (ordinaryWrap p.term)) q.term c) :
    ∃ v w,openStageTerm g n=some q.term ∧ Eval q.term parameterEnv w ∧
      ParamRel v w ∧ EffectiveAddressEmbedding (potentialValue p) v
        (applicationWitness (.comp c (.const openWitnessInput)) .id) := by
  obtain ⟨v,hv,hr⟩:=renamedClosedEval h
  let C := witnessedRootSpecies++[witnessedI]
  have hc : WitnessContextDenote witnessedRootTypes openRoot.context C :=
    zipAppend witnessedRootContextDenote (.cons witnessedRootI .nil)
  have hw : WitnessRelatedContext C (primitiveEnv++[.zero]) (rootPotentialEnv++[.zero]) openWitnessNumbers :=
    witnessRelatedAppend witnessedRootRelated (.cons (witnessedIrefl ⟨_,.zero⟩) .nil)
  obtain ⟨a,v',k,ha,hv',hk,hrel⟩:=major witnessedRootTypes C (primitiveEnv++[.zero])
    (rootPotentialEnv++[.zero]) (.plus::primitiveEnv) witnessedRootDictionaries openWitnessNumbers witnessedI
    rfl hc witnessedRootI hw (witnessedRootRealized primitiveEnv)
  have ea:=Run.unique ha hv
  rw [ea] at hrel
  have hb : Eval q.term baselineEnv v' := hv'
  obtain ⟨w,hw',r⟩:=Run.paramForward hb (.eval rootEnvRel)
  have ef : EffectiveAddressEmbedding v v' (ofNat RCode k):=hrel.2.2
  have id : EffectiveAddressEmbedding (potentialValue p) v .id := by
    constructor
    · intro a ha;exact ⟨a,ha.forward hr,by simp⟩
    · intro a b x y ha hb hx hy ex ey
      simp at ex ey
      rw [Address.codeInjective ex,Address.codeInjective ey]
    · intro a b x y ha hb hx hy ex ey e
      simp at ex ey
      exact (Address.codeInjective ex).symm.trans (e.trans (Address.codeInjective ey))
  refine ⟨v',w,?_,hw',r,embeddingExtend (id.comp ef) (fixedWitnessRuntime hk)⟩
  unfold openStageTerm
  rw [hq]
  rfl

theorem compileBoundedOpenCorrect {g b n : Nat} {p : SemanticPotential g root}
    (h : (semanticAlgebra g).synth b b root=some p)
    (d : Aggregate.Derivation (formation g) n n openRoot)
    (he : treeTerm d.tree=renamedClosedTerm (ordinaryWrap p.term)) :
    let out:=compileBoundedOpen g n d
    ∃ v w,openStageTerm g out.stage=some out.term ∧ Eval out.term parameterEnv w ∧
      ParamRel v w ∧ EffectiveAddressEmbedding (potentialValue p) v out.machine := by
  let R := boundedEffectiveResult actualWitnessConstants rfl d
  have hm : WitnessMajorizes openRoot (renamedClosedTerm (ordinaryWrap p.term)) R.potential.term R.code := by
    have hh := R.valid
    change WitnessMajorizes openRoot (treeTerm d.tree) R.potential.term R.code at hh
    rw [he] at hh
    exact hh
  exact openWitnessRuntimeCorrect h R.generated hm

theorem compileOpenTermCorrect {g b : Nat} {p : SemanticPotential g root}
    (h : (semanticAlgebra g).synth b b root=some p)
    (hp : TreeRep g openRoot (renamedClosedTerm (ordinaryWrap p.term))) :
    let out:=compileOpenTerm g (ordinaryWrap p.term) hp
    ∃ v w,openStageTerm g out.stage=some out.term ∧ Eval out.term parameterEnv w ∧
      ParamRel v w ∧ EffectiveAddressEmbedding (potentialValue p) v out.machine :=
  compileBoundedOpenCorrect h (selectOpenTermDerivation g _ hp) (selectOpenTermDerivationExact g _ hp)

#print axioms compileOpenTerm
#print axioms compileOpenTermCorrect
end NativeLongAsk.OrderSemantic.OpenAggregate
