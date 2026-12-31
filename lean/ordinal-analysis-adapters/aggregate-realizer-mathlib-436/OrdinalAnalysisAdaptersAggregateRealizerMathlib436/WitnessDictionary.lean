import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.WitnessSpecies
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrderPotential Denumerable Encodable
open NativeLongAsk.TypeDenotation

/-- Correctness of the structural numerical witness compiler at every
finite kind. The very same actual dictionary term is evaluated.
Higher abstraction supplies a single code closure; higher application
executes it on the supplied evidence, and universal branches use
one uniformly recursive dictionary generator. -/
theorem WDenote.dictionary {e : WitnessTypeEnv} {t : Ty} {S : Any effectiveTypeAlgebra}
    (h : WDenote e t S) {d : List Value} {w : List Nat} (he : WitnessRealizingEnv e d w) :
    ∃ v z,Eval (joinTerm t) d v ∧ z∈(witnessTypeCode t).eval (witnessEnvCode w) ∧ WitnessRealizes S.1 S.2 v z := by
  induction h generalizing d w with
  | var h =>
    obtain ⟨v,z,hv,hz,hr⟩ := he.lookup h
    exact ⟨v,z,.var hv,by rw [witnessTypeVarEval _ _ _ hz];exact Part.mem_some _,hr⟩
  | @arr e a b A B hA hB ia ib =>
    obtain ⟨da,za,hda,hza,ra⟩ := ia he
    obtain ⟨db,zb,hdb,hzb,rb⟩ := ib he
    change A.Implements da za at ra
    change B.Implements db zb at rb
    obtain ⟨PA,hPA,ePA,sPA,wPA⟩ := ra
    obtain ⟨PB,hPB,ePB,sPB,wPB⟩ := rb
    have hb : Eval (joinTerm b) d PB.dict := ePB.symm ▸ hdb
    let P := effectiveActualArrow PA PB sPB a b d hb
    have eq : arrowWitnessRuntime zb=witnessDictionaryCode P := by
      rw [←wPB]
      simp [arrowWitnessRuntime,witnessDictionaryCode,P,effectiveActualArrow,Nat.unpair_pair]
    refine ⟨P.dict,witnessDictionaryCode P,actualArrowEval _ _ _,?_,?_⟩
    · rw [←eq];exact witnessTypeArrowEval a b (witnessEnvCode w) hzb
    · exact ⟨P,by rw [effectiveActualArrowSpecies,hPA,hPB];rfl,rfl,effectiveActualArrowStable sPB a b d hb,rfl⟩
  | @all e k b F h ih =>
    have hx (x : WitnessAdmitted k) : ∃ P : WitnessDatum,
        Eval (joinTerm b) (x.val.2.1::d) P.dict ∧
        witnessDictionaryCode P∈(witnessTypeCode b).eval (witnessEnvCode (x.val.2.2::w)) ∧
        P.species=F x.val.1 ∧ WitnessStable P := by
      obtain ⟨v,z,hv,hz,hr⟩ := ih x.val.1 (.cons x.property he)
      change (F x.val.1).Implements v z at hr
      obtain ⟨P,hP,eP,sP,wP⟩ := hr
      exact ⟨P,eP.symm ▸ hv,wP.symm ▸ hz,hP,sP⟩
    let P : WitnessAdmitted k→WitnessDatum := fun x=>Classical.choose (hx x)
    have hP : ∀ x,(P x).species=F x.val.1 := fun x=>(Classical.choose_spec (hx x)).2.2.1
    have st : ∀ x,True → WitnessStable (P x) := fun x _=>(Classical.choose_spec (hx x)).2.2.2
    have prod : ActualWitnessProducer (fun _ : WitnessAdmitted k=>True) (fun x=>x.val.2.1) P b d :=
      fun x _=>(Classical.choose_spec (hx x)).1
    let J := Encodable.encode (witnessClosure (witnessTypeCode b) (witnessEnvCode w))
    have hJ : DictionaryWitnessProducer (fun _ : WitnessAdmitted k=>True) (fun x=>x.val.2.2) P J := by
      intro x _
      have hz := (Classical.choose_spec (hx x)).2.1
      change witnessDictionaryCode (P x)∈evalIndex J x.val.2.2
      rw [show evalIndex J x.val.2.2=(witnessTypeCode b).eval (Nat.pair x.val.2.2 (witnessEnvCode w)+1) from witnessClosureEval _ _ _]
      exact hz
    let Q := effectiveActualUniversal (fun _ : WitnessAdmitted k=>True) (fun x=>x.val.2.1) (fun x=>x.val.2.2) P st k b d J prod hJ
    refine ⟨Q.dict,witnessDictionaryCode Q,actualUniversalEval _ _ _,?_,?_⟩
    · rw [witnessTypeAllEval]
      exact Part.mem_some _
    · exact ⟨Q,effectiveActualUniversalSpecies k F b d P hP st J prod hJ,rfl,effectiveActualUniversalStable _ _ _ _ _ _ _ _ _ _ _,rfl⟩
  | @lam e k l b F h ih =>
    let z := Encodable.encode (witnessClosure (witnessTypeCode b) (witnessEnvCode w))
    refine ⟨.poly (.lam (dict k (.var 0)) (joinTerm b)) d,z,.gen _ _ _,by rw [witnessTypeLamEval];exact Part.mem_some _,?_⟩
    intro S v u hv
    obtain ⟨r,wr,hr,hw,rr⟩ := ih S (.cons hv he)
    refine ⟨.closure (joinTerm b) d,r,wr,.poly (.lam _ _ _),.closure hr,?_,rr⟩
    rw [show evalIndex z u=(witnessTypeCode b).eval (Nat.pair u (witnessEnvCode w)+1) from witnessClosureEval _ _ _]
    exact hw
  | app _ _ iff ia =>
    obtain ⟨df,zf,hf,hzf,rf⟩ := iff he
    obtain ⟨da,za,ha,hza,ra⟩ := ia he
    obtain ⟨p,q,z,hp,hq,hz,rq⟩ := rf _ da za ra
    exact ⟨q,z,.app (.spec hf hp) ha hq,witnessTypeAppEval _ _ _ hzf hza hz,rq⟩

#print axioms WDenote.dictionary
end NativeLongAsk.OrderSemantic