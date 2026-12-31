import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.WitnessValidity
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.TermWitnessCode
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderPotential OrderFormation
open NativeLongAsk.TypeDenotation

def WitnessMajorizes (s : Signature) (t p : Term) (c : RCode) : Prop :=
  ∀ e C v w d u z A,TypeDenotation.kindEnv e=s.kinds → WitnessContextDenote e s.context C →
    WDenote e s.result ⟨.star,A⟩ → WitnessRelatedContext C v w z → WitnessRealizingEnv e d u →
    ∃ a b k,Eval t v a ∧ Eval p (w++d) b ∧ k∈c.eval (witnessInput u z) ∧ A.rel a b k

theorem WitnessRelatedContext.source {e : WitnessTypeEnv} {Γ : List Ty} {C : List WitnessSpecies}
    {v p d : List Value} {u z : List Nat} (hc : WitnessContextDenote e Γ C)
    (hd : WitnessRealizingEnv e d u) (h : WitnessRelatedContext C v p z) : WitnessSourceContext C v := by
  induction hc generalizing v p z with
  | nil=>cases h;exact .nil
  | cons ha _ ih =>
    cases h with
    | cons hr ht =>
      obtain ⟨j,w,_,hj⟩ := witnessRealizedSpecies ha hd
      obtain ⟨D,rfl,rfl,st,hcode⟩ := hj
      exact .cons (D.source_of_rel hr) (ih ht)

theorem WitnessRelatedContext.target {e : WitnessTypeEnv} {Γ : List Ty} {C : List WitnessSpecies}
    {v p d : List Value} {u z : List Nat} (hc : WitnessContextDenote e Γ C)
    (hd : WitnessRealizingEnv e d u) (h : WitnessRelatedContext C v p z) : WitnessTargetContext C p := by
  induction hc generalizing v p z with
  | nil=>cases h;exact .nil
  | cons ha _ ih =>
    cases h with
    | cons hr ht =>
      obtain ⟨j,w,_,hj⟩ := witnessRealizedSpecies ha hd
      obtain ⟨D,rfl,rfl,st,hcode⟩ := hj
      exact .cons (D.target_of_rel hr) (ih ht)

theorem witnessedJoinInContext {s : Signature} {e : WitnessTypeEnv} {C : List WitnessSpecies}
    {v d : List Value} {u : List Nat} {A : WitnessSpecies}
    (hctx : WitnessContextDenote e s.context C) (hv : v.length=C.length)
    (hA : WDenote e s.result ⟨.star,A⟩) (hd : WitnessRealizingEnv e d u) :
    ∃ j j' k,Eval (joinTerm s.result) d j ∧ Eval (inContext s (joinTerm s.result)) (v++d) j' ∧
      k∈(witnessTypeCode s.result).eval (witnessEnvCode u) ∧ A.Implements j k ∧ RenVal j j' := by
  obtain ⟨j,k,hj,hk,rj⟩ := WDenote.dictionary hA hd
  have eq : s.context.length=v.length := (Zip.length hctx).trans hv.symm
  have hshift : EnvMatch (fun i=>s.context.length+i) d (v++d) := eq.symm ▸ appendShift v d
  obtain ⟨j',hj',rj'⟩ := hj.forward (.eval (.ren _ _) hshift)
  exact ⟨j,j',k,hj,hj',hk,rj,rj'⟩

theorem witnessTargetJoin {s : Signature} {p q : Term} (hp : WitnessTargetValid s p) (hq : WitnessTargetValid s q) :
    WitnessTargetValid s (joinAt s p q) := by
  intro e C v d u A he hc ha hv hd
  obtain ⟨x,hx,okx⟩ := hp e C v d u A he hc ha hv hd
  obtain ⟨y,hy,oky⟩ := hq e C v d u A he hc ha hv hd
  obtain ⟨j,j',k,_,hj',hk,rj,rj'⟩ := witnessedJoinInContext hc (Zip.length hv).symm ha hd
  obtain ⟨P,rfl,rfl,st,hcode⟩ := rj
  obtain ⟨f,r,hf,hr,okr⟩ := joinRenamed st.forget rj' okx oky
  exact ⟨r,.app (.app hj' hx hf) hy hr,okr⟩

theorem witnessMajorJoinLeft {s : Signature} {t p q : Term} {c : RCode}
    (hp : WitnessMajorizes s t p c) (hq : WitnessTargetValid s q) :
    WitnessMajorizes s t (joinAt s p q) (joinWitness false s.result c) := by
  intro e C v w d u z A he hc ha hv hd
  obtain ⟨a,x,k,hx,hpx,hk,hrel⟩ := hp e C v w d u z A he hc ha hv hd
  obtain ⟨y,hy,oky⟩ := hq e C w d u A he hc ha (hv.target hc hd) hd
  obtain ⟨j,j',l,_,hj',hl,rj,rj'⟩ := witnessedJoinInContext hc hv.lengths.2 ha hd
  obtain ⟨P,rfl,rfl,st,hcode⟩ := rj
  obtain ⟨f,r,hf,hr,okr⟩ := joinRenamed st.forget rj' (P.target_of_rel hrel) oky
  obtain ⟨k',hk',hrel'⟩ := witnessedJoinRenamedLeft st rj' hrel oky hf hr
  exact ⟨a,r,k',hx,.app (.app hj' hpx hf) hy hr,joinWitnessLeftEval (hcode.symm ▸ hl) hk hk',hrel'⟩

theorem witnessMajorJoinRight {s : Signature} {t p q : Term} {c : RCode}
    (hp : WitnessTargetValid s p) (hq : WitnessMajorizes s t q c) :
    WitnessMajorizes s t (joinAt s p q) (joinWitness true s.result c) := by
  intro e C v w d u z A he hc ha hv hd
  obtain ⟨x,hx,okx⟩ := hp e C w d u A he hc ha (hv.target hc hd) hd
  obtain ⟨a,y,k,ha',hy,hk,hrel⟩ := hq e C v w d u z A he hc ha hv hd
  obtain ⟨j,j',l,_,hj',hl,rj,rj'⟩ := witnessedJoinInContext hc hv.lengths.2 ha hd
  obtain ⟨P,rfl,rfl,st,hcode⟩ := rj
  obtain ⟨f,r,hf,hr,okr⟩ := joinRenamed st.forget rj' okx (P.target_of_rel hrel)
  obtain ⟨k',hk',hrel'⟩ := witnessedJoinRenamedRight st rj' okx hrel hf hr
  exact ⟨a,r,k',ha',.app (.app hj' hx hf) hy hr,joinWitnessRightEval (hcode.symm ▸ hl) hk hk',hrel'⟩

#print axioms witnessTargetJoin
#print axioms witnessMajorJoinLeft
#print axioms witnessMajorJoinRight
end NativeLongAsk.OrderSemantic