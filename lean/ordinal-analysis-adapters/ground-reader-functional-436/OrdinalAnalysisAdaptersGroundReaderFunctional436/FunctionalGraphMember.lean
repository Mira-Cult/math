import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalConjWitness
import OrdinalAnalysisAdaptersGroundReaderFunctional436.SourceFailure
/-! The original coded graph membership relation, including its
numerical existential pair witness. The stream graph is installed by
an actual indexed query, not by choosing a total set extension. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2 L2Logic.CodedOmega
open Aperture.Bridge Aperture.Code Aperture.Batch

def graphPairTerm {Γ} (e : Env Γ) (t u : NumTerm) : Term Γ .nat :=
  bin (Aperture.Code.pair (.proj 0) (.proj 1)) (term e t) (term e u)

theorem graphPairTermExact {Γ} (e : Env Γ) (t u : NumTerm) (f : Nat→Nat) (ρ : DEnv Γ) :
    (graphPairTerm e t u).den f ρ=encode (t.eval (e.den f ρ).num) (u.eval (e.den f ρ).num) := by
  unfold graphPairTerm
  rw [bin_den,term_den,term_den]
  unfold test
  rw [runPair]
  rfl

theorem pairTruth (e : DEnvS) (t u v : NumTerm) :
    truth e (pairFormula t u v)↔ v.eval e.num=encode (t.eval e.num) (u.eval e.num) := by
  change v.eval e.num+v.eval e.num=(t.eval e.num+u.eval e.num)*(t.eval e.num+u.eval e.num+1)+(u.eval e.num+u.eval e.num)↔_
  unfold encode
  rw [←twiceTri]
  omega

theorem graphMemberTruth (e : DEnvS) (X z : Nat) (t u : NumTerm) (ht:z∉t.vars) (hu:z∉u.vars) :
    truth e (graphMember X z t u)↔e.set X (encode (t.eval e.num) (u.eval e.num))=0 := by
  change (¬∀ k,¬truth (e.withNum z k) (.and (pairFormula t u (.var z)) (.mem (.var z) X)))↔_
  rw [Classical.not_forall_not]
  constructor
  · rintro ⟨k,h⟩
    change ¬(truth (e.withNum z k) (pairFormula t u (.var z))→¬truth (e.withNum z k) (.mem (.var z) X)) at h
    have h1:=Classical.byContradiction (fun n=>h (fun p=>False.elim (n p)))
    have h2:=Classical.byContradiction (fun n=>h (fun _=>n))
    rw [pairTruth,termFresh e t z k ht,termFresh e u z k hu] at h1
    have eq : k=encode (t.eval e.num) (u.eval e.num):=by simpa [PALogic.Spec.PA.Term.eval,DEnvS.withNum] using h1
    change (e.withNum z k).set X ((PALogic.Spec.PA.Term.var z).eval (e.withNum z k).num)=0 at h2
    simp [DEnvS.withNum,PALogic.Spec.PA.Term.eval] at h2
    rwa [←eq]
  · intro h
    refine ⟨encode (t.eval e.num) (u.eval e.num),?_⟩
    let k:=encode (t.eval e.num) (u.eval e.num)
    change ¬(truth (e.withNum z k) (pairFormula t u (.var z))→¬truth (e.withNum z k) (.mem (.var z) X))
    intro bad
    apply bad
    · rw [pairTruth,termFresh e t z k ht,termFresh e u z k hu]
      simp [PALogic.Spec.PA.Term.eval,DEnvS.withNum,k]
    · change (e.withNum z k).set X ((PALogic.Spec.PA.Term.var z).eval (e.withNum z k).num)=0
      simpa [DEnvS.withNum,PALogic.Spec.PA.Term.eval,k] using h

def graphMemberReceipt {Γ} (e : Env Γ) (X z : Nat) (t u : NumTerm) :
    PositiveReceipt Γ (graphMember X z t u) :=
  PositiveReceipt.ex z (graphPairTerm e t u)
    (PositiveReceipt.bounded (body0 e z) (.and (pairFormula t u (.var z)) (.mem (.var z) X)) (by trivial))

theorem graphMemberReceipt_valid {Γ} (e : Env Γ) (X z : Nat) (t u : NumTerm)
    (ht:z∉t.vars) (hu:z∉u.vars) : (graphMemberReceipt e X z t u).Valid e := by
  unfold graphMemberReceipt
  apply PositiveReceipt.ex_valid
  · exact PositiveReceipt.bounded_valid _ _ _
  · intro f ρ h
    rw [body0Exact,graphPairTermExact]
    apply (graphMemberTruth (e.den f ρ) X z t u ht hu).mp at h
    let E:=e.den f ρ
    let k:=encode (t.eval E.num) (u.eval E.num)
    change ¬(truth (E.withNum z k) (pairFormula t u (.var z))→¬truth (E.withNum z k) (.mem (.var z) X))
    intro bad
    apply bad
    · rw [pairTruth,termFresh E t z k ht,termFresh E u z k hu]
      simp [PALogic.Spec.PA.Term.eval,DEnvS.withNum,k]
    · change (E.withNum z k).set X ((PALogic.Spec.PA.Term.var z).eval (E.withNum z k).num)=0
      simpa [PALogic.Spec.PA.Term.eval,DEnvS.withNum,k,E] using h

def PositiveReceipt.decision {Γ p} (a : PositiveReceipt Γ p) (t : Term Γ .nat) : Decision Γ p :=
  ⟨t,Pack.call [.nat] (shape p).witness a.bridge.synth (Pack.one a.code),a.bridge.challenge⟩

theorem PositiveReceipt.decision_valid {Γ p} (a : PositiveReceipt Γ p) (t : Term Γ .nat) (e : Env Γ)
    (ha : a.Valid e) (ht : ∀ f ρ,t.den f ρ=0↔truth (e.den f ρ) p) :
    (a.decision t).Valid e := by
  constructor
  · exact ht
  · intro f ρ c ok
    have h:=ha.receiptCorrect f ρ ((ht f ρ).mp ok)
    have g:=ha.bridgeValid.synthCorrect f ρ (a.code.den f ρ) c h
    unfold PositiveReceipt.decision
    change holds _ _ ((Pack.call [.nat] _ a.bridge.synth (Pack.one a.code)).den f ρ) c
    rw [Pack.den_call]
    exact g
  · intro f ρ w bad hw
    have h:=ha.bridgeValid.extractCorrect f ρ w (show holds _ _ w (a.bridge.counter f ρ w) from hw)
    exact bad ((ht f ρ).mpr ((ha.bridgeValid.truthExact f ρ).mp ⟨_,h⟩))

def graphMemberDecision {Γ} (e : Env Γ) (X z : Nat) (t u : NumTerm) :
    Decision Γ (graphMember X z t u) :=
  (graphMemberReceipt e X z t u).decision (.app (e.set X) (graphPairTerm e t u))

theorem graphMemberDecision_valid {Γ} (e : Env Γ) (X z : Nat) (t u : NumTerm)
    (ht:z∉t.vars) (hu:z∉u.vars) : (graphMemberDecision e X z t u).Valid e := by
  apply PositiveReceipt.decision_valid
  · exact graphMemberReceipt_valid _ _ _ _ _ ht hu
  · intro f ρ
    change (e.set X).den f ρ ((graphPairTerm e t u).den f ρ)=0↔_
    rw [graphPairTermExact,graphMemberTruth _ _ _ _ _ ht hu]
    rfl

def streamGraph {Γ} : Term Γ FTy :=
  .lam (bin eqTest (.app .ask (unary Aperture.Code.first (.var .here))) (unary Aperture.Code.second (.var .here)))

theorem streamGraphExact {Γ} (f : Nat→Nat) (ρ : DEnv Γ) (i u : Nat) :
    (streamGraph : Term Γ FTy).den f ρ (encode i u)=0↔f i=u := by
  change (bin eqTest (.app .ask (unary Aperture.Code.first (.var (Γ:=.nat::Γ) .here)))
    (unary Aperture.Code.second (.var .here))).den f (extendD ρ (encode i u))=0↔_
  rw [bin_den,eqTestExact]
  change f ((unary Aperture.Code.first (.var (Γ:=.nat::Γ) .here)).den f (extendD ρ (encode i u)))=
    (unary Aperture.Code.second (.var (Γ:=.nat::Γ) .here)).den f (extendD ρ (encode i u))↔_
  rw [unary_den,unary_den,runFirst,runSecond]
  change f (decode (encode i u)).1=(decode (encode i u)).2↔_
  rw [decoded]

#print axioms graphMemberDecision_valid
#print axioms streamGraphExact
end Ground.Elementary.Functional
