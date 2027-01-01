import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalPiSound
import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalInductionCore
/-! At a single number, the two directions of the comprehension
premise give a bounded elementary membership decision. No search for
a true Sigma1 witness is performed: query the reverse implication
on the canonical Pi1 witness and test the returned numeric candidate.
If it fails, the same implication's counter selects a numeric Pi1
refutation. The forward implication then refutes every alleged
Sigma1 witness at its selected challenge. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic.L2

def deltaCandidate {Γ p q} (d : PiBridge Γ q) (v : Pack Γ (shape (.imp q p)).witness) :
    Pack Γ (shape p).witness := impOut v d.canonical

def deltaNumber {Γ p q} (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) : Term Γ .nat :=
  Pack.callOne (shape p).witness a.extract (deltaCandidate d v)

def deltaTest {Γ p q} (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) : Term Γ .nat :=
  .app a.test (deltaNumber a d v)

def deltaWitness {Γ p q} (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) : Pack Γ (shape p).witness :=
  Pack.call [.nat] (shape p).witness a.synth (Pack.one (deltaNumber a d v))

def deltaBackChallenge {Γ p q} (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) : Pack Γ (shape (.imp q p)).counter :=
  d.canonical.append (Pack.call (shape p).witness (shape p).counter a.challenge (deltaCandidate d v))

def deltaRefuteNumber {Γ p q} (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) : Term Γ .nat :=
  Pack.callOne (shape q).counter d.extract
    (impChallenge v d.canonical (Pack.call (shape p).witness (shape p).counter a.challenge (deltaCandidate d v)))

def deltaForwardChallenge {Γ p q} (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) (u : Pack Γ (shape (.imp p q)).witness)
    (w : Pack Γ (shape p).witness) : Pack Γ (shape (.imp p q)).counter :=
  w.append (Pack.call (.nat::(shape q).witness) (shape q).counter d.refute
    (.cons (deltaRefuteNumber a d v) (impOut u w)))

def deltaReject {Γ p q} (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) (u : Pack Γ (shape (.imp p q)).witness)
    (w : Pack Γ (shape p).witness) : Pack Γ (shape p).counter :=
  impChallenge u w ((Pack.split (shape p).witness (deltaForwardChallenge a d v u w)).2)

theorem deltaWitness_valid {Γ p q} (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) (e : Env Γ) (ha : a.Valid e)
    (f : Nat→Nat) (ρ : DEnv Γ) (c : Values (shape p).counter)
    (t : (deltaTest a d v).den f ρ=0) :
    holds (e.den f ρ) p ((deltaWitness a d v).den f ρ) c := by
  unfold deltaTest at t
  change a.test.den f ρ ((deltaNumber a d v).den f ρ)=0 at t
  have h:=ha.synthCorrect f ρ ((deltaNumber a d v).den f ρ) c t
  unfold deltaWitness SigmaBridge.synthValue at *
  rw [Pack.den_call]
  exact h

theorem deltaReject_valid {Γ p q} (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) (u : Pack Γ (shape (.imp p q)).witness)
    (w : Pack Γ (shape p).witness) (e : Env Γ) (ha : a.Valid e) (hd : d.Valid e)
    (f : Nat→Nat) (ρ : DEnv Γ)
    (t : (deltaTest a d v).den f ρ≠0)
    (back : holds (e.den f ρ) (.imp q p) (v.den f ρ) ((deltaBackChallenge a d v).den f ρ))
    (forward : holds (e.den f ρ) (.imp p q) (u.den f ρ) ((deltaForwardChallenge a d v u w).den f ρ)) :
    ¬holds (e.den f ρ) p (w.den f ρ) ((deltaReject a d v u w).den f ρ) := by
  let z:=d.canonical.den f ρ
  let r:=impOutV (v.den f ρ) z
  let c:=a.counter f ρ r
  let j:=impChallengeV (v.den f ρ) z c
  have er : (deltaCandidate d v).den f ρ=r:=impOutExact _ _ _ _
  have ec : (Pack.call (shape p).witness (shape p).counter a.challenge (deltaCandidate d v)).den f ρ=c:=by
    rw [Pack.den_call,er]; rfl
  have en : (deltaNumber a d v).den f ρ=a.answer f ρ r:=by
    unfold deltaNumber SigmaBridge.answer
    rw [Pack.den_callOne,er]
  have ej : (deltaRefuteNumber a d v).den f ρ=d.answer f ρ j:=by
    unfold deltaRefuteNumber PiBridge.answer
    rw [Pack.den_callOne,impChallengeExact,ec]
  unfold deltaTest at t
  change a.test.den f ρ ((deltaNumber a d v).den f ρ)≠0 at t
  rw [en] at t
  unfold deltaBackChallenge at back
  erw [Pack.den_append,ec] at back
  have hb:impMatrix (holds (e.den f ρ) q) (holds (e.den f ρ) p) (v.den f ρ) (z.append c):=back
  have b':holds (e.den f ρ) q z j→holds (e.den f ρ) p r c:=
    (stepImpMatrix (holds (e.den f ρ) q) (holds (e.den f ρ) p) _ _ _).mp hb
  have badQ : ¬holds (e.den f ρ) q z j:=fun hq=>t (ha.extractCorrect f ρ r (b' hq))
  have failQ:=hd.extractCorrect f ρ j badQ
  let out:=impOutV (u.den f ρ) (w.den f ρ)
  let ck:=d.counter f ρ (d.answer f ρ j) out
  have eck : (Pack.call (.nat::(shape q).witness) (shape q).counter d.refute
    (.cons (deltaRefuteNumber a d v) (impOut u w))).den f ρ=ck:=by
    unfold ck PiBridge.counter
    rw [Pack.den_call]
    change Values.call (.nat::(shape q).witness) (shape q).counter (d.refute.den f ρ)
      (.cons (A:=.nat) ((deltaRefuteNumber a d v).den f ρ) ((impOut u w).den f ρ))=_
    rw [ej,impOutExact]
  have ef : (deltaForwardChallenge a d v u w).den f ρ=(w.den f ρ).append ck:=by
    unfold deltaForwardChallenge
    erw [Pack.den_append,eck]
  erw [ef] at forward
  have ff : impMatrix (holds (e.den f ρ) p) (holds (e.den f ρ) q) (u.den f ρ) ((w.den f ρ).append ck):=forward
  have qbad:=hd.refuteCorrect f ρ (d.answer f ρ j) out failQ
  have ff':holds (e.den f ρ) p (w.den f ρ) (impChallengeV (u.den f ρ) (w.den f ρ) ck)→
    holds (e.den f ρ) q out ck:=(stepImpMatrix _ _ _ _ _).mp ff
  unfold deltaReject
  rw [impChallengeExact]
  have eq : (Pack.split (shape p).witness (deltaForwardChallenge a d v u w)).2.den f ρ=ck:=by
    have hh:=Pack.den_split (shape p).witness f ρ (deltaForwardChallenge a d v u w)
    erw [ef,Values.split_append] at hh
    exact congrArg Prod.snd hh
  rw [eq]
  exact fun hp=>qbad (ff' hp)

#print axioms deltaWitness_valid
#print axioms deltaReject_valid
end Ground.Elementary.Functional
