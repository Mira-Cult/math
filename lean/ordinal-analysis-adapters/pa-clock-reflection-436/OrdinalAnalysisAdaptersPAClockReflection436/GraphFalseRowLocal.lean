import OrdinalAnalysisAdaptersPAClockReflection436.GraphFalseRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def Plan.kind : {s:Bool}→{p:Form}→Plan s p→Nat
  | _,_,.eqPos ..=>0
  | _,_,.eqNeg ..=>0
  | _,_,.ltPos ..=>0
  | _,_,.ltNeg ..=>0
  | _,_,.flip _=>5
  | _,_,.impPos ..=>2
  | _,_,.impNeg ..=>1
  | _,_,.allPos ..=>3
  | _,_,.allNeg ..=>4
def Plan.choosePR : {s:Bool}→{p:Form}→Plan s p→PR 1
  | _,_,.impNeg P _=>eqIf P.guard (constant 1) .zero (constant 1)
  | _,_,.allPos v _=>v
  | _,_,_=>.zero
def nextPR : {s:Bool}→{p:Form}→Plan s p→Nat→PR 2
  | _,_,.flip _,off=>pair (constant (off+1)) (.proj 0)
  | _,_,.impPos P _,off=>pair (chooseZero (.proj 1) (constant (off+1)) (constant (off+1+P.count))) (.proj 0)
  | _,_,.impNeg P _,off=>pair (chooseZero (.proj 1) (constant (off+1)) (constant (off+1+P.count))) (.proj 0)
  | _,_,.allPos (x:=x) _ _,off=>pair (constant (off+1)) (putPR x (.proj 1) (.proj 0))
  | _,_,.allNeg (x:=x) _ _,off=>pair (constant (off+1)) (putPR x (.proj 1) (.proj 0))
  | _,_,_,off=>pair (constant off) (.proj 0)
def Row.litM (r:Row)(e:M):M:=signedGround r.sign r.form e
def Row.litPR (r:Row):PR 1:=signedGroundPR r.sign r.form
noncomputable def childOf (A i:M):M:=
  let v:=principalM A i
  if F v=lit 1∨F v=lit 2 then
    if i=Z then F (G v) else G (G v)
  else F (G v)
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)
theorem childOfBinary (A a b i:M)(k:Nat)(hk:k=1∨k=2)(h:principalM A i=pv k a b):
    childOf A i=(if i=Z then a else b):=by
  unfold childOf
  rw [h];unfold pv
  dsimp only
  rw [fstPair,sndPair,fstPair,sndPair]
  have yes:(lit k:M)=lit 1∨(lit k:M)=lit 2:=by rcases hk with rfl|rfl <;> simp
  rw [ite_eq_left yes]
theorem childOfUnary (A a i:M)(k:Nat)(hn1:k≠1)(hn2:k≠2)(h:principalM A i=pv k a Z):childOf A i=a:=by
  unfold childOf
  rw [h];unfold pv
  dsimp only
  rw [fstPair,sndPair,fstPair]
  exact ite_eq_right (fun h=>h.elim (litNe _ _ hn1) (litNe _ _ hn2))
theorem flipNext {s:Bool}{p:Form}(P:Plan (!s) p)(off:Nat)(e i:M):
    at2 (nextPR (.flip P) off) e i=pairN (lit (off+1)) e := by
  unfold at2 nextPR;rw [pairE,constE,Equations.proj];rfl
theorem impPosNext {a b:Form}(P:Plan false a)(Q:Plan true b)(off:Nat)(e i:M):
    at2 (nextPR (.impPos P Q) off) e i=pairN (if i=Z then lit (off+1) else lit (off+1+P.count)) e := by
  unfold at2 nextPR
  simp only [pairE,chooseE,Equations.proj,constE]
  change pairN (cond i (lit (off+1)) (lit (off+1+P.count))) e=_
  by_cases h:i=Z
  · rw [h,condZ,ite_eq_left rfl]
  · rw [condNZ h,ite_eq_right h]
theorem impNegNext {a b:Form}(P:Plan true a)(Q:Plan false b)(off:Nat)(e i:M):
    at2 (nextPR (.impNeg P Q) off) e i=pairN (if i=Z then lit (off+1) else lit (off+1+P.count)) e := by
  unfold at2 nextPR
  simp only [pairE,chooseE,Equations.proj,constE]
  change pairN (cond i (lit (off+1)) (lit (off+1+P.count))) e=_
  by_cases h:i=Z
  · rw [h,condZ,ite_eq_left rfl]
  · rw [condNZ h,ite_eq_right h]
theorem allPosNext {x:Nat}{a:Form}(v:PR 1)(P:Plan true a)(off:Nat)(e i:M):
    at2 (nextPR (.allPos (x:=x) v P) off) e i=pairN (lit (off+1)) (put x i e):=by
  unfold nextPR at2;rw [pairE,constE,putExact,Equations.proj,Equations.proj];rfl
theorem allNegNext {x:Nat}{a:Form}(g:PR 1)(P:Plan false a)(off:Nat)(e i:M):
    at2 (nextPR (.allNeg (x:=x) g P) off) e i=pairN (lit (off+1)) (put x i e):=by
  unfold nextPR at2;rw [pairE,constE,putExact,Equations.proj,Equations.proj];rfl

private theorem conjChoice {a b:Form}(P:Plan true a)(Q:Plan false b)(e:M):
    at1 (Plan.choosePR (.impNeg P Q)) e=if Bad P e then Z else O:=by
  unfold Plan.choosePR at1
  simp only [eqIfE',constE,Equations.zero]
  rfl
/-- Every non-atomic checked occurrence has a concrete child marker of
the correct original grounded principal. For universal/conjunctive
moves the literal selector chooses the branch; for disjunctive/existential
moves the source proof can supply any branch. -/
theorem rowLocal (r:Row)(e i:M)(h:r.plan.Correct)(bad:Bad r.plan e)
    (live:r.plan.kind≠0)(choice:(r.plan.kind=1∨r.plan.kind=3)→i=at1 r.plan.choosePR e):
    ∃q∈r.children,∃f:M,
      at2 (nextPR r.plan r.label) e i=pairN (lit q.label) f∧
      Bad q.plan f∧childOf (r.litM e) i=q.litM f := by
  rcases r with ⟨off,s,p,P⟩
  cases P with
  |eqPos t u=>exact False.elim (live rfl)
  |eqNeg t u=>exact False.elim (live rfl)
  |ltPos t u=>exact False.elim (live rfl)
  |ltNeg t u=>exact False.elim (live rfl)
  |flip P=>
    refine ⟨row P (off+1),by simp [Row.children,directChildren],e,flipNext _ _ _ _,bad,?_⟩
    exact childOfUnary _ _ _ 5 (by decide) (by decide) (negLocal _ _ _ _)
  |impPos P Q=>
    rename_i a b
    have bs:=(impPosBad _ _ _).mp bad
    by_cases z:i=Z
    · refine ⟨row P (off+1),by simp [Row.children,directChildren],e,?_,bs.1,?_⟩
      · rw [impPosNext,ite_eq_left z];rfl
      · have ee:=childOfBinary (signedGround true (.imp a b) e) (signedGround false a e) (signedGround true b e) i 2 (.inr rfl) (impPosLocal a b e i)
        rw [ite_eq_left z] at ee;exact ee
    · refine ⟨row Q (off+1+P.count),by simp [Row.children,directChildren],e,?_,bs.2,?_⟩
      · rw [impPosNext,ite_eq_right z];rfl
      · have ee:=childOfBinary (signedGround true (.imp a b) e) (signedGround false a e) (signedGround true b e) i 2 (.inr rfl) (impPosLocal a b e i)
        rw [ite_eq_right z] at ee;exact ee
  |impNeg P Q=>
    rename_i a b
    have bs:=(impNegBad _ _ _).mp bad
    have choose:=choice (.inl rfl)
    change i=at1 (Plan.choosePR (.impNeg P Q)) e at choose
    rw [conjChoice] at choose
    by_cases z:Bad P e
    · rw [ite_eq_left z] at choose
      refine ⟨row P (off+1),by simp [Row.children,directChildren],e,?_,z,?_⟩
      · rw [impNegNext,ite_eq_left choose];rfl
      · have ee:=childOfBinary (signedGround false (.imp a b) e) (signedGround true a e) (signedGround false b e) i 1 (.inl rfl) (impNegLocal a b e i)
        rw [ite_eq_left choose] at ee;exact ee
    · rw [ite_eq_right z] at choose
      have nz:i≠Z:=choose ▸ (show (O:M)≠Z from Equations.nz _)
      refine ⟨row Q (off+1+P.count),by simp [Row.children,directChildren],e,?_,bs.resolve_left z,?_⟩
      · rw [impNegNext,ite_eq_right nz];rfl
      · have ee:=childOfBinary (signedGround false (.imp a b) e) (signedGround true a e) (signedGround false b e) i 1 (.inl rfl) (impNegLocal a b e i)
        rw [ite_eq_right nz] at ee;exact ee
  |allPos v P=>
    have choose:=choice (.inr rfl)
    change i=at1 v e at choose
    have bh:=(allPosBad _ _ _).mp bad
    refine ⟨row P (off+1),by simp [Row.children,directChildren],put _ i e,allPosNext _ _ _ _ _,by rw [choose];exact bh,?_⟩
    exact childOfUnary _ _ _ 3 (by decide) (by decide) (allPosLocal _ _ _ _)
  |allNeg g P=>
    have hh:=h.2 M e i bad
    refine ⟨row P (off+1),by simp [Row.children,directChildren],put _ i e,allNegNext _ _ _ _ _,hh,?_⟩
    exact childOfUnary _ _ _ 4 (by decide) (by decide) (allNegLocal _ _ _ _)
/-- Every admitted atomic marker is literally false in every evaluation
environment, including the original cut-free arithmetic leaf test. -/
theorem rowAtomFalse (r:Row)(e env:M)(bad:Bad r.plan e)(atom:r.plan.kind=0):
    if r.sign then ¬Identity.atomTruth (groundCode r.form e) env else Identity.atomTruth (groundCode r.form e) env := by
  rcases r with ⟨off,s,p,P⟩
  cases P with
  |eqPos t u=>
    change ¬Identity.atomTruth (groundCode (.eq t u) e) env
    exact fun h=>((eqPosBad _ _ _).mp bad) ((atomGroundEq _ _ _ _).mp h)
  |eqNeg t u=>
    change Identity.atomTruth (groundCode (.eq t u) e) env
    exact (atomGroundEq _ _ _ _).mpr ((eqNegBad _ _ _).mp bad)
  |ltPos t u=>
    change ¬Identity.atomTruth (groundCode (.lt t u) e) env
    exact fun h=>((ltPosBad _ _ _).mp bad) ((atomGroundLt _ _ _ _).mp h)
  |ltNeg t u=>
    change Identity.atomTruth (groundCode (.lt t u) e) env
    exact (atomGroundLt _ _ _ _).mpr ((ltNegBad _ _ _).mp bad)
  |flip _=>contradiction
  |impPos P Q=>contradiction
  |impNeg P Q=>contradiction
  |allPos v P=>contradiction
  |allNeg v P=>contradiction
#print axioms rowLocal
#print axioms rowAtomFalse
end PALogic.Spec.PA.Signed.FalsePlan
