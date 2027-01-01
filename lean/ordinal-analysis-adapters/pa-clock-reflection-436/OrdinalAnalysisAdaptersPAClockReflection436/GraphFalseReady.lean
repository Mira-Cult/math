import OrdinalAnalysisAdaptersPAClockReflection436.GraphFalseControlled
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Signed.Preproof (power3)
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]

def EnvBound (e k:M):Prop:=∀j:M,at2 wordGetDPR j e≤ₚk
theorem envBoundMono (e k l:M)(h:EnvBound e k)(le:k≤ₚl):EnvBound e l:=fun j=>leTrans (h j) le
theorem envBoundPut (e k l i:M)(x:Nat)(h:EnvBound e k)(hk:k≤ₚl)(hi:i≤ₚl):EnvBound (put x i e) l:=by
  intro j
  unfold put
  rw [setDynExactPRA]
  split
  · exact hi
  · exact leTrans (h j) hk
theorem envBoundVal (e k:M)(h:EnvBound e k)(j:Nat):val (.var j) e≤ₚk:=by
  rw [termValue];exact h _
theorem allControlled {s:Bool}{p:Form}(P:Plan s p)(off:Nat)(h:Controlled P):
    ∀r∈rows P off, Controlled r.plan∧formWeight r.form≤formWeight p:=by
  induction P generalizing off with
  |eqPos t u |eqNeg t u |ltPos t u |ltNeg t u =>
    intro r hr
    simp only [rows,List.mem_singleton] at hr
    subst r
    exact ⟨h,Nat.le_refl _⟩
  |flip Q ih =>
    intro r hr
    rcases List.mem_cons.mp hr with e|e
    · subst r;exact ⟨h,Nat.le_refl _⟩
    · exact ih _ h _ e
  |allNeg g Q ih =>
    intro r hr
    rcases List.mem_cons.mp hr with e|e
    · subst r;exact ⟨h,Nat.le_refl _⟩
    · exact ih _ h _ e
  |allPos v Q ih =>
    intro r hr
    rcases List.mem_cons.mp hr with e|e
    · subst r;exact ⟨h,Nat.le_refl _⟩
    · exact ih _ h.1 _ e
  |impPos Q R ih jh |impNeg Q R ih jh =>
    intro r hr
    rcases List.mem_cons.mp hr with e|e
    · subst r;exact ⟨h,Nat.le_refl _⟩
    · rcases List.mem_append.mp e with el|er
      · obtain ⟨hc,hw⟩:=ih _ h.1 _ el
        exact ⟨hc,Nat.le_trans hw (Nat.le_max_left _ _)⟩
      · obtain ⟨hc,hw⟩:=jh _ h.2 _ er
        exact ⟨hc,Nat.le_trans hw (Nat.le_max_right _ _)⟩

private theorem numeralLe (a b:Nat)(h:a≤b):(lit a:M)≤ₚlit b:=by
  induction h with
  |refl=>have e:=leParts (lit a:M) Z;rw [addZ] at e;exact e
  |step _ ih=>exact leTrans ih (leStep _)
theorem rowChoiceBound (r:Row)(e k B c:M)(h:Controlled r.plan)(bad:Bad r.plan e)
    (kind:r.plan.kind=3)(env:EnvBound e k)(weight:lit (formWeight r.form)≤ₚB)
    (ready:markerReserve B k≤ₚc):
    at1 r.plan.choosePR e≤ₚc ∧ power3 (S (at1 r.plan.choosePR e))≤ₚc ∧
       S (timesM (lit 3) (at1 r.plan.choosePR e⊕ₚB))≤ₚc:=by
  rcases r with ⟨j,s,p,P⟩
  cases P <;> try (simp [Plan.kind] at kind)
  case allPos x p v Q =>
    obtain ⟨t,ht,hv⟩:=h.2
    exact selectedTermReadiness t e k B c (at1 v e) (fun j _=>envBoundVal e k env j)
      (leTrans (numeralLe _ _ ht) weight) ready (hv M e bad)

/-- Actual numerical dispatch picks a universal index affordable by the
double-exponential reserve. The bound is a fixed syntax weight of the
original graph-expanded PA formula; no bounded truth oracle is used. -/
theorem markChoiceReady {s:Bool}{p:Form}(P:Plan s p)(off:Nat)(h:Controlled P)
    (m k B c:M)(guard:at1 (markGuardPR (rows P off)) m=O)
    (kind:at1 (markKindPR (rows P off)) m=lit 3)
    (env:EnvBound (G m) k)(weight:lit (formWeight p)≤ₚB)(ready:markerReserve B k≤ₚc):
    let i:=at1 (markChoicePR (rows P off)) m
    i≤ₚc∧power3 (S i)≤ₚc∧S (timesM (lit 3) (i⊕ₚB))≤ₚc:=by
  dsimp only
  let rs:=rows P off
  have nd:(rs.map Row.label).Nodup:=by unfold rs;rw [rowLabels];exact List.nodup_range'
  obtain ⟨r,hr,eq,bad⟩:=markAdmitted rs m guard
  have hm:m=mark r (G m):=eq
  have ck:at1 (markKindPR rs) m=lit r.plan.kind:=by conv_lhs => rw [hm];rw [markKindAt _ nd _ hr]
  have cv:at1 (markChoicePR rs) m=at1 r.plan.choosePR (G m):=by conv_lhs => rw [hm];rw [markChoiceAt _ nd _ hr]
  have hc:=allControlled P off h r hr
  have ki:r.plan.kind=3:=litInjective _ _ (ck.symm.trans kind)
  change at1 (markChoicePR rs) m≤ₚc∧_∧_
  rw [cv]
  exact rowChoiceBound _ _ _ _ _ hc.1 bad ki env (leTrans (numeralLe _ _ hc.2) weight) ready

theorem rowNextEnv (r:Row)(e i k l:M)(h:EnvBound e k)(hk:k≤ₚl)(hi:i≤ₚl):
    EnvBound (G (at2 (nextPR r.plan r.label) e i)) l:=by
  rcases r with ⟨off,s,p,P⟩
  cases P
  case flip Q=>rw [flipNext,sndPair];exact envBoundMono _ _ _ h hk
  case impPos Q R=>rw [impPosNext,sndPair];exact envBoundMono _ _ _ h hk
  case impNeg Q R=>rw [impNegNext,sndPair];exact envBoundMono _ _ _ h hk
  case allPos v Q=>rw [allPosNext,sndPair];exact envBoundPut _ _ _ _ _ h hk hi
  case allNeg v Q=>rw [allNegNext,sndPair];exact envBoundPut _ _ _ _ _ h hk hi
  all_goals
    unfold nextPR at2
    rw [pairE,constE,Equations.proj,sndPair]
    exact envBoundMono _ _ _ h hk

theorem markNextEnv {s:Bool}{p:Form}(P:Plan s p)(off:Nat)(m i k l:M)
    (guard:at1 (markGuardPR (rows P off)) m=O)
    (env:EnvBound (G m) k)(hk:k≤ₚl)(hi:i≤ₚl):
    EnvBound (G (at2 (markNextPR (rows P off)) m i)) l:=by
  let rs:=rows P off
  have nd:(rs.map Row.label).Nodup:=by unfold rs;rw [rowLabels];exact List.nodup_range'
  obtain ⟨r,hr,eq,bad⟩:=markAdmitted rs m guard
  have next:at2 (markNextPR rs) m i=at2 (nextPR r.plan r.label) (G m) i:=by
    conv_lhs => rw [eq]
    rw [markNextExact];unfold mark;rw [fstPair,sndPair,dispatchAt _ _ nd _ hr];rfl
  change EnvBound (G (at2 (markNextPR rs) m i)) l
  rw [next]
  exact rowNextEnv _ _ _ _ _ env hk hi
#print axioms markNextEnv
#print axioms allControlled
#print axioms markChoiceReady
end PALogic.Spec.PA.Signed.FalsePlan
