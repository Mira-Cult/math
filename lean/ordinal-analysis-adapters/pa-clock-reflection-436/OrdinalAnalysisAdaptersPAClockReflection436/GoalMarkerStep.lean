import OrdinalAnalysisAdaptersPAClockReflection436.GoalMarkerGuard
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open PALogic.Spec.PA.Signed.Preproof (power3)
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)
theorem kindDispatch (m:M):at1 goalMarkKindPR m=
  if F m=lit 0 then lit 3 else if F m=lit 1 then lit 5 else if F m=lit 2 then lit 4 else
  if F m=lit 3 then lit 5 else if F m=lit 4 then at1 (markKindPR goalRows) (G m) else Z:=by
  unfold goalMarkKindPR at1
  simp only [eqIfE',constE,oneE,Equations.zero]
  rfl
theorem choiceDispatch (m:M):at1 goalMarkChoicePR m=
  if F m=lit 0 then at1 entryN (G m) else if F m=lit 4 then at1 (markChoicePR goalRows) (G m) else Z:=by
  unfold goalMarkChoicePR at1
  simp only [eqIfE',constE,oneE,Equations.zero]
  rfl
theorem entryEnvBound (f n z k:M)(hf:f≤ₚk)(hn:n≤ₚk)(hz:z≤ₚk):EnvBound (goalEnv f n z) k:=by
  unfold goalEnv
  apply envBoundPut _ _ _ _ _ _ (leR _) hz
  apply envBoundPut _ _ _ _ _ _ (leR _) hn
  exact envBoundPut _ _ _ _ _ (envBoundZero k) (leR _) hf
private theorem numeralLeModel (a b:Nat)(h:a≤b):(lit a:M)≤ₚlit b:=by
  induction h with
  |refl=>exact leR _
  |step _ ih=>exact leTrans ih (leStep _)
private theorem smallTag (t:M)(h:t<ₚlit 4):t=lit 0∨t=lit 1∨t=lit 2∨t=lit 3:=by
  rcases casesZS t with z|⟨t,rfl⟩
  · exact .inl z
  rcases casesZS t with z|⟨t,rfl⟩
  · exact .inr (.inl (congrArg S z))
  rcases casesZS t with z|⟨t,rfl⟩
  · exact .inr (.inr (.inl (congrArg S (congrArg S z))))
  rcases casesZS t with z|⟨t,rfl⟩
  · exact .inr (.inr (.inr (congrArg S (congrArg S (congrArg S z)))))
  exact False.elim (noSuccZ _ (lePred (lePred (lePred (lePred h)))))

theorem guardEntry (f n z k:M)(tag:Nat)(ht:tag<4)(hf:f≤ₚk)(hn:n≤ₚk)(hz:z≤ₚk):
    at3 goalMarkGuardPR (pairN f n) (entryMark tag f n z) k=O:=by
  apply (goalMarkGuardExact _ _ _).mpr
  right
  unfold entryMark;rw [fstPair,sndPair,fstPair,sndPair,(entryFields f n z).1,(entryFields f n z).2.1,(entryFields f n z).2.2]
  refine ⟨?_,rfl,rfl,hf,hn,hz⟩
  exact numeralLeModel (tag+1) 4 ht

theorem guardGraph (q m k:M)(h:at1 (markGuardPR goalRows) m=O)(e:EnvBound (G m) k):
    at3 goalMarkGuardPR q (graphMark m) k=O:=by
  apply (goalMarkGuardExact _ _ _).mpr
  left;unfold graphMark;rw [fstPair,sndPair];exact ⟨rfl,h,e⟩

/-- Admission is disjoint: finite root phases retain the fixed actual
query f,n, whereas graph phases carry only a bounded falsifying valuation. -/
theorem guardAdmitted (f n m k:M)(h:at3 goalMarkGuardPR (pairN f n) m k=O):
    (∃ g:M,m=graphMark g∧at1 (markGuardPR goalRows) g=O∧EnvBound (G g) k)∨
    (∃ tag:Nat,tag<4∧∃ z:M,m=entryMark tag f n z∧f≤ₚk∧n≤ₚk∧z≤ₚk):=by
  rcases (goalMarkGuardExact _ _ _).mp h with h|h
  · exact .inl ⟨G m,by unfold graphMark;rw [←h.1,decodePair],h.2⟩
  · right
    obtain ⟨lt,fe,ne,fb,nb,zb⟩:=h
    rw [fstPair] at fe;rw [sndPair] at ne
    have ed:entryData f n (at1 entryZ (G m))=G m:=by
      unfold entryData
      rw [←fe,←ne]
      unfold entryF entryN entryZ
      rw [fE]
      unfold at1
      rw [oneE,oneE]
      change pairN (F (G m)) (pairN (F (G (G m))) (G (G (G m))))=G m
      rw [decodePair,decodePair]
    obtain ht0|ht1|ht2|ht3:=smallTag _ lt
    all_goals
      first
      | refine ⟨0,by decide,at1 entryZ (G m),?_,?_,?_,zb⟩
        · unfold entryMark;rw [←ht0,ed,decodePair]
        · rwa [←fe]
        · rwa [←ne]
      | refine ⟨1,by decide,at1 entryZ (G m),?_,?_,?_,zb⟩
        · unfold entryMark;rw [←ht1,ed,decodePair]
        · rwa [←fe]
        · rwa [←ne]
      | refine ⟨2,by decide,at1 entryZ (G m),?_,?_,?_,zb⟩
        · unfold entryMark;rw [←ht2,ed,decodePair]
        · rwa [←fe]
        · rwa [←ne]
      | refine ⟨3,by decide,at1 entryZ (G m),?_,?_,?_,zb⟩
        · unfold entryMark;rw [←ht3,ed,decodePair]
        · rwa [←fe]
        · rwa [←ne]

#print axioms guardAdmitted
end PALogic.Spec.PA.Signed.FalsePlan
