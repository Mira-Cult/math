import OrdinalAnalysisAdaptersPAClockReflection436.SelectedSourceGuard
import OrdinalAnalysisAdaptersPAClockReflection436.MarkerConjChoice
import OrdinalAnalysisAdaptersPAClockReflection436.ProperRuleShape
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)

def LogicalTag (t:M):Prop:=t=lit 1∨t=lit 2∨t=lit 3∨t=lit 4∨t=lit 5
theorem logicalTagNZ (t:M)(h:LogicalTag t):t≠Z:=by
  rcases h with h|h|h|h|h <;> rw [h] <;> exact (litNe _ 0 (by decide))
theorem logicalTagNot6 (t:M)(h:LogicalTag t):t≠lit 6:=by
  rcases h with h|h|h|h|h <;> rw [h] <;> exact (litNe _ 6 (by decide))
theorem logicalTagNot7 (t:M)(h:LogicalTag t):t≠lit 7:=by
  rcases h with h|h|h|h|h <;> rw [h] <;> exact (litNe _ 7 (by decide))

theorem ruleLogicalShape (p j r:M)(h:ruleShape p j r)(t:LogicalTag (rtag r)):logicalShape p r:=by
  unfold ruleShape at h
  rw [ite_eq_right (logicalTagNZ _ t),ite_eq_right (logicalTagNot7 _ t),ite_eq_right (logicalTagNot6 _ t)] at h
  exact h.1
theorem logicalPrincipalNotAtomic (A t:M)(v:signedValid A)(h:viewTag A Z=t)(ht:LogicalTag t):F A≠lit 3∧¬SignedAtom A:=by
  have nz:viewTag A Z≠Z:=h ▸ logicalTagNZ _ ht
  have c:=principalCases A Z v nz
  generalize eq:viewTag A Z=t' at c
  cases c <;> constructor
  all_goals
    first
    | intro h; simp only [rawPos,rawNeg,fstPair] at h; exact litNe 0 3 (by decide) h
    | intro h; simp only [rawPos,rawNeg,fstPair] at h; exact litNe 1 3 (by decide) h
    | intro h
      have e:=h.2
      simp only [rawPos,rawNeg,sndPair,fstPair] at e
      first
      | exact e.elim (litNe 3 0 (by decide)) (litNe 3 1 (by decide))
      | exact e.elim (litNe 4 0 (by decide)) (litNe 4 1 (by decide))
      | exact e.elim (litNe 5 0 (by decide)) (litNe 5 1 (by decide))
theorem logicalMarkerInfo (L:CoreLeafOps)(f n p w k:M)
    (cover:at2 coveragePR (endM p) (candidateKey (pairN f n) w k (endM p))=O)
    (shape:ruleShape p Z (sourceView0 L p))(tag:LogicalTag (rtag (sourceView0 L p))):
    let m:=sourceMark L (pairN f n) p w k
    let a:=rprincipal (sourceView0 L p)
    member m w∧at3 goalMarkGuardPR (pairN f n) m k=O∧at1 goalMarkLiteralPR m=a∧
      at1 goalMarkKindPR m=rtag (sourceView0 L p)∧F a≠lit 3∧¬SignedAtom a:=by
  dsimp only
  have s:=ruleLogicalShape _ _ _ shape tag
  have no:=logicalPrincipalNotAtomic _ _ s.1 s.2.2 tag
  have hh:=coverageLookup _ _ _ _ _ cover s.2.1 no.1 no.2
  change member (sourceMark L (pairN f n) p w k) w∧_∧_ at hh
  have kind:=goalKindFromPrincipal _ _ _ _ hh.2.1 (fun h=>no.2 (hh.2.2 ▸ h))
  rw [hh.2.2] at kind
  exact ⟨hh.1,hh.2.1,hh.2.2,kind.trans s.2.2,no⟩

/-- The actual selected formula argument is not always the external proof
reply. For disjunction recover the side from the printed branch; for
existential use its stored witness. Inspects the literal rule shape. -/
theorem logicalBranchRead (p j r i:M)(h:ruleShape p j r)(t:LogicalTag (rtag r))
    (h4:rtag r=lit 4→j≠Z)(h5:rtag r=lit 5→j=Z)
    (arg:i=if rtag r=lit 2 then at2 rInversionIndexPR (rprincipal r) r
         else if rtag r=lit 4 then rwitness r else j):
    rbranch r=childOf (rprincipal r) i:=by
  have hs:=ruleLogicalShape _ _ _ h t
  have nz:viewTag (rprincipal r) Z≠Z:=hs.2.2 ▸ logicalTagNZ _ t
  have pc:=principalCases (rprincipal r) Z hs.1 nz
  have hp:=hs.2.2
  have sh:=h
  unfold ruleShape at sh
  rw [ite_eq_right (logicalTagNZ _ t),ite_eq_right (logicalTagNot7 _ t),ite_eq_right (logicalTagNot6 _ t)] at sh
  rcases t with t1|t2|t3|t4|t5
  · have hh:rbranch r=branchOf (rprincipal r) j:=by rw [t1,ite_eq_left (show (lit 1:M)=O from rfl)] at sh;exact sh.2
    rw [t1,ite_eq_right (litNe 1 2 (by decide)),ite_eq_right (litNe 1 4 (by decide))] at arg
    subst i
    rw [hh,branchOfExact]
    unfold childOf
    -- Tag is independent of reply; here it is conjunction.
    have vt:viewTag (rprincipal r) j=O:=by rw [viewTagRead,←viewTagRead (rprincipal r) Z,hp,t1];rfl
    rw [ite_eq_left vt]
    change (if j=Z then viewLeft (rprincipal r) j else viewRight (rprincipal r) j)=
      if viewTag (rprincipal r) j=lit 1∨viewTag (rprincipal r) j=lit 2 then
        if j=Z then viewLeft (rprincipal r) j else viewRight (rprincipal r) j else viewLeft (rprincipal r) j
    rw [vt];simp only [show (O:M)=lit 1 from rfl,true_or,eq_self,ite_true]
  · have hh:rbranch r=viewLeft (rprincipal r) Z∨rbranch r=viewRight (rprincipal r) Z:=by
      rw [t2,ite_eq_right (show (lit 2:M)≠O from litNe 2 1 (by decide)),ite_eq_left rfl] at sh;exact sh.2
    rw [t2,ite_eq_left rfl,rInversionIndexExact,t2,ite_eq_left rfl] at arg
    have e:∀u:M,viewLeft (rprincipal r) u=viewLeft (rprincipal r) Z∧viewRight (rprincipal r) u=viewRight (rprincipal r) Z:=by
      intro u
      have htag:viewTag (rprincipal r) Z=lit 2:=hp.trans t2
      generalize eA:rprincipal r=A at pc htag ⊢
      generalize ev:viewTag A Z=tt at pc htag
      cases pc
      case impPos a b =>
        simp only [viewLeft,viewRight,principalImpPos,pv,fstPair,sndPair]
        exact ⟨trivial,trivial⟩
      all_goals
        first
        | exact False.elim (litNe 1 2 (by decide) htag)
        | exact False.elim (litNe 4 2 (by decide) htag)
        | exact False.elim (litNe 5 2 (by decide) htag)
        | exact False.elim (litNe 3 2 (by decide) htag)
    have vt:viewTag (rprincipal r) i=lit 2:=by rw [viewTagRead,←viewTagRead (rprincipal r) Z,hp,t2]
    unfold childOf
    change rbranch r=if viewTag (rprincipal r) i=lit 1∨viewTag (rprincipal r) i=lit 2 then
      if i=Z then viewLeft (rprincipal r) i else viewRight (rprincipal r) i else viewLeft (rprincipal r) i
    rw [vt,ite_eq_left (.inr rfl),(e i).1,(e i).2]
    by_cases left:rbranch r=viewLeft (rprincipal r) Z
    · rw [ite_eq_left left] at arg
      rw [ite_eq_left arg];exact left
    · rw [ite_eq_right left] at arg
      rw [ite_eq_right (arg ▸ (show (O:M)≠Z from Equations.nz _))]
      exact hh.resolve_left left
  · have hh:rbranch r=viewLeft (rprincipal r) j:=by
      rw [t3,ite_eq_right (show (lit 3:M)≠O from litNe 3 1 (by decide)),ite_eq_right (litNe 3 2 (by decide)),ite_eq_left rfl] at sh;exact sh.2.2
    rw [t3,ite_eq_right (litNe 3 2 (by decide)),ite_eq_right (litNe 3 4 (by decide))] at arg
    subst i
    have vt:viewTag (rprincipal r) j=lit 3:=by rw [viewTagRead,←viewTagRead (rprincipal r) Z,hp,t3]
    unfold childOf
    change rbranch r=(if viewTag (rprincipal r) j=lit 1∨viewTag (rprincipal r) j=lit 2 then _ else viewLeft (rprincipal r) j)
    rw [vt,ite_eq_right (fun h=>h.elim (litNe 3 1 (by decide)) (litNe 3 2 (by decide)))]
    exact hh
  · have hh:rbranch r=viewLeft (rprincipal r) (rwitness r):=by
      rw [t4,ite_eq_right (show (lit 4:M)≠O from litNe 4 1 (by decide)),ite_eq_right (litNe 4 2 (by decide)),ite_eq_right (litNe 4 3 (by decide)),ite_eq_left rfl,condNZ (h4 t4)] at sh
      exact sh.2
    rw [t4,ite_eq_right (litNe 4 2 (by decide)),ite_eq_left rfl] at arg
    subst i
    have vt:viewTag (rprincipal r) (rwitness r)=lit 4:=by rw [viewTagRead,←viewTagRead (rprincipal r) Z,hp,t4]
    unfold childOf
    change rbranch r=(if viewTag (rprincipal r) (rwitness r)=lit 1∨viewTag (rprincipal r) (rwitness r)=lit 2 then _ else viewLeft (rprincipal r) (rwitness r))
    rw [vt,ite_eq_right (fun h=>h.elim (litNe 4 1 (by decide)) (litNe 4 2 (by decide)))]
    exact hh
  · have hh:rbranch r=viewLeft (rprincipal r) Z:=by
      rw [t5,ite_eq_right (show (lit 5:M)≠O from litNe 5 1 (by decide)),ite_eq_right (litNe 5 2 (by decide)),ite_eq_right (litNe 5 3 (by decide)),ite_eq_right (litNe 5 4 (by decide)),ite_eq_left rfl] at sh
      exact sh.2
    rw [t5,ite_eq_right (litNe 5 2 (by decide)),ite_eq_right (litNe 5 4 (by decide)),h5 t5] at arg
    subst i
    unfold childOf
    change rbranch r=(if viewTag (rprincipal r) Z=lit 1∨viewTag (rprincipal r) Z=lit 2 then _ else viewLeft (rprincipal r) Z)
    rw [hp,t5,ite_eq_right (fun h=>h.elim (litNe 5 1 (by decide)) (litNe 5 2 (by decide)))]
    exact hh

#print axioms logicalMarkerInfo
#print axioms logicalBranchRead
end PALogic.Spec.PA.Signed.FalsePlan
