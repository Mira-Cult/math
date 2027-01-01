import OrdinalAnalysisAdaptersPAClockReflection436.MarkerRosterSuccess
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.Signed
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)

def initialMarker (f n:M):M:=entryMark 0 f n Z
def initialRoster (f n:M):M:=consN (initialMarker f n) Z
def initialRosterPR : PR 2:=inc (pair (pair .zero (entryDataPR (.proj 0) (.proj 1) .zero)) .zero)
theorem initialRosterExact (f n:M):at2 initialRosterPR f n=initialRoster f n:=by
  unfold initialRosterPR at2 entryDataPR initialRoster initialMarker entryMark entryData
  simp only [incE,pairE,Equations.zero,Equations.proj]
  unfold consN
  rfl

theorem coverageSeed (f n k seq:M)(hf:f≤ₚk)(hn:n≤ₚk)
    (shape:∀a:M,member a seq→a=goalStart f∨F a=lit 3):
    at2 coveragePR seq (candidateKey (pairN f n) (initialRoster f n) k seq)=O:=by
  apply (coverageExact _ _ _ _).mpr
  intro a ha
  rcases shape a ha with e|e
  · subst a
    right;right
    refine ⟨initialMarker f n,memberHead _ _,?_,?_⟩
    · exact guardEntry _ _ _ _ 0 (by decide) hf hn (leZ _)
    · exact literalEntry0 _ _ _
  · exact .inl e

theorem coverageLookup (q w k seq a:M)(h:at2 coveragePR seq (candidateKey q w k seq)=O)
    (ha:member a seq)(nr:F a≠lit 3)(na:¬SignedAtom a):
    let m:=at2 rosterFindPR w (candidateKey q w k a)
    member m w∧at3 goalMarkGuardPR q m k=O∧at1 goalMarkLiteralPR m=a:=by
  rcases (coverageExact _ _ _ _).mp h a ha with e|e|e
  · exact False.elim (nr e)
  · exact False.elim (na e.1)
  · exact rosterFindExact _ _ _ _ e

/-- One actual logical branch uses the numerical marker lookup and adds
precisely its new signed principal child. Old marker witnesses stay
valid as the proof resource cap increases. -/
theorem coverageLogicStep (f n w k l seq seq' a i:M)
    (h:at2 coveragePR seq (candidateKey (pairN f n) w k seq)=O)
    (ha:member a seq)(nr:F a≠lit 3)(na:¬SignedAtom a)
    (ns:at2 successRosterPR w (successKey (pairN f n) w k)≠O)
    (hk:k≤ₚl)(hi:i≤ₚl)
    (live:at1 goalMarkKindPR (at2 rosterFindPR w (candidateKey (pairN f n) w k a))≠Z)
    (choose:(at1 goalMarkKindPR (at2 rosterFindPR w (candidateKey (pairN f n) w k a))=lit 1∨
      at1 goalMarkKindPR (at2 rosterFindPR w (candidateKey (pairN f n) w k a))=lit 3)→
        i=at1 goalMarkChoicePR (at2 rosterFindPR w (candidateKey (pairN f n) w k a)))
    (subset:∀b:M,member b seq'→member b seq∨b=childOf a i∨F b=lit 3):
    let m':=at2 goalMarkNextPR (at2 rosterFindPR w (candidateKey (pairN f n) w k a)) i
    at2 coveragePR seq' (candidateKey (pairN f n) (consN m' w) l seq')=O:=by
  dsimp only
  obtain ⟨hm,hg,hl⟩:=coverageLookup _ _ _ _ _ h ha nr na
  obtain ⟨hg',hl'⟩:=goalMarkLocal f n _ i k l hg live choose hk hi (rosterNoSuccess _ _ _ _ ns hm hg)
  rw [hl] at hl'
  apply (coverageExact _ _ _ _).mpr
  intro b hb
  rcases subset b hb with old|e|abs
  · exact coveredMono _ _ _ _ _ _ ((coverageExact _ _ _ _).mp h _ old) hk (fun m hm=>memberTail _ _ _ hm)
  · subst b
    right;right
    exact ⟨_,memberHead _ _,hg',hl'.symm⟩
  · exact .inl abs

theorem coverageOrdinaryStep (q w k l seq seq' a:M)
    (h:at2 coveragePR seq (candidateKey q w k seq)=O)(hk:k≤ₚl)
    (new:Covered q w l a)
    (subset:∀b:M,member b seq'→member b seq∨b=a∨F b=lit 3):
    at2 coveragePR seq' (candidateKey q w l seq')=O:=by
  apply (coverageExact _ _ _ _).mpr
  intro b hb
  rcases subset b hb with old|rfl|abs
  · exact coveredMono _ _ _ _ _ _ ((coverageExact _ _ _ _).mp h _ old) hk (fun _ hm=>hm)
  · exact new
  · exact .inl abs

theorem coveredTrueAtomImpossible (f n w k a:M)
    (h:Covered (pairN f n) w k a)(atom:SignedAtom a)
    (truth:(F a=Z∧Identity.atomTruth (G a) Z)∨(F a=O∧¬Identity.atomTruth (G a) Z)):False:=by
  have falsehood:=coveredAtomFalse _ _ _ _ _ h atom
  rcases truth with ⟨sg,t⟩|⟨sg,t⟩ <;> rcases falsehood with ⟨sf,hf⟩|⟨sf,hf⟩
  · exact hf t
  · exact Equations.nz _ (sf.symm.trans sg)
  · exact Equations.nz _ (sg.symm.trans sf)
  · exact t hf

/-- At rank zero cut, choose the false atomic polarity or absence.
The finite resource membership relation is not used as truth: all
natural numbers count as available, while cap/readiness separately
pays every actual source move. -/
def cutChoicePR : PR 1:=bitOr (eqGuard first (constant 3)) atomicMarkPR
def cutBranchPR : PR 1:=eqIf cutChoicePR (constant 1) (.proj 0) flipPR
theorem cutChoiceExact (a:M):at1 cutChoicePR a=O↔F a=lit 3∨SignedAtom a∧AtomFalse a:=by
  unfold cutChoicePR eqGuard at1
  rw [bitOrEval,eqGuardEval,constE]
  change F a=lit 3∨at1 atomicMarkPR a=O↔_
  rw [atomicMarkExact]
theorem cutBranchExact (a:M):at1 cutBranchPR a=if at1 cutChoicePR a=O then a else flipM a:=by
  unfold cutBranchPR at1;rw [eqIfE',constE,Equations.proj];rfl

theorem atomicFlipFalse (a:M)(ha:SignedAtom a)(h:¬AtomFalse a):SignedAtom (flipM a)∧AtomFalse (flipM a):=by
  have e:pairN (F a) (G a)=a:=decodePair _
  rcases ha.1 with sg|sg
  · have e':pairN Z (G a)=a:=by rw [←sg];exact e
    have fl:flipM a=pairN O (G a):=by conv_lhs=>rw [←e'];exact flipZero _
    rw [fl]
    unfold SignedAtom AtomFalse
    rw [fstPair,sndPair]
    refine ⟨⟨.inr rfl,ha.2⟩,.inr ⟨rfl,?_⟩⟩
    by_contra hn
    exact h (.inl ⟨sg,hn⟩)
  · have e':pairN O (G a)=a:=by rw [←sg];exact e
    have fl:flipM a=pairN Z (G a):=by conv_lhs=>rw [←e'];exact flipOne _
    rw [fl]
    unfold SignedAtom AtomFalse
    rw [fstPair,sndPair]
    exact ⟨⟨.inl rfl,ha.2⟩,.inl ⟨rfl,fun t=>h (.inr ⟨sg,t⟩)⟩⟩

theorem cutBranchCovered (q w k a:M)(ha:SignedAtom a∨F a=lit 2∨F a=lit 3):
    Covered q w k (at1 cutBranchPR a):=by
  rw [cutBranchExact]
  by_cases h:at1 cutChoicePR a=O
  · rw [ite_eq_left h]
    rcases (cutChoiceExact _).mp h with h|h
    · exact .inl h
    · exact .inr (.inl h)
  · rw [ite_eq_right h]
    rcases ha with hA|h2|h3
    · exact .inr (.inl (atomicFlipFalse _ hA (fun hf=>h ((cutChoiceExact _).mpr (.inr ⟨hA,hf⟩)))))
    · have e:pairN (lit 2) (G a)=a:=by rw [←h2,decodePair]
      left
      have eq:flipM a=pairN (lit 3) (G a):=by conv_lhs=>rw [←e];exact flipTwo _
      rw [eq,fstPair]
    · exact False.elim (h ((cutChoiceExact _).mpr (.inl h3)))

#print axioms coverageSeed
#print axioms coverageLogicStep
#print axioms coveredTrueAtomImpossible
#print axioms cutBranchCovered
end PALogic.Spec.PA.Signed.FalsePlan
