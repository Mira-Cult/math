import OrdinalAnalysisAdaptersPAClockReflection436.PairedProperShape
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
namespace PALogic.Spec.PA.Signed.PairedProper
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.PairedIdentity
open PALogic.Spec.PA.Signed.NormalizedIdentity (normalM pendingM originalP replyP modeP original reply mode normalFields pendingFields viewM)
open PALogic.Spec.PA.Signed.Preproof (rtag rprincipal rwitness rbranch literalTruth literalTruthRead ruleShape terminalGood logicalShape)
open Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem terminalTruth (s i:M)(h:Valid s)(z:F (ruleM s i)=Z):
    member (rprincipal (ruleM s i)) (endM s)∧literalTruth (rprincipal (ruleM s i)):=by
  have term:=terminalRule s i h z
  change member (rprincipal (ruleM s i)) (endM s)∧_ at term
  refine ⟨term.1,(literalTruthRead _).mpr (.inr ⟨?_,pairTerminalValid s i h z,term.2.1,?_⟩)⟩
  · unfold rprincipal
    rcases term.2.2 with ⟨e,_⟩|⟨e,_⟩
    · rw [e];exact leSucc (leZ _)
    · rw [e];exact leR _
  · unfold rprincipal
    rcases term.2.2 with ⟨e,t⟩|⟨e,t⟩
    · rw [ite_eq_left t];exact e
    · rw [ite_eq_right t];exact e

theorem actualRuleShape (s i p:M)(h:Valid s)(ends:Preproof.endM p=endM s):
    ruleShape p i (ruleM s i):=by
  unfold ruleShape
  dsimp only
  by_cases z:rtag (ruleM s i)=Z
  · rw [ite_eq_left z]
    have t:=terminalTruth s i h z
    exact .inl ⟨ends.symm ▸ t.1,t.2⟩
  · rw [ite_eq_right z]
    have hs:=liveShape s i h z
    have tags:rtag (ruleM s i)≠lit 7∧rtag (ruleM s i)≠lit 6:=by
      rcases casesValid s h with ⟨q,hq,rfl⟩|⟨q,j,hq,t,rfl⟩
      · have nz: F (pairRule (G q) i)≠Z:=(liveNormal q i).mp z
        rw [ruleNormal,ite_eq_right nz,rtag,viewM,fstPair]
        rcases (pairedLocalRule q i hq.1 nz).2.2.1 with a|a|a|a|a <;> rw [a]
        · exact ⟨litNe 1 7 (by decide),litNe 1 6 (by decide)⟩
        · exact ⟨litNe 2 7 (by decide),litNe 2 6 (by decide)⟩
        · exact ⟨litNe 3 7 (by decide),litNe 3 6 (by decide)⟩
        · exact ⟨litNe 4 7 (by decide),litNe 4 6 (by decide)⟩
        · exact ⟨litNe 5 7 (by decide),litNe 5 6 (by decide)⟩
      · rw [rulePending,rtag,viewM,fstPair];exact ⟨litNe 2 7 (by decide),litNe 2 6 (by decide)⟩
    rw [ite_eq_right tags.1,ite_eq_right tags.2]
    exact ⟨⟨hs.1,ends.symm ▸ hs.2.1,hs.2.2.1⟩,hs.2.2.2⟩

/-- Stable selected rule data across every reply, including when the
physical dispatcher subsequently rereads a fixed inversion index. -/
theorem stableSelected (s i j:M)(h:Valid s):
    rtag (ruleM s i)=rtag (ruleM s j)∧
    (rtag (ruleM s i)≠Z → rtag (ruleM s i)≠lit 7 → rprincipal (ruleM s i)=rprincipal (ruleM s j))∧
    (rtag (ruleM s i)=lit 4 → rwitness (ruleM s i)=rwitness (ruleM s j))∧
    (rtag (ruleM s i)=lit 2∨rtag (ruleM s i)=lit 5 → rbranch (ruleM s i)=rbranch (ruleM s j)):=by
  rcases casesValid s h with ⟨q,hq,rfl⟩|⟨q,k,hq,t,rfl⟩
  · have eq:=rawTagStable (G q) i j
    by_cases z:F (pairRule (G q) i)=Z
    · rw [ruleNormal,ruleNormal,ite_eq_left z,ite_eq_left (eq.symm.trans z)]
      exact ⟨rfl,fun _ _=>rfl,fun _=>rfl,fun _=>rfl⟩
    · have z':F (pairRule (G q) j)≠Z:=fun t=>z (eq.trans t)
      rw [ruleNormal,ruleNormal,ite_eq_right z,ite_eq_right z']
      simp only [rtag,rprincipal,rwitness,rbranch,viewM,sndPair,fstPair]
      refine ⟨eq,fun _ _=>True.intro,?_,?_⟩
      · intro t
        obtain ⟨ph,_⟩:=existentialPhase q i hq.1 t
        rw [pairWitnessRead,pairWitnessRead,ph,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_right (show (O:M)≠Z from Equations.nz _)]
      · intro t
        have noI:F (pairRule (G q) i)≠lit 4:=by
          rcases t with t|t <;> rw [t]
          · exact litNe 2 4 (by decide)
          · exact litNe 5 4 (by decide)
        have noJ:F (pairRule (G q) j)≠lit 4:=fun e=>noI (eq.trans e)
        have ni:nextKind (normalM q) i=Z:=by rw [nextKindNormal,ite_eq_right (fun e=>noI e.1)]
        have nj:nextKind (normalM q) j=Z:=by rw [nextKindNormal,ite_eq_right (fun e=>noJ e.1)]
        have ni':F (pairRule (G q) i)≠O:=by rcases t with t|t <;> rw [t] <;> first | exact litNe 2 1 (by decide) | exact litNe 5 1 (by decide)
        have nj':F (pairRule (G q) j)≠O:=fun e=>ni' (eq.trans e)
        rw [ni,nj,ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm),ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm),
          rawBranch,rawBranch,ite_eq_right ni',ite_eq_right nj',rawNonquantView q i j hq.1 (.inr t)]
  · rw [rulePending,rulePending]
    exact ⟨rfl,fun _ _=>rfl,fun _=>rfl,fun _=>rfl⟩

#print axioms actualRuleShape
#print axioms stableSelected
end PALogic.Spec.PA.Signed.PairedProper
