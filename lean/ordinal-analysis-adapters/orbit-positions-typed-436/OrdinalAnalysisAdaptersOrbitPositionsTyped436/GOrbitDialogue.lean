import OrdinalAnalysisAdaptersOrbitPositionsTyped436.CoherentDialogueRank
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DescriptorSemantics
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.OrderSemantic.OrbitPosition NativeLongAsk.ParametricPR.Typed
open Ordinal
open scoped Ordinal
noncomputable section

def readOrbitAt (x : Term) : Term :=
  readDecorated 0 (.app (rawProject IndexFields IndexFn 0 (.app typedGOrbitProgram.term x)) (numeral 0))

def gOrbitDialogue : Term := .ask (.lam CN (readOrbitAt (.var 0)))

theorem readDecoratedTyped {g : Nat} {Γ : List Ty} {t : Term}
    (h : GTyped g [] Γ t J) : GTyped g [] Γ (readDecorated g t) CN := by
  have a := (readLeafTyped g).ren (Γ':=Γ) id (fun i A hi=>by simp at hi)
  have b := (readSuccTyped g).ren (Γ':=Γ) id (fun i A hi=>by simp at hi)
  have c := (readLimitTyped g).ren (Γ':=Γ) id (fun i A hi=>by simp at hi)
  have la : GTyped g [] Γ readLeaf (.arr CN DialogueThunk) := by
    change GTyped g [] Γ (readLeaf.ren id) _
    exact a
  have lb : GTyped g [] Γ readSucc (arrows [CN,DialogueThunk] DialogueThunk) := by
    change GTyped g [] Γ (readSucc.ren id) _
    exact b
  have lc : GTyped g [] Γ readLimit (arrows [CN,.arr CN CN,.arr CN DialogueThunk] DialogueThunk) := by
    change GTyped g [] Γ (readLimit.ren id) _
    exact c
  have hs : GTyped g [] Γ (.spec t DialogueThunk) (arrows (JHandlers DialogueThunk) DialogueThunk) :=
    .spec h (dialogueThunkG g)
  change GTyped g [] Γ (.app (.app (.app (.app (.spec t DialogueThunk) readLeaf) readSucc) readLimit) (numeral 0)) CN
  have hn : GTyped g [] Γ (numeral 0) CN := by rw [←cnTerm (g:=g) (Δ:=[]) (Γ:=Γ)];exact (cn 0).typed
  exact .app (.app (.app (.app hs la) lb) lc) hn

theorem gOrbitDialogueTyped : GTyped 0 [] [] gOrbitDialogue CN := by
  unfold gOrbitDialogue
  refine .ask (.lam (cnGraded _ _) (readDecoratedTyped ?_))
  let p : Tm 0 [] [CN] IndexTy := (typedGOrbitProgram.weak CN).app (Tm.var 0 rfl (cnGraded _ _))
  have e : p.term=.app typedGOrbitProgram.term (.var 0) := by
    simp only [p,Tm.app,Tm.weak,Tm.rename,Tm.var,closedTmRen]
  have h := ((IndexView.unpack p).lookup.app (cn 0)).typed
  change GTyped 0 [] [CN] (.app (IndexView.unpack p).lookup.term (cn 0).term) J at h
  rw [indexUnpackLookup,e,cnTerm] at h
  exact h

theorem readDecoratedSub (g : Nat) (t : Term) (s : Nat→Term) :
    (readDecorated g t).sub s=readDecorated g (t.sub s) := by
  unfold readDecorated JAnswer.run JAnswer.handlers dialogueAnswer
  simp only [apps, Term.sub,readLeaf,readSucc,readLimit,Term.upSub,canonicalNumeralSub]
  rfl

theorem readOrbitSub (x : Term) (s : Nat→Term) :
    (readOrbitAt x).sub s=readOrbitAt (x.sub s) := by
  unfold readOrbitAt
  rw [readDecoratedSub]
  simp only [Term.sub,canonicalNumeralSub]
  rw [rawProjectSub _ _ _ _ _ (by decide)]
  simp only [Term.sub,closedTmSub]

theorem readOrbitAtExact (n : Nat) :
    ∃ d, DecoratedCoherent (hostIteration n).tags (orbitCover n) 0 d ∧
      DDialogue d (readOrbitAt (numeral n)) := by
  obtain ⟨x,ex,vx,hx⟩:=typedGOrbitCalibrated n (numeral n) (canonicalNumRep n)
  have hv : (hostIteration n).index.valid 0=true := by
    rw [←(hostIteration n).topEq]
    exact (hostIteration n).greatest.valid
  obtain ⟨d,hd,hr⟩:=hx.2.2.2.2 0 hv (numeral 0) (canonicalNumRep 0)
  rw [indexUnpackLookup] at hr
  have hp:=rawProjectPrefix IndexFields IndexFn 0 ex
  have hp':=silentAppL hp (numeral 0)
  exact ⟨d,hd,readDecoratedRep (hr.prefix hp')⟩

theorem orbitDialogueExact :
    ∃ ds : Nat→Decorated, (∀ n,DecoratedCoherent (hostIteration n).tags (orbitCover n) 0 (ds n)) ∧
      DDialogue (.limit 0 id ds) gOrbitDialogue := by
  choose ds hds using readOrbitAtExact
  refine ⟨ds,fun n=>(hds n).1,?_⟩
  unfold gOrbitDialogue
  refine .limit (.refl _) (.lam _ _) ?_
  intro n
  have e:=silentBeta CN (readOrbitAt (.var 0)) (canonicalNumValue n).1
  unfold Term.plug at e
  rw [readOrbitSub] at e
  exact ((hds n).2).prefix e

theorem gOrbitRank :
    ∃ q : QuietGraph.QuietState, Silent gOrbitDialogue q.val ∧
      NativeConcreteOrdinal.sourceOrdinalRank QuietGraph.source q =
        ⨆ n, (hostIteration n).height+1 := by
  obtain ⟨ds,hc,hd⟩:=orbitDialogueExact
  obtain ⟨q,hq⟩:=QuietGraph.existsQuiet _ hd.safe.1 hd.safe.2
  refine ⟨q,hq,(hd.rank q hq).trans ?_⟩
  change (⨆ n, decoratedRank (ds n)+1)=_
  congr 1
  funext n
  let := (hostIteration n).wo
  rw [tagPositionExact (hostIteration n).tags (hostIteration n).encoding
    (hostIteration n).immediate (orbitCover n) (orbitCoverStrict n) (hc n)]
  congr 1
  exact congrArg (Ordinal.typein (@tagLT (hostIteration n).index)) (Subtype.ext (hostIteration n).topEq.symm)

theorem gOrbitRankSup :
    ∃ q : QuietGraph.QuietState, Silent gOrbitDialogue q.val ∧
      NativeConcreteOrdinal.sourceOrdinalRank QuietGraph.source q =
        ⨆ n, (hostIteration n).height := by
  obtain ⟨q,hq,he⟩:=gOrbitRank
  refine ⟨q,hq,he.trans ?_⟩
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    exact (Order.add_one_le_of_lt (hostIteration_strict n)).trans (Ordinal.le_iSup _ (n+1))
  · exact Ordinal.iSup_le fun n=>(lt_add_one _).le.trans (Ordinal.le_iSup _ n)

#print axioms gOrbitRankSup
#print axioms gOrbitDialogueTyped
#print axioms orbitDialogueExact
#print axioms gOrbitRank
end
end NativeLongAsk.IterativeCollapseTerms
