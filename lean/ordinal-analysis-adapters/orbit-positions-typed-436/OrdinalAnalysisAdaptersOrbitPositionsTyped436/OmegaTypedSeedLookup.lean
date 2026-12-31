import OrdinalAnalysisAdaptersOrbitPositionsTyped436.OmegaTypedSeed
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PrependIndexTreeRep
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR NativeLongAsk.ParametricPR.Typed
open NativeLongAsk.OrderSemantic.OrbitPosition
open NativeQuery.NativeChurchBuilders (PairType)
open ClassicalBuchholz.GeneralNumeric
open Aperture.Bridge Aperture.Code
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def omegaDecor : Nat→Decorated
  | 0=>.leaf 1
  | n+1=>.succ (omegaPos (n+1)) (omegaDecor n)
def omegaQ : Nat→Nat→Nat := fun _ j=>omegaRank j+1
def omegaTopDecor : Decorated := .limit 0 (omegaQ 0) omegaDecor

theorem omegaDecorCoherent (n : Nat) : DecoratedCoherent omegaTags omegaQ (omegaPos n) (omegaDecor n) := by
  induction n with
  | zero=>exact .leaf _ (omegaPos_valid 0) (omegaKind_pos 0)
  | succ n ih=>exact .succ _ _ _ (omegaPos_valid (n+1)) (omegaKind_pos (n+1)) ih

theorem omegaTopCoherent : DecoratedCoherent omegaTags omegaQ 0 omegaTopDecor :=
  .limit _ _ _ rfl rfl omegaDecorCoherent

theorem omegaQStrict : HasTagCover omegaTags omegaQ := by
  intro i f hi hk j hj hlt
  rcases omega_validCases i hi with rfl|⟨k,rfl⟩
  · change TagCase.limit omegaPos=.limit f at hk
    cases hk
    rcases omega_validCases j hj with rfl|⟨m,rfl⟩
    · cases hlt
    · simp only [omegaQ,omegaRank_pos]
      exact (omega_before_pos m (m+1)).mpr (by omega)
  · change omegaKind (omegaPos k)=.limit f at hk
    rw [omegaKind_pos] at hk
    cases k <;> cases hk

def rawOmegaPos (n : Term) : Term := rawClosedUnary omegaPosPR n
def rawOmegaRank (n : Term) : Term := rawClosedUnary omegaRankPR n
theorem rawOmegaPosRep {n : Nat} {t : Term} (h : NumRep n t) : NumRep (omegaPos n) (rawOmegaPos t) := by
  have h':=rawClosedUnaryRep omegaPosPR t n h
  rwa [omegaPosPREval] at h'
theorem rawOmegaRankRep {n : Nat} {t : Term} (h : NumRep n t) : NumRep (omegaRank n) (rawOmegaRank t) := by
  have h':=rawClosedUnaryRep omegaRankPR t n h
  rwa [omegaRankPREval] at h'

def rawOmegaLadderStep : Term :=
  let i:=rawSucc (pairFstTerm CN J (.var 0))
  .lam (PairType CN J) (rawPair CN J i (rawJSucc (rawOmegaPos i) (pairSndTerm CN J (.var 0))))
def rawOmegaLadder (n : Term) : Term :=
  pairSndTerm CN J (.app (.app (.spec n (PairType CN J)) rawOmegaLadderStep)
    (rawPair CN J (NativeLongAsk.numeral 0) (rawJLeaf (NativeLongAsk.numeral 1))))

theorem omegaLadderStepTerm : (omegaLadderStep (g:=g) (Δ:=Δ) (Γ:=Γ)).term=rawOmegaLadderStep := by
  simp only [omegaLadderStep,omegaLadderMk,omegaLadderIdx,omegaLadderTree,rawOmegaLadderStep,rawOmegaPos,
    Tm.lam,Tm.var,rawJSuccTerm,codeUnaryTermRaw,cnSuccTerm]
  rfl
theorem omegaLadderTerm (n : Tm g Δ Γ CN) : (omegaLadder n).term=rawOmegaLadder n.term := by
  unfold omegaLadder rawOmegaLadder
  let p:=cnIter n (omegaLadderG _ _) omegaLadderStep (omegaLadderMk (cn 0) (jLeaf (cn 1)))
  have e:(omegaLadderTree p).term=pairSndTerm CN J p.term:=rfl
  change (omegaLadderTree p).term=_
  rw [e]
  dsimp only [p]
  rw [cnIterTerm,omegaLadderStepTerm]
  rfl

theorem rawOmegaLadderStepSub (f : Nat→Term) : rawOmegaLadderStep.sub f=rawOmegaLadderStep := by
  simp only [rawOmegaLadderStep,Term.sub,rawPairSub,rawJSuccSub,rawSuccSub,rawOmegaPos,rawClosedUnarySub,pairFstSub,pairSndSub]
  rfl

theorem rawOmegaLadderSub (n : Term) (f : Nat→Term) :
    (rawOmegaLadder n).sub f=rawOmegaLadder (n.sub f) := by
  simp only [rawOmegaLadder,Term.sub,pairSndSub,rawOmegaLadderStepSub,rawPairSub,rawJLeafSub,canonicalNumeralSub]

theorem rawOmegaLadderStepApply (p : Term) (vp : Value p) :
    Silent (.app rawOmegaLadderStep p)
      (let i:=rawSucc (pairFstTerm CN J p)
       rawPair CN J i (rawJSucc (rawOmegaPos i) (pairSndTerm CN J p))) := by
  let i:=rawSucc (pairFstTerm CN J (.var 0))
  have e:=silentBeta (PairType CN J) (rawPair CN J i (rawJSucc (rawOmegaPos i) (pairSndTerm CN J (.var 0)))) vp
  unfold Term.plug at e
  simp only [i,rawPairSub,rawJSuccSub,rawSuccSub,rawOmegaPos,rawClosedUnarySub,pairFstSub,pairSndSub,Term.sub] at e
  exact e

def OmegaPairRep (g : Nat) (n : Nat) (p : Term) : Prop :=
  Value p ∧ NumRep n (pairFstTerm CN J p) ∧ JRep g (omegaDecor n) (pairSndTerm CN J p)

theorem omegaPairMkRep (g : Nat) (n : Nat) (i j : Term) (hi : NumRep n i)
    (hj : JRep g (omegaDecor n) j) : OmegaPairRep g n (rawPair CN J i j) := by
  obtain ⟨iv,ei,ri⟩:=hi
  obtain ⟨jv,ej,vj,rj⟩:=hj
  refine ⟨.gen _ _,?_,?_⟩
  · have e:=rawPairUnroll CN J i j CN (f:=.lam CN (.lam J (.var 1))) (.lam _ _)
    exact numRepPrefix (silentTrans e (selectFst ei ri.1 ej vj)) ⟨iv,.refl _,ri⟩
  · have e:=rawPairUnroll CN J i j J (f:=.lam CN (.lam J (.var 0))) (.lam _ _)
    exact JRep.prefix (silentTrans e (selectSnd ei ri.1 ej vj)) ⟨jv,.refl _,vj,rj⟩

theorem rawOmegaLadderRep (g : Nat) (n : Nat) (t : Term) (ht : NumRep n t) :
    JRep g (omegaDecor n) (rawOmegaLadder t) := by
  have iter : ∀ k,∃ p,ValueIteration rawOmegaLadderStep k
      (rawPair CN J (NativeLongAsk.numeral 0) (rawJLeaf (NativeLongAsk.numeral 1))) p ∧ OmegaPairRep g k p := by
    intro k
    induction k with
    | zero=>exact ⟨_,.zero _ (.gen _ _),omegaPairMkRep g 0 _ _ (canonicalNumRep 0) (JRep.rawLeaf _ (canonicalNumRep 1))⟩
    | succ k ih=>
      obtain ⟨p,hp,r⟩:=ih
      let i:=rawSucc (pairFstTerm CN J p)
      have hi:=rawSuccRep _ r.2.1
      have hj:=JRep.rawSucc (rawOmegaPos i) (pairSndTerm CN J p) (rawOmegaPosRep hi) r.2.2
      exact ⟨_,.succ hp (rawOmegaLadderStepApply p r.1) (.gen _ _),omegaPairMkRep g (k+1) i _ hi hj⟩
  obtain ⟨p,hp,r⟩:=iter n
  have e:=numEliminate ht (PairType CN J) (.lam _ _) (.gen _ _) hp
  exact JRep.prefix (silentAppL (silentSpec e J) _) r.2.2

def rawOmegaCover : Term := .lam CN (rawSucc (rawOmegaRank (.var 0)))
def rawOmegaRoot : Term :=
  rawJLimit (NativeLongAsk.numeral 0) rawOmegaCover (.lam CN (rawOmegaLadder (.var 0)))
def rawOmegaLookup : Term :=
  .lam CN (rawChooseLazy J (.var 0) (rawOmegaRoot.ren (·+1)) (rawOmegaLadder (rawOmegaRank (.var 0))))

theorem omegaSeedLookupTerm : (omegaSeedLookup (g:=g) (Δ:=Δ) (Γ:=Γ)).term=rawOmegaLookup := by
  simp only [omegaSeedLookup,rawOmegaLookup,rawOmegaRoot,rawOmegaCover,rawOmegaRank,Tm.lam,
    chooseNumeralTerm,rawJLimitTerm,cnTerm,cnSuccTerm,codeUnaryTermRaw,omegaLadderTerm,
    Tm.weak,Tm.rename,Tm.var]

theorem rawOmegaCoverRep : MaskRep (omegaQ 0) rawOmegaCover := by
  intro n t ht
  obtain ⟨v,hv,vr⟩:=ht
  have e:=silentBeta CN (rawSucc (rawOmegaRank (.var 0))) vr.1
  unfold Term.plug at e
  simp only [rawSuccSub,rawOmegaRank,rawClosedUnarySub,Term.sub] at e
  exact numRepPrefix (silentTrans (silentAppR hv (.lam _ _)) e) (rawSuccRep _ (rawOmegaRankRep ⟨v,.refl _,vr⟩))

theorem rawOmegaRootRep (g : Nat) : JRep g omegaTopDecor rawOmegaRoot := by
  apply JRep.rawLimit _ _ _ (canonicalNumRep 0) rawOmegaCoverRep
  intro n t ht
  obtain ⟨v,hv,vr⟩:=ht
  have e:=silentBeta CN (rawOmegaLadder (.var 0)) vr.1
  unfold Term.plug at e
  simp only [rawOmegaLadderSub,Term.sub] at e
  exact JRep.prefix (silentTrans (silentAppR hv (.lam _ _)) e) (rawOmegaLadderRep g n v ⟨v,.refl _,vr⟩)

theorem omegaSeedLookupRep : IndexTreeRep omegaTags omegaQ g (omegaSeedLookup (g:=g) (Δ:=Δ) (Γ:=Γ)).term := by
  rw [omegaSeedLookupTerm]
  intro n hn t ht
  obtain ⟨v,hv,vr⟩:=ht
  have nv:NumRep n v:=⟨v,.refl _,vr⟩
  have e:=silentBeta CN (rawChooseLazy J (.var 0) (rawOmegaRoot.ren (·+1)) (rawOmegaLadder (rawOmegaRank (.var 0)))) vr.1
  unfold Term.plug at e
  simp only [rawChooseSub,Term.sub,termSubRen,termSubId,rawOmegaLadderSub,rawOmegaRank,rawClosedUnarySub] at e
  have h:=silentTrans (silentAppR hv (.lam _ _)) e
  have ch:=rawChooseLazyRun J v rawOmegaRoot (rawOmegaLadder (rawOmegaRank v)) nv
  rcases omega_validCases n hn with rfl|⟨k,rfl⟩
  · simp at ch
    exact ⟨_,omegaTopCoherent,JRep.prefix (silentTrans h ch) (rawOmegaRootRep g)⟩
  · rw [ite_eq_right (omegaPos_ne k)] at ch
    have rk:=rawOmegaRankRep nv
    rw [omegaRank_pos] at rk
    exact ⟨_,omegaDecorCoherent k,JRep.prefix (silentTrans h ch) (rawOmegaLadderRep g k _ rk)⟩

#print axioms omegaQStrict
#print axioms omegaSeedLookupRep
end NativeLongAsk.IterativeCollapseTerms
