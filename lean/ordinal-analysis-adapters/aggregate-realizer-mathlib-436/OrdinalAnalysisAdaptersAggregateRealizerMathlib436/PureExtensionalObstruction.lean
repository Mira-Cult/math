import PureSwitchOrder
import AggregateCalibration
import OrbitRankObstruction
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.NativeRankLoss
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 10000
set_option linter.style.haveILetI false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis Ordinal Aperture.Bridge
open OrderGradedTyping OrderFormation OrderPotential
open NativeQuery.DynamicFiniteReader NativeQuery.NativeSyntaxPrimcodable
open OrdinalAnalysis.Continuation OrdinalAnalysis.Continuation.ReturnTree
open Nat.Partrec (Code)
open scoped NativeQuery.NativeSyntaxPrimcodable
noncomputable section

theorem switchSumComputable (p : PR 2) (t : Term) :
    Computable (fun c : Nat=>switchSum p c t) := by
  unfold switchSum switchBody orderIfZero
  exact termAppPR.to_comp.comp (Computable.const (Term.var 5))
    (termLamPR.to_comp.comp (Computable.const CN)
      (termAppPR.to_comp.comp
        (termAppPR.to_comp.comp (Computable.const (Term.var 3))
          (termAppPR.to_comp.comp
            (termAppPR.to_comp.comp
              (termAppPR.to_comp.comp
                (termSpecPR.to_comp.comp (readerCountComputable p) (Computable.const _))
                (Computable.const _)) (Computable.const _)) (Computable.const _)))
        (Computable.const (Term.var 2))))

def haltRoot {g : Nat} (p : PR 2) (c : Code) (t : RootExpr g) : RootExpr g :=
  switchRoot p (Encodable.encode c) t

theorem haltRootComputable {g : Nat} (p : PR 2) (t : RootExpr g) :
    Computable (fun c : Code=>(haltRoot p c t).term) :=
  (switchSumComputable p t.term).comp Computable.encode

theorem haltRootNone {g : Nat} (p : PR 2)
    (hp : ∀ c n,test p c n=firstSeen (Denumerable.ofNat Code c) n)
    (c : Code) (t : RootExpr g) (hn : ¬(c.eval 0).Dom) :
    (haltRoot p c t).ord=(omegaRoot g).ord := by
  apply switchNoHit
  intro n
  rw [hp,Denumerable.ofNat_encode,firstSeenNoHalt c hn]

theorem haltRootSome {g : Nat} (p : PR 2)
    (hp : ∀ c n,test p c n=firstSeen (Denumerable.ofNat Code c) n)
    (c : Code) (t : RootExpr g) (hh : (c.eval 0).Dom) :
    (haltRoot p c t).ord=(repeatRoot t).ord := by
  obtain ⟨n,hn⟩:=(haltSeenExact c).mpr hh
  have ex : ∃ n,haltSeen c n=true:=⟨n,hn⟩
  let s:=Nat.find ex
  have hs:haltSeen c s=true:=Nat.find_spec ex
  have hm (i : Nat) (hi:i<s):haltSeen c i=false := by
    cases e:haltSeen c i with
    | false=>rfl
    | true=>exact False.elim (Nat.not_le_of_lt hi (Nat.find_min' ex e))
  have hz : s≠0 := by intro e; simp [e,haltSeen,Nat.Partrec.Code.evaln] at hs
  apply switchEventually _ _ _ s
  intro n h
  rw [hp,Denumerable.ofNat_encode,firstSeenLeast c hs hm]
  simp only [h,ite_true]
  exact hz

theorem omegaSquareStrict : (Ordinal.omega0:Ordinal.{0})<Ordinal.omega0*Ordinal.omega0 := by
  have h : (Ordinal.omega0:Ordinal.{0})*1<Ordinal.omega0*Ordinal.omega0 :=
    mul_lt_mul_of_pos_left (by simpa only [Nat.cast_one] using Ordinal.natCast_lt_omega0 1) Ordinal.omega0_pos
  simp at h ⊢

/-- Equality is undecidable for actual grade-zero pure order terms in
the exact historical numerical coding. -/
theorem noPureRootEquality (q : Term→Term→Bool) (hq : Computable₂ q)
    (exactEq : ∀ a b : RootExpr 0,q a.term b.term=true ↔ a.ord=b.ord) : False := by
  obtain ⟨p,hp⟩:=firstSeenLiteral
  let W:=omegaRoot 0
  let H (c : Code):=haltRoot p c W
  let f (c : Code):=q (H c).term W.term
  have hf : Computable f := hq.comp (haltRootComputable p W) (Computable.const _)
  apply ComputablePred.halting_problem 0
  have htest : ComputablePred (fun c=>f c=true):=ComputablePred.computable_iff.mpr ⟨f,hf,rfl⟩
  apply htest.not.of_eq
  intro c
  change (¬q (H c).term W.term=true) ↔ (c.eval 0).Dom
  rw [exactEq]
  by_cases h:(c.eval 0).Dom
  · rw [show (H c).ord=(repeatRoot W).ord from haltRootSome p hp c W h]
    rw [show W.ord=Ordinal.omega0 from omegaRootOrd _,
      show (repeatRoot W).ord=Ordinal.omega0*Ordinal.omega0 from omegaSquareOrd _]
    exact iff_of_true (ne_of_gt omegaSquareStrict) h
  · rw [show (H c).ord=W.ord from haltRootNone p hp c W h]
    simp [h]

open AggregateCalibration
theorem orderTypeCongr {A B : RelationalOrder.{0}} (h : A=B)
    (ha : WellFounded A.lt) (hb : WellFounded B.lt) : orderType A ha=orderType B hb := by
  subst B
  rfl
theorem stageRootOrd {g : Nat} (i : Stage g) :
    ∃ t : RootExpr g,t.ord=stageType i := by
  let p:=i.2.val
  let t : RootExpr g:=⟨ordinaryWrap p.term,ordinaryWrapG (synthGraded i.2.property),ordinaryWrapPure p.pure⟩
  have he:=ordinarySemanticStageMeaning i.2.property
  have hv : t.value=potentialValue p:=Run.unique t.eval he.2.1
  have hA := Meaning.unique t.meaning (hv.symm ▸ he.2.2)
  -- Both orders are the same interpretation of the same actual value.
  refine ⟨t,?_⟩
  change orderType t.order t.meaning.wf=orderType (potentialOrder p) (potentialOrderWF p)
  exact orderTypeCongr hA _ _

theorem pureRootCofinal (g : Nat) (a : Ordinal.{0}) (ha : a<NativeLongAsk.HistoricalQuietGraph.gradeNorm (g+2)) :
    ∃ t : RootExpr g,a<t.ord := by
  rw [normClockCeiling,←aggregateGradeExact] at ha
  change a<⨆ i : Stage g,stageType i at ha
  obtain ⟨i,hi⟩:=Ordinal.lt_iSup_iff.mp ha
  obtain ⟨t,ht⟩:=stageRootOrd i
  exact ⟨t,ht.symm ▸ hi⟩

/-- No extensional effective majorant into a decidable equality
notation below the calibrated ceiling, for the actual pure grammar. -/
theorem noPureExtensionalMajorant (g : Nat) (m : Term→Nat) (hm : Computable m)
    (out : Nat→Ordinal.{0}) (q : Nat→Nat→Bool) (hq : Computable₂ q)
    (validEq : ∀ a b : RootExpr g,q (m a.term) (m b.term)=true ↔ out (m a.term)=out (m b.term))
    (major : ∀ a : RootExpr g,a.ord≤out (m a.term) ∧ out (m a.term)<NativeLongAsk.HistoricalQuietGraph.gradeNorm (g+2))
    (extensional : ∀ a b : RootExpr g,a.ord=b.ord → out (m a.term)=out (m b.term)) : False := by
  obtain ⟨p,hp⟩:=firstSeenLiteral
  exact OrdinalAnalysis.OrbitRank.noExtensionalMajorant RootExpr.ord _ (pureRootCofinal g)
    (omegaRoot g) repeatRoot (haltRoot p) (omegaRootOrd g) repeatMajor
    (fun c t h=>haltRootSome p hp c t h) (fun c t h=>haltRootNone p hp c t h)
    (fun t=>m t.term) out q hq validEq (fun t=>hm.comp (haltRootComputable p t)) major extensional

#print axioms haltRootComputable
#print axioms noPureRootEquality
#print axioms pureRootCofinal
#print axioms noPureExtensionalMajorant
end
end NativeLongAsk.OrderSemantic
