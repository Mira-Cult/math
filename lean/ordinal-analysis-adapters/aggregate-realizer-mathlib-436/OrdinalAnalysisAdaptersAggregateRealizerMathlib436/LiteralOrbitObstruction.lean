import OrdinalAnalysisAdaptersAggregate436.LiteralOrbitControl
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.PureExtensionalObstruction
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 10000
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis Ordinal Aperture.Bridge
open NativeQuery.DynamicFiniteReader NativeQuery.NativeSyntaxPrimcodable NativeQuery.NativeRawShifts
open OrdinalAnalysis.Continuation OrdinalAnalysis.Continuation.ReturnTree
open Nat.Partrec (Code)
open scoped NativeQuery.NativeSyntaxPrimcodable
noncomputable section

def literalOrbitRoot {g : Nat} (p : PR 2) (c : Nat) (t : RootExpr g) : RootExpr g :=
  ⟨orbitControl p c t.term,orbitControlG t.typed p c,orbitControlPure t.pure p c⟩

theorem literalOrbitValue {g : Nat} (p : PR 2) (c : Nat) (t : RootExpr g) :
    (literalOrbitRoot p c t).value=.indexed (orbitControlGenerator p c t.term) :=
  Run.unique (literalOrbitRoot p c t).eval (orbitControlEval p c t.term)

theorem literalOrbitAdmits {g : Nat} (p : PR 2) (c : Nat) (t : RootExpr g) (a : Address) :
    Admits (literalOrbitRoot p c t).value a ↔ Admits (switchRoot p c t).value a := by
  rw [literalOrbitValue,switchRootAdmits]
  exact orbitControlAdmits t.eval p c a

theorem literalOrbitOrd {g : Nat} (p : PR 2) (c : Nat) (t : RootExpr g) :
    (literalOrbitRoot p c t).ord=(switchRoot p c t).ord :=
  le_antisymm (identityOrdLe _ _ (fun a=>(literalOrbitAdmits p c t a).mp))
    (identityOrdLe _ _ (fun a=>(literalOrbitAdmits p c t a).mpr))

def literalOmega (g : Nat) : RootExpr g := literalOrbitRoot .zero 0 (zeroRoot g)
def literalRepeat {g : Nat} (t : RootExpr g) : RootExpr g := literalOrbitRoot flagOne 0 t
def literalHalt {g : Nat} (p : PR 2) (c : Code) (t : RootExpr g) : RootExpr g :=
  literalOrbitRoot p (Encodable.encode c) t

theorem literalOmegaOrd (g : Nat) : (literalOmega g).ord=Ordinal.omega0 :=
  (literalOrbitOrd _ _ _).trans (omegaRootOrd g)

theorem literalRepeatMajor {g : Nat} (t : RootExpr g) : t.ord≤(literalRepeat t).ord :=
  (repeatMajor t).trans (literalOrbitOrd flagOne 0 t).ge

theorem repeatAdmitsCongr {g : Nat} {t u : RootExpr g} (h : ∀ a,Admits t.value a ↔ Admits u.value a)
    (a : Address) : Admits (repeatRoot t).value a ↔ Admits (repeatRoot u).value a := by
  rw [repeatAdmits,repeatAdmits]
  simp only [h]

theorem literalOmegaSquareOrd (g : Nat) : (literalRepeat (literalOmega g)).ord=Ordinal.omega0*Ordinal.omega0 := by
  have h := repeatAdmitsCongr (literalOrbitAdmits .zero 0 (zeroRoot g))
  have e : (repeatRoot (literalOmega g)).ord=(repeatRoot (omegaRoot g)).ord :=
    le_antisymm (identityOrdLe _ _ (fun a=>(h a).mp)) (identityOrdLe _ _ (fun a=>(h a).mpr))
  exact (literalOrbitOrd _ _ _).trans (e.trans (omegaSquareOrd g))

theorem literalHaltNone {g : Nat} (p : PR 2)
    (hp : ∀ c n,test p c n=firstSeen (Denumerable.ofNat Code c) n)
    (c : Code) (t : RootExpr g) (hn : ¬(c.eval 0).Dom) :
    (literalHalt p c t).ord=(literalOmega g).ord :=
  (literalOrbitOrd _ _ _).trans ((haltRootNone p hp c t hn).trans (literalOrbitOrd _ _ _).symm)
theorem literalHaltSome {g : Nat} (p : PR 2)
    (hp : ∀ c n,test p c n=firstSeen (Denumerable.ofNat Code c) n)
    (c : Code) (t : RootExpr g) (hh : (c.eval 0).Dom) :
    (literalHalt p c t).ord=(literalRepeat t).ord :=
  (literalOrbitOrd _ _ _).trans ((haltRootSome p hp c t hh).trans (literalOrbitOrd _ _ _).symm)

theorem observerComputable (p : PR 2) (t : Term) : Computable (fun c : Nat=>orbitObserver p c t) := by
  unfold orbitObserver orderIfZero
  exact termLamPR.to_comp.comp (Computable.const CN)
    (termAppPR.to_comp.comp
      (termAppPR.to_comp.comp
        (termAppPR.to_comp.comp (termSpecPR.to_comp.comp (readerCountComputable p) (Computable.const _))
          (Computable.const _)) (Computable.const _)) (Computable.const _))

theorem orbitControlComputable (p : PR 2) (t : Term) : Computable (fun c : Nat=>orbitControl p c t) := by
  unfold orbitControl orbitControlBody
  exact termAppPR.to_comp.comp (Computable.const (Term.var 5))
    (termLamPR.to_comp.comp (Computable.const CN)
      (termAppPR.to_comp.comp
        (termAppPR.to_comp.comp (Computable.const (Term.var 3))
          (termAppPR.to_comp.comp (weakenComputable.comp (observerComputable p t))
            (Computable.const _))) (Computable.const (Term.var 2))))

theorem literalHaltComputable {g : Nat} (p : PR 2) (t : RootExpr g) :
    Computable (fun c : Code=>(literalHalt p c t).term) :=
  (orbitControlComputable p t.term).comp Computable.encode

/-- The equality obstruction can be witnessed by actual literal
Orbit macro instances on both sides, with proper natural state,
without relying on comparison of arbitrary indexed sums. -/
theorem noLiteralOrbitEquality (q : Term→Term→Bool) (hq : Computable₂ q)
    (exactEq : ∀ (p p' : PR 2) (c c' : Nat) (t u : RootExpr 0),
      q (literalOrbitRoot p c t).term (literalOrbitRoot p' c' u).term=true ↔
        (literalOrbitRoot p c t).ord=(literalOrbitRoot p' c' u).ord) : False := by
  obtain ⟨p,hp⟩:=firstSeenLiteral
  let W:=literalOmega 0
  let H (c : Code):=literalHalt p c W
  let f (c : Code):=q (H c).term W.term
  have hf : Computable f := hq.comp (literalHaltComputable p W) (Computable.const _)
  apply ComputablePred.halting_problem 0
  have htest : ComputablePred (fun c=>f c=true):=ComputablePred.computable_iff.mpr ⟨f,hf,rfl⟩
  apply htest.not.of_eq
  intro c
  change (¬q (literalOrbitRoot p (Encodable.encode c) W).term (literalOrbitRoot .zero 0 (zeroRoot 0)).term=true) ↔ (c.eval 0).Dom
  rw [exactEq]
  change ((H c).ord≠W.ord) ↔ (c.eval 0).Dom
  by_cases h:(c.eval 0).Dom
  · rw [show (H c).ord=(literalRepeat W).ord from literalHaltSome p hp c W h]
    rw [show W.ord=Ordinal.omega0 from literalOmegaOrd _,
      show (literalRepeat W).ord=Ordinal.omega0*Ordinal.omega0 from literalOmegaSquareOrd _]
    exact iff_of_true (ne_of_gt omegaSquareStrict) h
  · rw [show (H c).ord=W.ord from literalHaltNone p hp c W h]
    simp [h]

theorem noPureExtensionalMajorantOrbitWitnesses (g : Nat) (m : Term→Nat) (hm : Computable m)
    (out : Nat→Ordinal.{0}) (q : Nat→Nat→Bool) (hq : Computable₂ q)
    (validEq : ∀ a b : RootExpr g,q (m a.term) (m b.term)=true ↔ out (m a.term)=out (m b.term))
    (major : ∀ a : RootExpr g,a.ord≤out (m a.term) ∧ out (m a.term)<NativeLongAsk.HistoricalQuietGraph.gradeNorm (g+2))
    (extensional : ∀ a b : RootExpr g,a.ord=b.ord → out (m a.term)=out (m b.term)) : False := by
  obtain ⟨p,hp⟩:=firstSeenLiteral
  exact OrdinalAnalysis.OrbitRank.noExtensionalMajorant RootExpr.ord _ (pureRootCofinal g)
    (literalOmega g) literalRepeat (literalHalt p) (literalOmegaOrd g) literalRepeatMajor
    (fun c t h=>literalHaltSome p hp c t h) (fun c t h=>literalHaltNone p hp c t h)
    (fun t=>m t.term) out q hq validEq (fun t=>hm.comp (literalHaltComputable p t)) major extensional

#print axioms literalOrbitOrd
#print axioms noLiteralOrbitEquality
#print axioms literalHaltComputable
#print axioms noPureExtensionalMajorantOrbitWitnesses
end
end NativeLongAsk.OrderSemantic
