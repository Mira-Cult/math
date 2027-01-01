import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.ClosureSyntax
import L2Logic.PRGraphScope

/-! Literal ACA0 equivalence between a compiled arithmetic recursion
graph and a least-closed-set representation whose base and successor
formulas name the same arithmetic subgraphs. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation Aperture.Bridge LogicCommon.Hilbert
open OrdinalAnalysisAdaptersSelectedArithmeticSource436.Stream (p2)
variable {T:Form→Prop}{Γ:List Form}
attribute [local irreducible] graph graphValueCheck
private theorem checkGraphEq {k:Nat}(p:PR k)(ts:Fin k→Term) :
    (Relation.check p).compile ts=graph p ts (.num 1):=by unfold Relation.compile graph; rfl
def closure (q:PR 2)(X:Nat){m:Nat}(b:PR m)(s:PR (m+2))(ts:Fin m→Term):Form:=
  .and ((baseFormula q X b).compile ts) ((stepFormula q X s).compile ts)
def leastBeta (q:PR 2)(X:Nat){m:Nat}(b:PR m)(s:PR (m+2))(ts:Fin m→Term)(i r:Term):Form:=
  .all1 X (.imp (closure q X b s ts) ((Relation.mem X q).compile (p2 i r)))

theorem betaToLeast {m:Nat}(q:PR 2)(X:Nat)(b:PR m)(s:PR (m+2))(ts:Fin m→Term)(i r:Term)
    (fresh:∀ f∈Γ,X∉f.freeSetVars)(d:D T Γ (graph (.recN b s) (Fin.cases i ts) r)):
    D T Γ (leastBeta q X b s ts i r):=by
  unfold leastBeta
  apply gen1 _ fresh
  apply introImp
  let Δ:=Γ++[closure q X b s ts]
  let H:=under T Δ
  have both:D T Δ (closure q X b s ts):=hyp (by simp [Δ])
  have b0:D T Δ ((baseFormula q X b).compile ts):=H.mp (H.and_left _ _) both
  have bs:D T Δ ((stepFormula q X s).compile ts):=H.mp (H.and_right _ _) both
  have inv:D T Δ ((Relation.all (recInvariant q X b s)).compile ts):=
    recSetClosure q X b s ts (fun Θ ext u h=>baseFormulaRead q X b ts u (weaken b0 ext) h)
      (fun Θ ext j u z a g=>stepFormulaRead q X s ts j u z (weaken bs ext) a g)
  have ih:=allCompileElim (recInvariant q X b s) ts i inv
  have ir:=allCompileElim (.imp (.check (graphValueCheck (.recN b s))) (recRow q X m)) (Fin.cases i ts) r ih
  change D T Δ (.imp ((Relation.check (graphValueCheck (.recN b s))).compile (Fin.cases r (Fin.cases i ts))) _) at ir
  rw [checkGraphEq] at ir
  exact (recRowRead q X i r ts).mp (mp ir ((graphValueCheckRead (.recN b s) (Fin.cases i ts) r).mp (weaken d (fun f hf=>List.mem_append_left _ hf))))

theorem imageClosure {m:Nat}(q:PR 2)(X x:Nat)(b:PR m)(s:PR (m+2))(ts:Fin m→Term)
    (fresh:∀ j,x∉(ts j).vars)(inj:PairInjective T q)
    (fiber:D T Γ (relationFiberSpec (recImage q (.recN b s)) ts X x)):
    D T Γ (closure q X b s ts):=by
  apply (under T Γ).and_intro
  · unfold baseFormula
    apply allCompileIntroFresh _ _ []
    intro r _ _ _
    apply introImp
    let A:=(Relation.check (graphValueCheck b)).compile (Fin.cases (.var r) ts)
    let Δ:=Γ++[A]
    have ha:D T Δ A:=hyp (by simp [Δ])
    change D T Δ ((Relation.check (graphValueCheck b)).compile (Fin.cases (.var r) ts)) at ha
    rw [checkGraphEq] at ha
    have g: D T Δ (graph b ts (.var r)):=(graphValueCheckRead b ts (.var r)).mpr ha
    have rc:=graphRecZeroIntro b s ts (.var r) g
    apply (baseRowRead q X (.var r) ts).mpr
    exact (imageFiberValue q (.recN b s) ts X x .zero (.var r) (weaken fiber (fun f hf=>List.mem_append_left _ hf)) fresh inj).mpr rc
  · unfold stepFormula
    apply allCompileIntroFresh _ _ []
    intro i _ _ _
    apply allCompileIntroFresh _ _ []
    intro r _ _ _
    apply allCompileIntroFresh _ _ []
    intro z _ _ _
    apply introImp
    let us:Fin (m+3)→Term:=Fin.cases (.var z) (Fin.cases (.var r) (Fin.cases (.var i) ts))
    let A:=Form.and ((stepOld q X m).compile us) ((Relation.check (graphValueCheck s)).compile us)
    let Δ:=Γ++[A]
    let H:=under T Δ
    have ha:D T Δ A:=hyp (by simp [Δ])
    have mem:= (stepOldRead q X (.var i) (.var r) (.var z) ts).mp (H.mp (H.and_left _ _) ha)
    have g:D T Δ ((Relation.check (graphValueCheck s)).compile us):=H.mp (H.and_right _ _) ha
    rw [checkGraphEq] at g
    have step: D T Δ (graph s (Fin.cases (.var r) (Fin.cases (.var i) ts)) (.var z)):=
      (graphValueCheckRead s _ _).mpr g
    have h:D T Δ (relationFiberSpec (recImage q (.recN b s)) ts X x):=weaken fiber (fun f hf=>List.mem_append_left _ hf)
    have old: D T Δ (graph (.recN b s) (Fin.cases (.var i) ts) (.var r)):=
      (imageFiberValue q (.recN b s) ts X x (.var i) (.var r) h fresh inj).mp mem
    have nxt:=graphRecSuccIntro b s ts (.var i) (.var r) (.var z) old step
    exact (stepNextRead q X (.var i) (.var r) (.var z) ts).mpr
      ((imageFiberValue q (.recN b s) ts X x (.succ (.var i)) (.var z) h fresh inj).mpr nxt)

theorem leastToBeta {m:Nat}(q:PR 2)(X x:Nat)(b:PR m)(s:PR (m+2))(ts:Fin m→Term)(i r:Term)
    (fresh:∀ f∈Γ,X∉f.freeSetVars)(noSet:X∉((recImage q (.recN b s)).compile (Fin.cases (.var x) ts)).freeSetVars)
    (nx:∀ j,x∉(ts j).vars)(inj:PairInjective T q)
    (d:D T Γ (leastBeta q X b s ts i r)):
    D T Γ (graph (.recN b s) (Fin.cases i ts) r):=by
  let P:=relationFiberSpec (recImage q (.recN b s)) ts X x
  have ex:D T Γ (.ex1 X P):=relationFiberDerives _ _ _ _ noSet
  apply ex1Elim ex _ fresh (graphFreshSet _ _ _ _)
  let Δ:=Γ++[P]
  have fib:D T Δ P:=hyp (by simp [Δ])
  have close:=imageClosure q X x b s ts nx inj fib
  have raw:D T Δ (.imp (closure q X b s ts) ((Relation.mem X q).compile (p2 i r))):=
    all1Self (weaken d (fun f hf=>List.mem_append_left _ hf))
  exact (imageFiberValue q (.recN b s) ts X x i r fib nx inj).mp (mp raw close)

#print axioms betaToLeast
#print axioms imageClosure
#print axioms leastToBeta
end OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
