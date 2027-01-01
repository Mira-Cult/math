import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.RecImage

/-! Literal arithmetic comprehension identifies the graph's paired
image. Injectivity is supplied as a source derivation, not a host
truth property. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation Aperture.Bridge LogicCommon.Hilbert
open OrdinalAnalysisAdaptersSelectedArithmeticSource436.Stream (p2 p3)
variable {T:Form→Prop}{Γ:List Form}
attribute [local irreducible] graph graphValueCheck

def PairInjective (T:Form→Prop)(q:PR 2):Prop:=
  ∀ Δ i r j u z,D T Δ (graph q (p2 i r) z)→D T Δ (graph q (p2 j u) z)→
  D T Δ (.and (.eq i j) (.eq r u))

theorem imageFiberValue {m:Nat}(q:PR 2)(p:PR (m+1))(ts:Fin m→Term)(X x:Nat)(i r:Term)
    (h:D T Γ (relationFiberSpec (recImage q p) ts X x))(fresh:∀ j,x∉(ts j).vars)
    (inj:PairInjective T q):
    D T Γ ((Relation.mem X q).compile (p2 i r))↔D T Γ (graph p (Fin.cases i ts) r):=by
  let A:Form:=.iff (.mem (.var x) X) ((recImage q p).compile (Fin.cases (.var x) ts))
  constructor
  · intro d
    apply withGraphValue q (p2 i r) _ (boundNums A)
    intro z hz g
    let Δ:=Γ++[graph q (p2 i r) (.var z)]
    have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    have mem: D T Δ (.mem (.var z) X):=(memCompileValue q (p2 i r) X (.var z) g).mp (weaken d ext)
    have a:D T Δ ((recImage q p).compile (Fin.cases (.var z) ts)):=
      (relationFiberAtVar (recImage q p) ts X x z (weaken h ext) fresh hz).mp mem
    apply imageElim q p (.var z) ts _ a
    intro Θ j u ext' gp gq
    let H:=under T Θ
    have eq:=inj Θ j u i r (.var z) gq (weaken g ext')
    have ei:D T Θ (.eq j i):=H.mp (H.and_left _ _) eq
    have er:D T Θ (.eq u r):=H.mp (H.and_right _ _) eq
    have es:∀ k:Fin (m+1),D T Θ (.eq (Fin.cases j ts k) (Fin.cases i ts k)):=by
      intro k
      refine Fin.cases ei (fun l=>eqRefl (ts l)) k
    exact graphEqOutput p _ er (graphEqArgs p _ _ _ es gp)
  · intro d
    apply withGraphValue q (p2 i r) _ (boundNums A)
    intro z hz g
    let Δ:=Γ++[graph q (p2 i r) (.var z)]
    have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    have a:=imageIntro q p r i (.var z) ts (weaken d ext) g
    have mem:D T Δ (.mem (.var z) X):=
      (relationFiberAtVar (recImage q p) ts X x z (weaken h ext) fresh hz).mpr a
    exact (memCompileValue q (p2 i r) X (.var z) g).mpr mem

#print axioms imageFiberValue
end OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
