import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalGraphQuantify
/-! Exact literal composition cases for the original PA PR graph
compiler. The existential roster is supplied by evaluating the
component PR terms, then verified by the existing graph syntax. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2 PALogic.Spec PALogic.PRRepresentation PALogic.PATrace Aperture.Bridge

abbrev GraphBuilder {n : Nat} (p : PR n) :=
  (Γ : List Ty)→Env Γ→(ts : Fin n→PA.Term)→(out : PA.Term)→
    PositiveReceipt Γ (L2.ofPA (compile p ts out))

structure GraphBuilder.Valid {n : Nat} (p : PR n) (build : GraphBuilder p) : Prop where
  bridgeValid : ∀ Γ (e : Env Γ) ts out,(build Γ e ts out).bridge.Valid e
  receiptCorrect : ∀ Γ (e : Env Γ) ts out f ρ,
    p.eval (fun i=>(ts i).eval (e.den f ρ).num)=out.eval (e.den f ρ).num→
      (build Γ e ts out).passes f ρ

def compGraphBuilder {n m} (p : PR m) (args : Fin m→PR n)
    (f : GraphBuilder p) (gs : ∀ i,GraphBuilder (args i)) : GraphBuilder (.comp p args) :=
  fun Γ e ts out=>
    let lo:=bound ts out
    let zs : Fin m→PA.Term:=fun i=>.var (lo+i.val)
    let R:=fun i=>compile (args i) ts (zs i)
    let Q:=compile p zs out
    let vs : Fin m→Term Γ .nat:=fun i=>.prim (args i) (fun j=>term e (ts j))
    quantifyReceipt lo (PA.Form.and (TraceEncoding.conjList (List.ofFn R)) Q) e vs
      (fun Δ e'=>(conjunctionReceipt e' R (fun i=>gs i Δ e' ts (zs i))).and (f Δ e' zs out))

theorem compGraphBuilder_valid {n m} (p : PR m) (args : Fin m→PR n)
    (f : GraphBuilder p) (gs : ∀ i,GraphBuilder (args i))
    (hf : GraphBuilder.Valid p f) (hg : ∀ i,GraphBuilder.Valid (args i) (gs i)) :
    GraphBuilder.Valid (.comp p args) (compGraphBuilder p args f gs) := by
  constructor
  · intro Γ e ts out
    unfold compGraphBuilder
    apply quantifyReceipt_bridge
    intro Δ e'
    apply SigmaBridge.and_valid
    · exact conjunctionReceipt_bridge _ _ _ (fun i=>(hg i).bridgeValid _ _ _ _)
    · exact hf.bridgeValid _ _ _ _
  · intro Γ e ts out f' ρ eq
    let lo:=bound ts out
    let zs : Fin m→PA.Term:=fun i=>.var (lo+i.val)
    let R:=fun i=>compile (args i) ts (zs i)
    let Q:=compile p zs out
    let vs : Fin m→Term Γ .nat:=fun i=>.prim (args i) (fun j=>term e (ts j))
    let xs:=fun j=>(ts j).eval (e.den f' ρ).num
    have hv : ∀ i,(vs i).den f' ρ=(args i).eval xs:=by
      intro i
      change (args i).eval (fun j=>(term e (ts j)).den f' ρ)=_
      congr
      funext j
      exact term_den e (ts j) f' ρ
    unfold compGraphBuilder
    apply quantifyReceipt_pass
    intro Δ e' δ hh
    change (e'.den f' δ).num=assign (e.den f' ρ).num lo (fun i=>(vs i).den f' ρ) at hh
    have evalArg (j : Fin n) : (ts j).eval (e'.den f' δ).num=xs j:=by
      rw [hh]
      exact evalAssign _ _ _ _ (boundArg ts out j)
    have evalOut : out.eval (e'.den f' δ).num=out.eval (e.den f' ρ).num:=by
      rw [hh]
      exact evalAssign _ _ _ _ (boundOut ts out)
    have evalZ (i : Fin m) : (zs i).eval (e'.den f' δ).num=(args i).eval xs:=by
      rw [hh]
      change (PA.Term.var (lo+i.val)).eval (assign (e.den f' ρ).num lo (fun i=>(vs i).den f' ρ))=_
      rw [readAssign,hv]
    apply PositiveReceipt.and_pass
    · apply conjunctionReceipt_pass
      intro i
      apply (hg i).receiptCorrect
      rw [funext evalArg,evalZ]
    · apply hf.receiptCorrect
      rw [funext evalZ,evalOut]
      exact eq

#print axioms compGraphBuilder_valid
end Ground.Elementary.Functional
