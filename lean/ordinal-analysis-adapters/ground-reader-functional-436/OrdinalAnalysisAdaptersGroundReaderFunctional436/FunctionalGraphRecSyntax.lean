import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalGraphBetaReceipt
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2 PALogic.Spec PALogic.PRRepresentation PALogic.PATrace Aperture.Bridge

structure RecFrame (n : Nat) where
  ts : Fin (n+1)→PA.Term
  out : PA.Term
namespace RecFrame
def lo {n} (r : RecFrame n) := bound r.ts r.out
def B {n} (r : RecFrame n) := r.lo+0
def C {n} (r : RecFrame n) := r.lo+1
def I {n} (r : RecFrame n) := r.lo+2
def U {n} (r : RecFrame n) := r.lo+3
def V {n} (r : RecFrame n) := r.lo+4
def rest {n} (r : RecFrame n) : Fin n→PA.Term:=fun j=>r.ts j.succ
def stepArgs {n} (r : RecFrame n) : Fin (n+2)→PA.Term:=Fin.cases (.var r.U) (Fin.cases (.var r.I) r.rest)
def beta0 {n} (r : RecFrame n) := TraceEncoding.betaForm (.var r.B) (.var r.C) .zero (.var r.U)
def betaI {n} (r : RecFrame n) := TraceEncoding.betaForm (.var r.B) (.var r.C) (.var r.I) (.var r.U)
def betaNext {n} (r : RecFrame n) := TraceEncoding.betaForm (.var r.B) (.var r.C) (.succ (.var r.I)) (.var r.V)
def initBody {n} (r : RecFrame n) (base : PR n) :=
  PA.Form.and r.beta0 (compile base r.rest (.var r.U))
def moveBody {n} (r : RecFrame n) (step : PR (n+2)) :=
  PA.Form.and r.betaI (PA.Form.and r.betaNext (compile step r.stepArgs (.var r.V)))
def lastBody {n} (r : RecFrame n) :=
  PA.Form.and (.eq (.var r.I) (r.ts 0)) (PA.Form.and r.betaI (.eq (.var r.U) r.out))
def init {n} (r : RecFrame n) (base : PR n) := quantify r.U 1 (r.initBody base)
def move {n} (r : RecFrame n) (step : PR (n+2)) := PA.Form.bAll r.I (r.ts 0) (quantify r.U 2 (r.moveBody step))
def last {n} (r : RecFrame n) := quantify r.I 2 r.lastBody
def body {n} (r : RecFrame n) (base : PR n) (step : PR (n+2)) :=
  PA.Form.and (r.init base) (PA.Form.and (r.move step) r.last)

theorem recSyntaxEq {n} (r : RecFrame n) (base : PR n) (step : PR (n+2)) :
    quantify r.B 2 (r.body base step)=compile (.recN base step) r.ts r.out := rfl

theorem loAbove {n} (r : RecFrame n) : 11<r.lo:=boundEleven r.ts r.out
theorem freshI {n} (r : RecFrame n) : r.I∉(r.ts 0).vars:=by
  intro h
  have q:=boundArg r.ts r.out 0 r.I h
  unfold I lo at *
  omega

def trace {n} (r : RecFrame n) (base : PR n) (step : PR (n+2)) (E : PEnv) : Prop :=
  ∀ i≤(r.ts 0).eval E, betaSlot (E r.B) (E r.C) i
    ((PR.recN base step).eval (Aperture.Bridge.cons i (fun j=>(r.rest j).eval E)))

def recInitReceipt {Γ n} (r : RecFrame n) (base : PR n) (b : GraphBuilder base) (e : Env Γ) :
    PositiveReceipt Γ (L2.ofPA (r.init base)) :=
  quantifyReceipt r.U (r.initBody base) e
    (fun _ : Fin 1=>Term.prim base (fun j=>term e (r.rest j)))
    (fun Δ e'=>(betaReceipt e' (.var r.B) (.var r.C) .zero (.var r.U)).and (b Δ e' r.rest (.var r.U)))

def recMoveRow {Γ n} (r : RecFrame n) (base : PR n) (step : PR (n+2)) (s : GraphBuilder step) (e : Env Γ) :
    PositiveReceipt Γ (L2.ofPA (quantify r.U 2 (r.moveBody step))) :=
  let val:=fun i=>Term.prim (.recN base step) (Fin.cases i (fun j=>term e (r.rest j)))
  quantifyReceipt r.U (r.moveBody step) e
    (Fin.cases (val (e.num r.I)) (fun _=>val (.app .succ (e.num r.I))))
    (fun Δ e'=>(betaReceipt e' (.var r.B) (.var r.C) (.var r.I) (.var r.U)).and
      ((betaReceipt e' (.var r.B) (.var r.C) (.succ (.var r.I)) (.var r.V)).and (s Δ e' r.stepArgs (.var r.V))))

def recMoveReceipt {Γ n} (r : RecFrame n) (base : PR n) (step : PR (n+2)) (s : GraphBuilder step) (e : Env Γ) :
    PositiveReceipt Γ (L2.ofPA (r.move step)) :=
  PositiveReceipt.bAll e r.I (r.ts 0) (recMoveRow r base step s (body0 e r.I))

def recLastReceipt {Γ n} (r : RecFrame n) (e : Env Γ) : PositiveReceipt Γ (L2.ofPA r.last) :=
  quantifyReceipt r.I r.lastBody e (Fin.cases (term e (r.ts 0)) (fun _=>term e r.out))
    (fun _ e'=>(PositiveReceipt.bounded e' (L2.ofPA (.eq (.var r.I) (r.ts 0))) (by trivial)).and
      ((betaReceipt e' (.var r.B) (.var r.C) (.var r.I) (.var r.U)).and
       (PositiveReceipt.bounded e' (L2.ofPA (.eq (.var r.U) r.out)) (by trivial))))

def recGraphBuilder {n} (base : PR n) (step : PR (n+2)) (b : GraphBuilder base) (s : GraphBuilder step) :
    GraphBuilder (.recN base step) :=
  fun _Γ e ts out=>
    let r : RecFrame n:=⟨ts,out⟩
    let xs:=fun i=>term e (ts i)
    quantifyReceipt (m:=2) r.B (r.body base step) e
      (Fin.cases (betaBTerm (.recN base step) xs) (fun _=>betaCTerm (.recN base step) xs))
      (fun _ e'=>(recInitReceipt r base b e').and
        ((recMoveReceipt r base step s e').and (recLastReceipt r e')))

theorem recGraphBuilder_bridge {n} (base : PR n) (step : PR (n+2)) (b : GraphBuilder base) (s : GraphBuilder step)
    (hb : GraphBuilder.Valid base b) (hs : GraphBuilder.Valid step s) :
    ∀ Γ e ts out,(recGraphBuilder base step b s Γ e ts out).bridge.Valid e := by
  intro Γ e ts out
  unfold recGraphBuilder
  apply quantifyReceipt_bridge
  intro Δ e'
  apply SigmaBridge.and_valid
  · unfold recInitReceipt
    apply quantifyReceipt_bridge
    intro Δ e''
    exact SigmaBridge.and_valid _ _ _ (betaReceipt_bridge _ _ _ _ _) (hb.bridgeValid _ _ _ _)
  · apply SigmaBridge.and_valid
    · unfold recMoveReceipt
      apply SigmaBridge.bAll_valid
      · exact RecFrame.freshI _
      · unfold recMoveRow
        apply quantifyReceipt_bridge
        intro Δ e''
        exact SigmaBridge.and_valid _ _ _ (betaReceipt_bridge _ _ _ _ _)
          (SigmaBridge.and_valid _ _ _ (betaReceipt_bridge _ _ _ _ _) (hs.bridgeValid _ _ _ _))
    · unfold recLastReceipt
      apply quantifyReceipt_bridge
      intro Δ e''
      exact SigmaBridge.and_valid _ _ _ (PositiveReceipt.bounded_valid _ _ _).bridgeValid
        (SigmaBridge.and_valid _ _ _ (betaReceipt_bridge _ _ _ _ _) (PositiveReceipt.bounded_valid _ _ _).bridgeValid)

end RecFrame
#print axioms RecFrame.recGraphBuilder_bridge
end Ground.Elementary.Functional
