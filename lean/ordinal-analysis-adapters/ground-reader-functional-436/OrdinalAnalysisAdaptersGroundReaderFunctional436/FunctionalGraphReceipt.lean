import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalGraphRecMove
/-! Every actual PRRepresentation graph receives a numeric receipt
program under the original beta recursion syntax. In particular its
functional witness is computed from ordinary PR inputs and is valid
against every higher-type opponent. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2 PALogic.Spec PALogic.PRRepresentation PALogic.PATrace Aperture.Bridge
namespace RecFrame

theorem recGraphBuilder_valid {n} (base : PR n) (step : PR (n+2)) (b : GraphBuilder base) (s : GraphBuilder step)
    (hb : GraphBuilder.Valid base b) (hs : GraphBuilder.Valid step s) :
    GraphBuilder.Valid (.recN base step) (recGraphBuilder base step b s) := by
  constructor
  · exact recGraphBuilder_bridge base step b s hb hs
  · intro Γ e ts out f ρ eq
    let r : RecFrame n:=⟨ts,out⟩
    let E:=(e.den f ρ).num
    let xs:=fun i=>term e (ts i)
    let B:=(betaBTerm (.recN base step) xs).den f ρ
    let C:=(betaCTerm (.recN base step) xs).den f ρ
    let vs : Fin 2→Nat:=Fin.cases B (fun _=>C)
    unfold recGraphBuilder
    apply quantifyReceipt_pass
    intro Δ e' δ hh
    have ev : (fun i : Fin 2=>((Fin.cases (betaBTerm (.recN base step) xs)
      (fun _=>betaCTerm (.recN base step) xs) : Fin 2→Term Γ .nat) i).den f ρ)=vs:=by
      funext i; exact Fin.cases rfl (fun _=>rfl) i
    change (e'.den f δ).num=assign E r.B (fun i : Fin 2=>((Fin.cases (betaBTerm (.recN base step) xs)
      (fun _=>betaCTerm (.recN base step) xs) : Fin 2→Term Γ .nat) i).den f ρ) at hh
    rw [ev] at hh
    have be:(e'.den f δ).num r.B=B:=by rw [hh]; exact readAssign E r.B vs 0
    have ce:(e'.den f δ).num r.C=C:=by rw [hh]; exact readAssign E r.B vs 1
    have argE (i:Fin (n+1)):(r.ts i).eval (e'.den f δ).num=(r.ts i).eval E:=by
      rw [hh]; exact argAssign r E r.B vs (by unfold RecFrame.B;omega) i
    have outE:r.out.eval (e'.den f δ).num=r.out.eval E:=by
      rw [hh]; exact outAssign r E r.B vs (by unfold RecFrame.B;omega)
    have trace : r.trace base step (e'.den f δ).num:=by
      intro i hi
      rw [argE] at hi
      rw [be,ce]
      have h0:(xs 0).den f ρ=(r.ts 0).eval E:=term_den e _ f ρ
      have we : (fun j=>(r.rest j).eval (e'.den f δ).num)=fun j=>(xs j.succ).den f ρ:=by
        funext j
        exact (argE j.succ).trans (term_den e _ f ρ).symm
      rw [we]
      exact betaTermSlot (.recN base step) xs f ρ i (h0.symm ▸ hi)
    have eq' : (PR.recN base step).eval (fun j=>(r.ts j).eval (e'.den f δ).num)=r.out.eval (e'.den f δ).num:=by
      rw [funext argE,outE]
      exact eq
    apply PositiveReceipt.and_pass
    · exact init_pass r base step b hb e' f δ trace
    · apply PositiveReceipt.and_pass
      · exact move_pass r base step s hs e' f δ trace
      · exact last_pass r base step e' f δ trace eq'

end RecFrame

def graphBuilder : {n : Nat}→(p : PR n)→GraphBuilder p
  | _,.zero=>fun _ e _ out=>PositiveReceipt.bounded e (L2.ofPA (.eq .zero out)) (by trivial)
  | _,.succ=>fun _ e ts out=>PositiveReceipt.bounded e (L2.ofPA (.eq (.succ (ts 0)) out)) (by trivial)
  | _,.proj i=>fun _ e ts out=>PositiveReceipt.bounded e (L2.ofPA (.eq (ts i) out)) (by trivial)
  | _,.comp f args=>compGraphBuilder f args (graphBuilder f) (fun i=>graphBuilder (args i))
  | _,.recN base step=>RecFrame.recGraphBuilder base step (graphBuilder base) (graphBuilder step)

theorem graphBuilder_valid {n} (p : PR n) : GraphBuilder.Valid p (graphBuilder p) := by
  induction p with
  | zero =>
    constructor
    · intro Γ e ts out
      exact (PositiveReceipt.bounded_valid e _ _).bridgeValid
    · intro Γ e ts out f ρ h
      apply (PositiveReceipt.bounded_valid e _ _).receiptCorrect
      rw [truth_ofPA]
      exact h
  | succ =>
    constructor
    · intro Γ e ts out
      exact (PositiveReceipt.bounded_valid e _ _).bridgeValid
    · intro Γ e ts out f ρ h
      apply (PositiveReceipt.bounded_valid e _ _).receiptCorrect
      rw [truth_ofPA]
      exact h
  | proj i =>
    constructor
    · intro Γ e ts out
      exact (PositiveReceipt.bounded_valid e _ _).bridgeValid
    · intro Γ e ts out f ρ h
      apply (PositiveReceipt.bounded_valid e _ _).receiptCorrect
      rw [truth_ofPA]
      exact h
  | comp f args hf ha=>exact compGraphBuilder_valid f args _ _ hf ha
  | recN base step hb hs=>exact RecFrame.recGraphBuilder_valid base step _ _ hb hs

def graphDecision {Γ n} (p : PR n) (e : Env Γ) (ts : Fin n→PA.Term) (out : PA.Term) :
    Decision Γ (L2.ofPA (compile p ts out)) :=
  let a:=graphBuilder p Γ e ts out
  let W:=(shape (L2.ofPA (compile p ts out))).witness
  ⟨bin eqTest (.prim p (fun i=>term e (ts i))) (term e out),
    Pack.call [.nat] W a.bridge.synth (Pack.one a.code),a.bridge.challenge⟩

theorem graphDecision_valid {Γ n} (p : PR n) (e : Env Γ) (ts : Fin n→PA.Term) (out : PA.Term) :
    (graphDecision p e ts out).Valid e := by
  let a:=graphBuilder p Γ e ts out
  have ha:GraphBuilder.Valid p (graphBuilder p):=graphBuilder_valid p
  have truthEq (f:Nat→Nat) (ρ:DEnv Γ) :
      truth (e.den f ρ) (L2.ofPA (compile p ts out))↔p.eval (fun i=>(ts i).eval (e.den f ρ).num)=out.eval (e.den f ρ).num :=
    (truth_ofPA _ _).trans (compileCorrect p ts out (e.den f ρ).num)
  have testEq (f:Nat→Nat) (ρ:DEnv Γ) :
      (graphDecision p e ts out).test.den f ρ=0↔p.eval (fun i=>(ts i).eval (e.den f ρ).num)=out.eval (e.den f ρ).num:=by
    unfold graphDecision
    rw [bin_den,eqTestExact,term_den]
    have eargs : (fun i=>(term e (ts i)).den f ρ)=fun i=>(ts i).eval (e.den f ρ).num:=by
      funext i; exact term_den e _ f ρ
    change p.eval (fun i=>(term e (ts i)).den f ρ)=_ ↔ _
    rw [eargs]
  constructor
  · intro f ρ
    exact (testEq f ρ).trans (truthEq f ρ).symm
  · intro f ρ c ht
    have h:=ha.receiptCorrect Γ e ts out f ρ ((testEq f ρ).mp ht)
    have g:=(ha.bridgeValid Γ e ts out).synthCorrect f ρ (a.code.den f ρ) c h
    unfold graphDecision
    change holds _ _ ((Pack.call [.nat] _ a.bridge.synth (Pack.one a.code)).den f ρ) c
    rw [Pack.den_call]
    exact g
  · intro f ρ w ht hw
    have h := (ha.bridgeValid Γ e ts out).extractCorrect f ρ w (show holds _ _ w (a.bridge.counter f ρ w) from hw)
    exact ht ((testEq f ρ).mpr ((truthEq f ρ).mp ((ha.bridgeValid Γ e ts out).truthExact f ρ |>.mp ⟨_,h⟩)))

#print axioms graphBuilder
#print axioms graphBuilder_valid
#print axioms graphDecision_valid
end Ground.Elementary.Functional
