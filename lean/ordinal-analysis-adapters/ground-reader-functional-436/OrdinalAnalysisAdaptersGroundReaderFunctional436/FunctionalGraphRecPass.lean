import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalGraphRecSyntax
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2 PALogic.Spec PALogic.PRRepresentation PALogic.PATrace Aperture.Bridge
namespace RecFrame

theorem assignBelow {m} (E : PEnv) (lo : Nat) (vs : Fin m→Nat) (x : Nat) (h:x<lo) :
    assign E lo vs x=E x := by simp [assign,show ¬lo≤x by omega]

theorem argAssign {n m} (r : RecFrame n) (E : PEnv) (lo : Nat) (vs : Fin m→Nat)
    (h:r.lo≤lo) (i : Fin (n+1)) :
    (r.ts i).eval (assign E lo vs)=(r.ts i).eval E :=
  evalAssign E lo vs _ (fun x hx=>Nat.lt_of_lt_of_le (boundArg r.ts r.out i x hx) h)

theorem outAssign {n m} (r : RecFrame n) (E : PEnv) (lo : Nat) (vs : Fin m→Nat)
    (h:r.lo≤lo) : r.out.eval (assign E lo vs)=r.out.eval E :=
  evalAssign E lo vs _ (fun x hx=>Nat.lt_of_lt_of_le (boundOut r.ts r.out x hx) h)

theorem argUpdate {n} (r : RecFrame n) (E : PEnv) (lo v : Nat) (h:r.lo≤lo) (i : Fin (n+1)) :
    (r.ts i).eval (PA.Env.update E lo v)=(r.ts i).eval E :=
  eval_update_of_vars_lt E _ r.lo lo v (boundArg r.ts r.out i) h

theorem init_pass {Γ n} (r : RecFrame n) (base : PR n) (step : PR (n+2)) (b : GraphBuilder base)
    (hb : GraphBuilder.Valid base b) (e : Env Γ) (f : Nat→Nat) (ρ : DEnv Γ)
    (h : r.trace base step (e.den f ρ).num) : (r.recInitReceipt base b e).passes f ρ := by
  let E:=(e.den f ρ).num
  let xs:=fun j=>(r.rest j).eval E
  let u:=base.eval xs
  have loU : r.lo≤r.U:=by unfold U; omega
  have fb :11∉(PA.Term.var r.B).vars:=by simp [PA.Term.vars,B]; have :=r.loAbove; omega
  have fc :11∉(PA.Term.var r.C).vars:=by simp [PA.Term.vars,C]; have :=r.loAbove; omega
  have fu :11∉(PA.Term.var r.U).vars:=by simp [PA.Term.vars,U]; have :=r.loAbove; omega
  unfold recInitReceipt
  apply quantifyReceipt_pass
  intro Δ e' δ hh
  have ev : (fun _ : Fin 1=>(Term.prim base (fun j=>term e (r.rest j))).den f ρ)=fun _=>u:=by
    funext i
    change base.eval (fun j=>(term e (r.rest j)).den f ρ)=_
    congr
    funext j
    exact term_den e (r.rest j) f ρ
  rw [ev] at hh
  change (e'.den f δ).num=assign E r.U (fun _ : Fin 1=>u) at hh
  have bu:(e'.den f δ).num r.B=E r.B:=by
    rw [hh]; exact assignBelow _ _ _ _ (by unfold B U; omega)
  have cu:(e'.den f δ).num r.C=E r.C:=by
    rw [hh]; exact assignBelow _ _ _ _ (by unfold C U; omega)
  have uu:(e'.den f δ).num r.U=u:=by
    rw [hh]
    exact readAssign E r.U (fun _ : Fin 1=>u) 0
  have restE : ∀ j,(r.rest j).eval (e'.den f δ).num=xs j:=by
    intro j
    rw [hh]
    exact argAssign r E r.U _ loU j.succ
  apply PositiveReceipt.and_pass
  · apply betaReceipt_pass _ _ _ _ _ fb fc (by simp [PA.Term.vars]) fu
    change betaSlot ((e'.den f δ).num r.B) ((e'.den f δ).num r.C) 0 ((e'.den f δ).num r.U)
    rw [bu,cu,uu]
    have q:=h 0 (Nat.zero_le _)
    exact q
  · apply hb.receiptCorrect
    change base.eval (fun j=>(r.rest j).eval (e'.den f δ).num)=(e'.den f δ).num r.U
    rw [funext restE,uu]

theorem last_pass {Γ n} (r : RecFrame n) (base : PR n) (step : PR (n+2)) (e : Env Γ)
    (f : Nat→Nat) (ρ : DEnv Γ) (h : r.trace base step (e.den f ρ).num)
    (eq : (PR.recN base step).eval (fun j=>(r.ts j).eval (e.den f ρ).num)=r.out.eval (e.den f ρ).num) :
    (r.recLastReceipt e).passes f ρ := by
  let E:=(e.den f ρ).num
  let N:=(r.ts 0).eval E
  let y:=r.out.eval E
  let vs : Fin 2→Nat:=Fin.cases N (fun _=>y)
  have loI : r.lo≤r.I:=by unfold I; omega
  have fb :11∉(PA.Term.var r.B).vars:=by simp [PA.Term.vars,B]; have :=r.loAbove; omega
  have fc :11∉(PA.Term.var r.C).vars:=by simp [PA.Term.vars,C]; have :=r.loAbove; omega
  have fi :11∉(PA.Term.var r.I).vars:=by simp [PA.Term.vars,I]; have :=r.loAbove; omega
  have fu :11∉(PA.Term.var r.U).vars:=by simp [PA.Term.vars,U]; have :=r.loAbove; omega
  unfold recLastReceipt
  apply quantifyReceipt_pass
  intro Δ e' δ hh
  have ev : (fun i : Fin 2=>((Fin.cases (term e (r.ts 0)) (fun _=>term e r.out) : Fin 2→Term Γ .nat) i).den f ρ)=vs:=by
    funext i
    refine Fin.cases (term_den e (r.ts 0) f ρ) (fun _=>term_den e r.out f ρ) i
  rw [ev] at hh
  change (e'.den f δ).num=assign E r.I vs at hh
  have bu:(e'.den f δ).num r.B=E r.B:=by
    rw [hh]; exact assignBelow _ _ _ _ (by unfold B I; omega)
  have cu:(e'.den f δ).num r.C=E r.C:=by
    rw [hh]; exact assignBelow _ _ _ _ (by unfold C I; omega)
  have ii:(e'.den f δ).num r.I=N:=by rw [hh]; exact readAssign E r.I vs 0
  have uu:(e'.den f δ).num r.U=y:=by
    rw [hh]
    exact readAssign E r.I vs 1
  have arg0:(r.ts 0).eval (e'.den f δ).num=N:=by rw [hh]; exact argAssign r E r.I vs loI 0
  have out0:r.out.eval (e'.den f δ).num=y:=by rw [hh]; exact outAssign r E r.I vs loI
  apply PositiveReceipt.and_pass
  · apply (PositiveReceipt.bounded_valid e' _ _).receiptCorrect
    rw [truth_ofPA]
    exact ii.trans arg0.symm
  · apply PositiveReceipt.and_pass
    · apply betaReceipt_pass _ _ _ _ _ fb fc fi fu
      change betaSlot ((e'.den f δ).num r.B) ((e'.den f δ).num r.C) ((e'.den f δ).num r.I) ((e'.den f δ).num r.U)
      rw [bu,cu,ii,uu]
      have q:=h N (Nat.le_refl _)
      have eqxs : (fun j=>(r.ts j).eval E)=cons N (fun j=>(r.rest j).eval E):=by
        funext j; exact Fin.cases rfl (fun _=>rfl) j
      change (PR.recN base step).eval (fun j=>(r.ts j).eval E)=y at eq
      rw [eqxs] at eq
      exact eq ▸ q
    · apply (PositiveReceipt.bounded_valid e' _ _).receiptCorrect
      rw [truth_ofPA]
      exact uu.trans out0.symm

#print axioms init_pass
#print axioms last_pass
end RecFrame
end Ground.Elementary.Functional
