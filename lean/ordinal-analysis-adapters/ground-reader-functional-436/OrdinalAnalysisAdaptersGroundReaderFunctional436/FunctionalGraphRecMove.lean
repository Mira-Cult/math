import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalGraphRecPass
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2 PALogic.Spec PALogic.PRRepresentation PALogic.PATrace Aperture.Bridge
namespace RecFrame

theorem moveRow_pass {Γ n} (r : RecFrame n) (base : PR n) (step : PR (n+2)) (s : GraphBuilder step)
    (hs : GraphBuilder.Valid step s) (e : Env Γ) (f : Nat→Nat) (ρ : DEnv Γ)
    (h : r.trace base step (e.den f ρ).num) (hi : (e.den f ρ).num r.I < (r.ts 0).eval (e.den f ρ).num) :
    (r.recMoveRow base step s e).passes f ρ := by
  let E:=(e.den f ρ).num
  let i:=E r.I
  let N:=(r.ts 0).eval E
  let xs:=fun j=>(r.rest j).eval E
  let u:=(PR.recN base step).eval (cons i xs)
  let v:=(PR.recN base step).eval (cons (i+1) xs)
  let vs : Fin 2→Nat:=Fin.cases u (fun _=>v)
  have loU : r.lo≤r.U:=by unfold U; omega
  have fb :11∉(PA.Term.var r.B).vars:=by simp [PA.Term.vars,B]; have :=r.loAbove; omega
  have fc :11∉(PA.Term.var r.C).vars:=by simp [PA.Term.vars,C]; have :=r.loAbove; omega
  have fi :11∉(PA.Term.var r.I).vars:=by simp [PA.Term.vars,I]; have :=r.loAbove; omega
  have fu :11∉(PA.Term.var r.U).vars:=by simp [PA.Term.vars,U]; have :=r.loAbove; omega
  have fv :11∉(PA.Term.var r.V).vars:=by simp [PA.Term.vars,V]; have :=r.loAbove; omega
  unfold recMoveRow
  apply quantifyReceipt_pass
  intro Δ e' δ hh
  let val:=fun it : Term Γ .nat=>Term.prim (.recN base step) (Fin.cases it (fun j=>term e (r.rest j)))
  have evalVal (it : Term Γ .nat) : (val it).den f ρ=(PR.recN base step).eval (cons (it.den f ρ) xs) := by
    unfold val
    change (PR.recN base step).eval _=_
    congr
    funext j
    refine Fin.cases rfl (fun j=>term_den e (r.rest j) f ρ) j
  have ev : (fun j : Fin 2=>((Fin.cases (val (e.num r.I)) (fun _=>val (.app .succ (e.num r.I))) : Fin 2→Term Γ .nat) j).den f ρ)=vs := by
    funext j
    refine Fin.cases ?_ (fun _=>?_) j
    · change (val (e.num r.I)).den f ρ=u
      rw [evalVal]; rfl
    · change (val (.app .succ (e.num r.I))).den f ρ=v
      rw [evalVal]; rfl
  change (e'.den f δ).num=assign E r.U (fun j : Fin 2=>((Fin.cases (val (e.num r.I)) (fun _=>val (.app .succ (e.num r.I))) : Fin 2→Term Γ .nat) j).den f ρ) at hh
  rw [ev] at hh
  have bu:(e'.den f δ).num r.B=E r.B:=by rw [hh]; exact assignBelow _ _ _ _ (by unfold B U; omega)
  have cu:(e'.den f δ).num r.C=E r.C:=by rw [hh]; exact assignBelow _ _ _ _ (by unfold C U; omega)
  have ii:(e'.den f δ).num r.I=i:=by rw [hh]; exact assignBelow _ _ _ _ (by unfold I U; omega)
  have uu:(e'.den f δ).num r.U=u:=by rw [hh]; exact readAssign E r.U vs 0
  have vv:(e'.den f δ).num r.V=v:=by rw [hh]; exact readAssign E r.U vs 1
  have restE : ∀ j,(r.rest j).eval (e'.den f δ).num=xs j:=by
    intro j; rw [hh]; exact argAssign r E r.U vs loU j.succ
  apply PositiveReceipt.and_pass
  · apply betaReceipt_pass _ _ _ _ _ fb fc fi fu
    change betaSlot ((e'.den f δ).num r.B) ((e'.den f δ).num r.C) ((e'.den f δ).num r.I) ((e'.den f δ).num r.U)
    rw [bu,cu,ii,uu]
    exact h i (Nat.le_of_lt hi)
  · apply PositiveReceipt.and_pass
    · apply betaReceipt_pass _ _ _ _ _ fb fc (by exact fi) fv
      change betaSlot ((e'.den f δ).num r.B) ((e'.den f δ).num r.C) (((e'.den f δ).num r.I)+1) ((e'.den f δ).num r.V)
      rw [bu,cu,ii,vv]
      exact h (i+1) hi
    · apply hs.receiptCorrect
      have eqargs : (fun j=>(r.stepArgs j).eval (e'.den f δ).num)=cons u (cons i xs):=by
        funext j
        refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun j=>restE j) j) j
        · exact uu
        · exact ii
      rw [eqargs]
      change step.eval (cons u (cons i xs))=(e'.den f δ).num r.V
      rw [vv]
      rfl

theorem move_pass {Γ n} (r : RecFrame n) (base : PR n) (step : PR (n+2)) (s : GraphBuilder step)
    (hs : GraphBuilder.Valid step s) (e : Env Γ) (f : Nat→Nat) (ρ : DEnv Γ)
    (h : r.trace base step (e.den f ρ).num) :
    (r.recMoveReceipt base step s e).passes f ρ := by
  unfold recMoveReceipt
  apply PositiveReceipt.bAll_pass
  intro i hi
  let e':=body0 e r.I
  let E:=(e.den f ρ).num
  let δ : DEnv (.nat::Γ):=extendD ρ i
  have envE : (e'.den f δ).num=PA.Env.update E r.I i:=by
    change ((body0 e r.I).den f δ).num=_
    rw [body0Exact]
    funext j
    by_cases z:r.I=j
    · subst j; simp [DEnvS.withNum,PA.Env.update]
    · simp [DEnvS.withNum,PA.Env.update,z,Ne.symm z,E]
  have loI:r.lo≤r.I:=by unfold I; omega
  have eb:(e'.den f δ).num r.B=E r.B:=by rw [envE]; simp [PA.Env.update,show r.B≠r.I by unfold B I; omega]
  have ec:(e'.den f δ).num r.C=E r.C:=by rw [envE]; simp [PA.Env.update,show r.C≠r.I by unfold C I; omega]
  have ei:(e'.den f δ).num r.I=i:=by rw [envE]; simp [PA.Env.update]
  have argE (j:Fin (n+1)):(r.ts j).eval (e'.den f δ).num=(r.ts j).eval E:=by
    rw [envE]
    exact argUpdate r E r.I i loI j
  have h' : r.trace base step (e'.den f δ).num:=by
    intro j hj
    rw [argE] at hj
    rw [eb,ec]
    have er : (fun k=>(r.rest k).eval (e'.den f δ).num)=fun k=>(r.rest k).eval E:=by
      funext k; exact argE k.succ
    rw [er]
    exact h j hj
  have hi' : (e'.den f δ).num r.I < (r.ts 0).eval (e'.den f δ).num:=by
    rw [ei,argE,←term_den e (r.ts 0) f ρ]
    exact hi
  exact moveRow_pass r base step s hs e' f δ h' hi'

#print axioms move_pass
end RecFrame
end Ground.Elementary.Functional
