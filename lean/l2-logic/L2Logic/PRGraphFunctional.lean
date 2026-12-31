import L2Logic.PRRecAgreementInduction

/-! Uniform object-level functionality of the existing all-arity
primitive-recursive graph compiler. For recursion, both actual graphs
are compared in one fixed fresh trace frame. Their final values agree
by literal arithmetic induction over the original beta rows. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
variable {T : L2.Form→Prop}

theorem functionalRec {m : Nat} (b : PR m) (s : PR (m+2))
    (hb : GraphFunctional T b) (hs : GraphFunctional T s) : GraphFunctional T (.recN b s) := by
  intro Γ ts out out' d e
  let k:=ts 0
  let rest : Fin m→Term:=fun i=>ts i.succ
  let used:=11::(out.vars++out'.vars++(List.ofFn ts).flatMap Term.vars)
  let lo:=freshVar used
  have low (v : Nat) (h : v∈used) : v<lo:=by
    unfold lo freshVar; have :=le_maxVar h; omega
  have h11 : 11<lo:=low 11 (by simp [used])
  have ho : ∀ v∈out.vars,v<lo:=fun v h=>low v (by simp [used,h])
  have ho' : ∀ v∈out'.vars,v<lo:=fun v h=>low v (by simp [used,h])
  have ht (i : Fin (m+1)) : ∀ v∈(ts i).vars,v<lo:=by
    intro v h
    have e : v∈(List.ofFn ts).flatMap Term.vars:=List.mem_flatMap.mpr ⟨ts i,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩
    exact low v (List.mem_cons_of_mem _ (List.mem_append_right _ e))
  have hk : ∀ v∈k.vars,v<lo:=ht 0
  have hr (i : Fin m) : ∀ v∈(rest i).vars,v<lo:=ht i.succ
  have eta : Fin.cases k rest=ts:=by funext i; exact Fin.cases rfl (fun _=>rfl) i
  let F:=compileFrame lo b s rest
  have ready : F.Ready:=compileFrameReady lo b s rest h11 hr
  have fn : FrameFunctional T F:=compileFrameFunctional lo b s rest hr hb hs
  have ck : F.SlotClean k:=RecFrame.slotBelow hk
  have co : F.SlotClean out:=RecFrame.slotBelow ho
  have co' : F.SlotClean out':=RecFrame.slotBelow ho'
  have dF : D T Γ (F.full k out) := by
    apply (compileFrameEquiv lo b s rest k out h11 hr hk ho).mpr
    rwa [eta]
  have eF : D T Γ (F.full k out') := by
    apply (compileFrameEquiv lo b s rest k out' h11 hr hk ho').mpr
    rwa [eta]
  apply RecFrame.withFull ready ck co dF []
  intro a c _ _ ca cc st last
  let Δ:=Γ++[.ex0 F.C (F.fullBody (.var a) (.var F.C) k out)]++[F.fullBody (.var a) (.var c) k out]
  have e' : D T Δ (F.full k out'):=weaken eF (fun f hf=>List.mem_append_left _ (List.mem_append_left _ hf))
  apply RecFrame.withFull ready ck co' e' []
  intro a' c' _ _ ca' cc' st' last'
  let E:=Δ++[.ex0 F.C (F.fullBody (.var a') (.var F.C) k out')]++[F.fullBody (.var a') (.var c') k out']
  have exE : ∀ f∈Δ,f∈E:=fun f hf=>List.mem_append_left _ (List.mem_append_left _ hf)
  apply RecFrame.withLast ready ca.1 cc.1 ck co (weaken (Δ:=E) last exE) []
  intro i u _ _ ci cu eqI betaU eqU
  let E2:=E++[.ex0 F.U (F.lastAt (.var a) (.var c) k out (.var i) (.var F.U))]++
    [F.lastAt (.var a) (.var c) k out (.var i) (.var u)]
  have ex2 : ∀ f∈E,f∈E2:=fun f hf=>List.mem_append_left _ (List.mem_append_left _ hf)
  apply RecFrame.withLast ready ca'.1 cc'.1 ck co' (weaken (Δ:=E2) last' ex2) []
  intro j v _ _ cj cv eqJ betaV eqV
  let Φ:=E2++[.ex0 F.U (F.lastAt (.var a') (.var c') k out' (.var j) (.var F.U))]++
    [F.lastAt (.var a') (.var c') k out' (.var j) (.var v)]
  have ext : ∀ f∈E2,f∈Φ:=fun f hf=>List.mem_append_left _ (List.mem_append_left _ hf)
  have extE : ∀ f∈E,f∈Φ:=fun f h=>ext f (ex2 f h)
  have extΔ : ∀ f∈Δ,f∈Φ:=fun f h=>extE f (exE f h)
  have jI : D T Φ (.eq (.var j) (.var i)):=eqTrans eqJ (eqSymm (weaken eqI ext))
  have betaV' := betaIndexEq (RecFrame.no11 cj.1) (RecFrame.no11 ci.1) jI betaV
  have same := RecFrame.traceValueEq ready fn ca.1 cc.1 ca'.1 cc'.1 ck ci cu cv
    (st.weaken extΔ) (st'.weaken extE) (ltSuccFromEq (weaken eqI ext))
    (weaken betaU ext) betaV'
  exact eqTrans (eqTrans (eqSymm (weaken eqU ext)) same) eqV

/-- All-arity functionality of the literal original arithmetic graph
compiler, as a transformer of actual contextual object proofs. -/
theorem compileFunctional {m : Nat} (p : PR m) : GraphFunctional T p := by
  induction p with
  | zero => exact functionalZero _
  | succ => exact functionalSucc
  | proj i => exact functionalProj i
  | comp f gs ih jh => exact functionalComp f gs ih jh
  | recN b s ih jh => exact functionalRec b s ih jh

/-- Closed object theorem, convenient when a graph functionality fact
is needed as a literal Hilbert consequence. -/
theorem compileFunctionalImp {m : Nat} (p : PR m) (ts : Fin m→Term) (a b : Term) :
    L2Logic.ACA0.Derives T (.imp (graph p ts a) (.imp (graph p ts b) (.eq a b))) := by
  change D T [] (.imp (graph p ts a) (.imp (graph p ts b) (.eq a b)))
  apply introImp
  apply introImp
  exact compileFunctional p _ ts a b (hyp (by simp)) (hyp (by simp))

#print axioms compileFunctionalImp
end L2Logic.ACA0.Context
