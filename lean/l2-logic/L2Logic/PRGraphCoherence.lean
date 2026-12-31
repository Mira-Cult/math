import L2Logic.PRGraphFunctional

/-! Defining graph equations in the actual source calculus. This file
exposes the primitive/composition and recursion-zero clauses as proof
transformers; the successor clause uses the same finite trace frame. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.Spec.TraceEncoding PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem withGraphValue {m : Nat} (p : PR m) (ts : Fin m→Term) (goal : L2.Form) (avoid : List Nat)
    (branch : ∀ y, y∉avoid → D T (Γ++[graph p ts (.var y)]) (graph p ts (.var y)) →
      D T (Γ++[graph p ts (.var y)]) goal) : D T Γ goal := by
  let used:=(List.ofFn ts).flatMap Term.vars++Γ.flatMap L2.Form.freeNumVars++goal.freeNumVars++avoid
  let y:=freshVar used
  have f : y∉used:=freshVar_not_mem used
  have ht (i : Fin m) : y∉(ts i).vars := by
    intro h
    have e : y∈(List.ofFn ts).flatMap Term.vars:=List.mem_flatMap.mpr ⟨ts i,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩
    exact f (by simp [used,e])
  have d : D T Γ (.ex0 y (graph p ts (.var y))) := weaken (compileTotal p ts y ht) (by simp)
  apply ex0Elim d (branch y (fun h=>f (by simp [used,h])) (hyp (by simp)))
  · intro q hq h
    have e : y∈Γ.flatMap L2.Form.freeNumVars:=List.mem_flatMap.mpr ⟨q,hq,h⟩
    exact f (by simp [used,e])
  · intro h; exact f (by simp [used,h])

theorem withComposition {m k : Nat} (f : PR k) (gs : Fin k→PR m) (ts : Fin m→Term) (out : Term)
    (d : D T Γ (graph (.comp f gs) ts out)) (goal : L2.Form) (avoid : List Nat)
    (branch : ∀ lo (zs : Fin k→Term), zs=(fun i=>.var (lo+i.val)) →
      (∀ i : Fin k,lo+i.val∉avoid) →
      (∀ i,D T (Γ++[ofPA (.and (conjList (List.ofFn fun j=>compile (gs j) ts (zs j))) (compile f zs out))])
        (graph (gs i) ts (zs i))) →
      D T (Γ++[ofPA (.and (conjList (List.ofFn fun j=>compile (gs j) ts (zs j))) (compile f zs out))])
        (graph f zs out) →
      D T (Γ++[ofPA (.and (conjList (List.ofFn fun j=>compile (gs j) ts (zs j))) (compile f zs out))]) goal) :
    D T Γ goal := by
  let used:=out.vars++(List.ofFn ts).flatMap Term.vars++Γ.flatMap L2.Form.freeNumVars++goal.freeNumVars++avoid
  let lo:=freshVar used
  have low (v : Nat) (h : v∈used) : v<lo:=by
    unfold lo freshVar; have :=le_maxVar h; omega
  have ho : ∀ v∈out.vars,v<lo:=fun v h=>low v (by simp [used,h])
  have ht (i : Fin m) : ∀ v∈(ts i).vars,v<lo:=by
    intro v h
    have e : v∈(List.ofFn ts).flatMap Term.vars:=List.mem_flatMap.mpr ⟨ts i,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩
    exact low v (by simp [used,e])
  let zs : Fin k→Term:=fun i=>.var (lo+i.val)
  let P:=PALogic.Spec.PA.Form.and (conjList (List.ofFn fun j=>compile (gs j) ts (zs j))) (compile f zs out)
  have dP : D T Γ (ofPA (quantify lo k P)):=(compFrameEquiv f gs ts out lo ht ho).mp d
  apply quantifyElimFresh dP
  · intro x hx _ h
    exact Nat.not_lt_of_ge hx (low x (by simp [used,h]))
  · intro x hx _ p hp h
    have e : x∈Γ.flatMap L2.Form.freeNumVars:=List.mem_flatMap.mpr ⟨p,hp,h⟩
    exact Nat.not_lt_of_ge hx (low x (by simp [used,e]))
  · let Δ:=Γ++[ofPA P]
    let H:=under T Δ
    have body : D T Δ (ofPA P):=hyp (by simp [Δ])
    have comp : D T Δ (ofPA (conjList (List.ofFn fun j=>compile (gs j) ts (zs j)))):=H.mp (H.and_left _ _) body
    exact branch lo zs rfl (fun i h=>by have :=low (lo+i.val) (by simp [used,h]); omega)
      (fun i=>conjListElim comp _ (List.mem_ofFn.mpr ⟨i,rfl⟩)) (H.mp (H.and_right _ _) body)

theorem graphCompIntro {m k : Nat} (f : PR k) (gs : Fin k→PR m) (ts : Fin m→Term)
    (zs : Fin k→Term) (out : Term)
    (d : ∀ i,D T Γ (graph (gs i) ts (zs i))) (e : D T Γ (graph f zs out)) :
    D T Γ (graph (.comp f gs) ts out) := by
  let p:=PR.comp f gs
  apply withGraphValue p ts (graph p ts out) []
  intro y _ g
  let Δ:=Γ++[graph p ts (.var y)]
  apply withComposition f gs ts (.var y) g (graph p ts out) []
  intro lo vals _ _ comps result
  let Φ:=Δ++[ofPA (.and (conjList (List.ofFn fun j=>compile (gs j) ts (vals j))) (compile f vals (.var y)))]
  have ext : ∀ q∈Γ,q∈Φ:=fun q h=>List.mem_append_left _ (List.mem_append_left _ h)
  have eqs (i : Fin k) : D T Φ (.eq (vals i) (zs i)) :=
    compileFunctional (gs i) Φ ts _ _ (comps i) (weaken (d i) ext)
  have r := graphEqArgs f vals zs (.var y) eqs result
  have eq := compileFunctional f Φ zs _ _ r (weaken e ext)
  exact graphEqOutput p ts eq (weaken g (fun q h=>List.mem_append_left _ h))

theorem graphRecZeroForward {m : Nat} (b : PR m) (s : PR (m+2)) (ts : Fin m→Term) (out : Term)
    (d : D T Γ (graph (.recN b s) (Fin.cases .zero ts) out)) :
    D T Γ (graph b ts out) := by
  let used:=11::(out.vars++(List.ofFn ts).flatMap Term.vars)
  let lo:=freshVar used
  have low (v : Nat) (h : v∈used) : v<lo:=by
    unfold lo freshVar; have :=le_maxVar h; omega
  have h11 : 11<lo:=low 11 (by simp [used])
  have ho : ∀ v∈out.vars,v<lo:=fun v h=>low v (by simp [used,h])
  have ht (i : Fin m) : ∀ v∈(ts i).vars,v<lo:=by
    intro v h
    have e : v∈(List.ofFn ts).flatMap Term.vars:=List.mem_flatMap.mpr ⟨ts i,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩
    exact low v (by simp [used,e])
  let F:=compileFrame lo b s ts
  have ready : F.Ready:=compileFrameReady lo b s ts h11 ht
  have ck : F.SlotClean .zero:=RecFrame.slotOfClean (RecFrame.cleanZero F)
  have co : F.SlotClean out:=RecFrame.slotBelow ho
  have dF := (compileFrameEquiv lo b s ts .zero out h11 ht (by simp [Term.vars]) ho).mpr d
  apply RecFrame.withFull ready ck co dF []
  intro a c _ _ ca cc st last
  let Δ:=Γ++[.ex0 F.C (F.fullBody (.var a) (.var F.C) .zero out)]++[F.fullBody (.var a) (.var c) .zero out]
  apply RecFrame.withInit ready ca.1 cc.1 st.init []
  intro u _ cu betaU baseU
  let E:=Δ++[F.initAt (.var a) (.var c) (.var u)]
  apply RecFrame.withLast ready ca.1 cc.1 ck co (weaken (Δ:=E) last (fun q h=>List.mem_append_left _ h)) []
  intro i v _ _ ci cv eqI betaV eqV
  let Φ:=E++[.ex0 F.U (F.lastAt (.var a) (.var c) .zero out (.var i) (.var F.U))]++
    [F.lastAt (.var a) (.var c) .zero out (.var i) (.var v)]
  have ext : ∀ q∈E,q∈Φ:=fun q h=>List.mem_append_left _ (List.mem_append_left _ h)
  have eqV' := betaIndexEq (RecFrame.no11 ci.1) (by simp [Term.vars]) eqI betaV
  have eq := betaValueEq (RecFrame.no11 ca.1) (RecFrame.no11 cc.1) (by simp [Term.vars])
    (RecFrame.no11 cu.1) (RecFrame.no11 cv.1) (weaken betaU ext) eqV'
  have g : D T Φ (graph b ts (.var u)):=(compileFrameInitial lo b s ts ht cu).mp (weaken baseU ext)
  exact graphEqOutput b ts (eqTrans eq eqV) g

theorem graphRecZeroIntro {m : Nat} (b : PR m) (s : PR (m+2)) (ts : Fin m→Term) (out : Term)
    (d : D T Γ (graph b ts out)) : D T Γ (graph (.recN b s) (Fin.cases .zero ts) out) := by
  let p:=PR.recN b s
  let args : Fin (m+1)→Term:=Fin.cases Term.zero ts
  apply withGraphValue p args (graph p args out) []
  intro y _ g
  have base := graphRecZeroForward b s ts (.var y) g
  have eq := compileFunctional b _ ts (.var y) out base (weaken d (fun f h=>List.mem_append_left _ h))
  exact graphEqOutput p args eq g

#print axioms graphCompIntro
#print axioms graphRecZeroForward
#print axioms graphRecZeroIntro
end L2Logic.ACA0.Context
