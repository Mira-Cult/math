import L2Logic.PRGraphCoherence

/-! Exact successor graph coherence in the original object calculus.
A complete trace at successor n exposes the previous trace and its
last step. Conversely, totality and functional uniqueness assemble
the matching graph without changing its source syntax. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

namespace RecFrame

theorem slotOutside {F : RecFrame} {t : Term} (h : F.SlotClean t) :
    ∀ x∈t.vars,x<F.lo ∨ F.lo+4<x := by
  intro x hx
  have b : x≠F.B:=fun e=>slotB h (e ▸ hx)
  have c : x≠F.C:=fun e=>slotC h (e ▸ hx)
  have i : x≠F.I:=fun e=>slotI h (e ▸ hx)
  have u : x≠F.U:=fun e=>slotU h (e ▸ hx)
  have v : x≠F.V:=fun e=>slotV h (e ▸ hx)
  unfold B at b; unfold C at c; unfold I at i; unfold U at u; unfold V at v
  omega

theorem movesRestrict {F : RecFrame} {b c j k : Term} (hj : F.SlotClean j) (hk : F.SlotClean k)
    (lt : D T Γ (.lt j k)) (d : D T Γ (F.moves b c k)) :
    D T Γ (F.moves b c j) := by
  let l:=L2.Form.lt j k
  let p:=F.moves b c k
  have rule : D T [] (.imp l (.imp p (F.moves b c j))) := by
    apply introImp
    apply introImp
    apply gen0
    · apply introImp
      let Δ:=[l,p,.lt (.var F.I) j]
      have h1 : D T Δ (.lt (.var F.I) j):=hyp (by simp [Δ])
      have h2 : D T Δ (.lt j k):=hyp (by simp [Δ,l])
      have h : D T Δ p:=hyp (by simp [Δ])
      exact mp (all0Self h) (ltTrans h1 h2)
    · intro f hf
      simp only [List.nil_append,List.cons_append,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl
      · simp [l,L2.Form.freeNumVars,slotI hj,slotI hk]
      · simp [p,moves,L2.Form.freeNumVars]
  exact mp (mp (weaken rule (by simp)) lt) d

theorem withIndexEq {F : RecFrame} (k : Term) (goal : L2.Form) (avoid : List Nat)
    (branch : ∀ j,j∉avoid → F.WitnessClean (.var j) →
      D T (Γ++[.eq (.var j) k]) (.eq (.var j) k) → D T (Γ++[.eq (.var j) k]) goal) :
    D T Γ goal := by
  let used:=k.vars++F.witnessAvoid++Γ.flatMap L2.Form.freeNumVars++goal.freeNumVars++avoid
  let j:=freshVar used
  have f : j∉used:=freshVar_not_mem used
  have jk : j∉k.vars:=fun h=>f (by simp [used,h])
  have cj:=witnessVar F (x:=j) (fun h=>f (by simp [used,h]))
  have ex : D T Γ (.ex0 j (.eq (.var j) k)) := by
    apply ex0Intro (s:=k)
    · trivial
    · simp [L2.Form.subst0,Term.subst,term_subst_of_not_mem _ _ _ jk]
      exact eqRefl k
  apply ex0Elim ex (branch j (fun h=>f (by simp [used,h])) cj (hyp (by simp)))
  · intro p hp h
    have e : j∈Γ.flatMap L2.Form.freeNumVars:=List.mem_flatMap.mpr ⟨p,hp,h⟩
    exact f (by simp [used,e])
  · intro h; exact f (by simp [used,h])

end RecFrame

/-- Local source graph reconstruction from the final two actual
beta rows. The context is abstract, so proof search does not need to
normalize the preceding existential-opening context. -/
theorem recSuccWitnessGraphs {m : Nat} (lo : Nat) (b : PR m) (s : PR (m+2)) (ts : Fin m→Term)
    (n out : Term) (F : RecFrame) (fEq : F=compileFrame lo b s ts)
    (h11 : 11<lo) (ht : ∀ i,∀ x∈(ts i).vars,x<lo)
    (ready : F.Ready) (ck : F.SlotClean (.succ n))
    {a c j u v i w : Term}
    (ca : F.WitnessClean a) (cc : F.WitnessClean c) (cj : F.WitnessClean j)
    (cu : F.WitnessClean u) (cv : F.WitnessClean v) (ci : F.WitnessClean i) (cw : F.WitnessClean w)
    (st : RecFrame.StateProof T Γ F a c (.succ n))
    (eqJ : D T Γ (.eq j n)) (eqI : D T Γ (.eq i (.succ n))) (eqW : D T Γ (.eq w out))
    (current : D T Γ (betaL2 a c j u)) (next : D T Γ (betaL2 a c (.succ j) v))
    (betaW : D T Γ (betaL2 a c i w)) (step : D T Γ (F.stepAt j u v)) :
    D T Γ (graph (.recN b s) (Fin.cases n ts) u) ∧
      D T Γ (graph s (Fin.cases u (Fin.cases n ts)) out) := by
  subst F
  let F:=compileFrame lo b s ts
  have ij : D T Γ (.eq i (.succ j)):=eqTrans eqI (eqSymm (congrSucc eqJ))
  have bw := betaIndexEq (j:=.succ j) (RecFrame.no11 ci.1) (RecFrame.no11 cj.1) ij betaW
  have vw := betaValueEq (i:=.succ j) (RecFrame.no11 ca.1) (RecFrame.no11 cc.1)
    (RecFrame.no11 cj.1) (RecFrame.no11 cv.1) (RecFrame.no11 cw.1) next bw
  have vOut := eqTrans vw eqW
  have stepGraph : D T Γ (graph s (Fin.cases u (Fin.cases j ts)) v):=
    (compileFrameStep lo b s ts ht cj cu cv).mp step
  have stepArgsEq (i : Fin (m+2)) : D T Γ (.eq (Fin.cases u (Fin.cases j ts) i) (Fin.cases u (Fin.cases n ts) i)) := by
    refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun k=>?_) i) i
    · exact eqRefl _
    · exact eqJ
    · exact eqRefl _
  have stepFinal := graphEqOutput s (Fin.cases u (Fin.cases n ts)) vOut
    (graphEqArgs s _ _ v stepArgsEq stepGraph)
  have restricted : D T Γ (F.moves a c j):=
    RecFrame.movesRestrict (RecFrame.slotOfClean cj.1) ck (ltSuccFromEq eqJ) st.moves
  have smaller : D T Γ (F.full j u):=RecFrame.fullIntro ready ca.1 cc.1 cj.1 cu.1 ⟨st.init,restricted⟩ current
  have graphPrev := (compileFrameEquivFresh lo b s ts j u h11 ht
    (RecFrame.slotOutside (RecFrame.slotOfClean cj.1)) (RecFrame.slotOutside (RecFrame.slotOfClean cu.1))).mp smaller
  have prevArgsEq (i : Fin (m+1)) : D T Γ (.eq (Fin.cases j ts i) (Fin.cases n ts i)) := by
    refine Fin.cases ?_ (fun j=>?_) i
    · exact eqJ
    · exact eqRefl _
  have prevFinal := graphEqArgs (.recN b s) _ _ u prevArgsEq graphPrev
  exact ⟨prevFinal,stepFinal⟩

theorem withRecSucc {m : Nat} (b : PR m) (s : PR (m+2)) (ts : Fin m→Term) (n out : Term)
    (d : D T Γ (graph (.recN b s) (Fin.cases (.succ n) ts) out)) (goal : L2.Form) (avoid : List Nat)
    (branch : ∀ (Δ : List L2.Form) (u : Nat), u∉avoid → (∀ p∈Γ,p∈Δ) →
      D T Δ (graph (.recN b s) (Fin.cases n ts) (.var u)) →
      D T Δ (graph s (Fin.cases (.var u) (Fin.cases n ts)) out) → D T Δ goal) :
    D T Γ goal := by
  let used:=11::(n.vars++out.vars++(List.ofFn ts).flatMap Term.vars)
  let lo:=freshVar used
  have low (v : Nat) (h : v∈used) : v<lo:=by
    unfold lo freshVar; have :=le_maxVar h; omega
  have h11 : 11<lo:=low 11 (by simp [used])
  have ho : ∀ v∈out.vars,v<lo:=fun v h=>low v (by simp [used,h])
  have hn : ∀ v∈n.vars,v<lo:=fun v h=>low v (by simp [used,h])
  have ht (i : Fin m) : ∀ v∈(ts i).vars,v<lo:=by
    intro v h
    have e : v∈(List.ofFn ts).flatMap Term.vars:=List.mem_flatMap.mpr ⟨ts i,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩
    exact low v (List.mem_cons_of_mem _ (List.mem_append_right _ e))
  let F:=compileFrame lo b s ts
  have ready : F.Ready:=compileFrameReady lo b s ts h11 ht
  have ck : F.SlotClean (.succ n):=RecFrame.slotBelow hn
  have co : F.SlotClean out:=RecFrame.slotBelow ho
  have dF := (compileFrameEquiv lo b s ts (.succ n) out h11 ht hn ho).mpr d
  apply RecFrame.withFull ready ck co dF avoid
  intro a c _ _ ca cc st last
  let Δ:=Γ++[.ex0 F.C (F.fullBody (.var a) (.var F.C) (.succ n) out)]++
    [F.fullBody (.var a) (.var c) (.succ n) out]
  apply RecFrame.withIndexEq (F:=F) n goal avoid
  intro j _ cj eqJ
  let E:=Δ++[.eq (.var j) n]
  have stE := st.weaken (Δ:=E) (fun p h=>List.mem_append_left _ h)
  have lt : D T E (.lt (.var j) (.succ n)):=ltSuccFromEq eqJ
  have mv := RecFrame.movesAt (RecFrame.slotI ck) cj stE.moves lt
  apply RecFrame.withMove ready ca.1 cc.1 cj mv avoid
  intro u v hu _ cu cv current next step
  let E2:=E++[F.moveInner (.var a) (.var c) (.var j) (.var u)]++
    [F.openedMove (.var a) (.var c) (.var j) (.var u) (.var v)]
  have extE : ∀ p∈E,p∈E2:=fun p h=>List.mem_append_left _ (List.mem_append_left _ h)
  have extΔ : ∀ p∈Δ,p∈E2:=fun p h=>extE p (List.mem_append_left _ h)
  apply RecFrame.withLast ready ca.1 cc.1 ck co (weaken (Δ:=E2) last extΔ) avoid
  intro i w _ _ ci cw eqI betaW eqW
  let Φ:=E2++[.ex0 F.U (F.lastAt (.var a) (.var c) (.succ n) out (.var i) (.var F.U))]++
    [F.lastAt (.var a) (.var c) (.succ n) out (.var i) (.var w)]
  have ext2 : ∀ p∈E2,p∈Φ:=fun p h=>List.mem_append_left _ (List.mem_append_left _ h)
  have ext : ∀ p∈E,p∈Φ:=fun p h=>ext2 p (extE p h)
  have ext0 : ∀ p∈Γ,p∈Φ:=fun p h=>ext2 p (extΔ p (List.mem_append_left _ (List.mem_append_left _ h)))
  have result : D T Φ (graph (.recN b s) (Fin.cases n ts) (.var u)) ∧
      D T Φ (graph s (Fin.cases (.var u) (Fin.cases n ts)) out) :=
    recSuccWitnessGraphs lo b s ts n out F rfl h11 ht ready ck ca cc cj cu cv ci cw
      (stE.weaken ext) (weaken eqJ ext) eqI eqW (weaken current ext2) (weaken next ext2) betaW (weaken step ext2)
  exact branch Φ u hu ext0 result.1 result.2

private theorem succIntroFromWitness {m : Nat} (p : PR (m+1)) (s : PR (m+2)) (ts : Fin m→Term) (n u v y out : Term)
    (full : D T Γ (graph p (Fin.cases (.succ n) ts) y))
    (old : D T Γ (graph p (Fin.cases n ts) v))
    (new : D T Γ (graph s (Fin.cases v (Fin.cases n ts)) y))
    (prev : D T Γ (graph p (Fin.cases n ts) u))
    (step : D T Γ (graph s (Fin.cases u (Fin.cases n ts)) out)) :
    D T Γ (graph p (Fin.cases (.succ n) ts) out) := by
  have eq := compileFunctional p Γ (Fin.cases n ts) v u old prev
  have eqs (i : Fin (m+2)) : D T Γ (.eq (Fin.cases v (Fin.cases n ts) i)
      (Fin.cases u (Fin.cases n ts) i)) := by
    refine Fin.cases ?_ (fun i=>?_) i
    · exact eq
    · exact eqRefl _
  have new' := graphEqArgs s _ _ y eqs new
  have eqOut := compileFunctional s Γ (Fin.cases u (Fin.cases n ts)) y out new' step
  exact graphEqOutput p _ eqOut full

set_option maxHeartbeats 1000000 in
theorem graphRecSuccIntro {m : Nat} (b : PR m) (s : PR (m+2)) (ts : Fin m→Term) (n u out : Term)
    (prev : D T Γ (graph (.recN b s) (Fin.cases n ts) u))
    (step : D T Γ (graph s (Fin.cases u (Fin.cases n ts)) out)) :
    D T Γ (graph (.recN b s) (Fin.cases (.succ n) ts) out) := by
  let p:=PR.recN b s
  let args : Fin (m+1)→Term:=Fin.cases (.succ n) ts
  change D T Γ (graph p args out)
  apply withGraphValue p args (graph p args out) []
  intro y _ d
  let Δ:=Γ++[graph p args (.var y)]
  apply withRecSucc (Γ:=Δ) b s ts n (.var y) d (graph p args out) []
  intro Φ v _ ext old new
  have e : ∀ f∈Γ,f∈Φ:=fun f h=>ext f (List.mem_append_left _ h)
  exact succIntroFromWitness p s ts n u (.var v) (.var y) out (weaken d ext) old new
    (weaken prev e) (weaken step e)

#print axioms withRecSucc
#print axioms graphRecSuccIntro
end L2Logic.ACA0.Context
