import L2Logic.PRRecAgreement

/-! Functional base/step templates derived from component graph
functionality. Actual compiler substitutions are justified by the
verified finite lexical substitution theorem, not a new graph. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
variable {T : L2.Form→Prop} {Γ : List L2.Form}

structure FrameFunctional (T : L2.Form→Prop) (F : RecFrame) : Prop where
  initial : ∀ Γ u v, F.WitnessClean u → F.WitnessClean v →
    D T Γ (F.initial.subst0 F.U u) → D T Γ (F.initial.subst0 F.U v) → D T Γ (.eq u v)
  step : ∀ Γ i u u' v v', F.WitnessClean i → F.WitnessClean u → F.WitnessClean u' →
    F.WitnessClean v → F.WitnessClean v' → D T Γ (.eq u u') →
    D T Γ (F.stepAt i u v) → D T Γ (F.stepAt i u' v') → D T Γ (.eq v v')

theorem compileFrameInitial {m : Nat} (lo : Nat) (b : PR m) (s : PR (m+2)) (ts : Fin m→Term)
    (ht : ∀ i,∀ x∈(ts i).vars,x<lo) {u : Term} (hu : (compileFrame lo b s ts).WitnessClean u) :
    D T Γ ((compileFrame lo b s ts).initial.subst0 (lo+3) u) ↔ D T Γ (graph b ts u) := by
  let F:=compileFrame lo b s ts
  have safe : SafeSubs [(lo+3,u)] (graph b ts (.var (lo+3))) := by
    intro a ha x hx
    have eq : a=(lo+3,u):=by simpa using ha
    subst a
    exact hu.2.1 x hx
  have h := graphMultiSubst (T:=T) (Γ:=Γ) b ts (.var (lo+3)) _ safe
  have args : (fun i=>termSubs [(lo+3,u)] (ts i))=ts := by
    funext i
    have hu' : lo+3∉(ts i).vars := fun e=>by have :=ht i _ e; omega
    simp [termSubs,term_subst_of_not_mem _ _ _ hu']
  rwa [args,show termSubs [(lo+3,u)] (.var (lo+3))=u by simp [termSubs,Term.subst]] at h

theorem compileFrameStep {m : Nat} (lo : Nat) (b : PR m) (s : PR (m+2)) (ts : Fin m→Term)
    (ht : ∀ j,∀ x∈(ts j).vars,x<lo) {i u v : Term}
    (hi : (compileFrame lo b s ts).WitnessClean i)
    (hu : (compileFrame lo b s ts).WitnessClean u)
    (hv : (compileFrame lo b s ts).WitnessClean v) :
    D T Γ ((compileFrame lo b s ts).stepAt i u v) ↔
      D T Γ (graph s (Fin.cases u (Fin.cases i ts)) v) := by
  let F:=compileFrame lo b s ts
  let args : Fin (m+2)→Term:=Fin.cases (.var (lo+3)) (Fin.cases (.var (lo+2)) ts)
  let ss : List (Nat×Term):=[(lo+2,i),(lo+3,u),(lo+4,v)]
  have safe : SafeSubs ss (graph s args (.var (lo+4))) := by
    intro a ha x hx
    simp only [ss,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact hi.2.2 x hx
    · exact hu.2.2 x hx
    · exact hv.2.2 x hx
  have argsEq : (fun j=>termSubs ss (args j))=Fin.cases u (Fin.cases i ts) := by
    funext j
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>?_ ) j) j
    · change termSubs ss (.var (lo+3))=u
      have no : lo+4∉u.vars:=RecFrame.noV hu.1
      simp [ss,termSubs,Term.subst,term_subst_of_not_mem _ _ _ no]
    · change termSubs ss (.var (lo+2))=i
      have noU : lo+3∉i.vars:=RecFrame.noU hi.1
      have noV : lo+4∉i.vars:=RecFrame.noV hi.1
      simp [ss,termSubs,Term.subst,term_subst_of_not_mem _ _ _ noU,term_subst_of_not_mem _ _ _ noV]
    · change termSubs ss (ts k)=ts k
      have no (a : Nat) (h : lo≤a) : a∉(ts k).vars:=fun e=>Nat.not_lt_of_ge h (ht k a e)
      simp [ss,termSubs,term_subst_of_not_mem _ _ _ (no (lo+2) (by omega)),
        term_subst_of_not_mem _ _ _ (no (lo+3) (by omega)),term_subst_of_not_mem _ _ _ (no (lo+4) (by omega))]
  have outEq : termSubs ss (.var (lo+4))=v:=by simp [ss,termSubs,Term.subst]
  have h := graphMultiSubst (T:=T) (Γ:=Γ) s args (.var (lo+4)) ss safe
  rwa [argsEq,outEq] at h

theorem compileFrameFunctional {m : Nat} (lo : Nat) (b : PR m) (s : PR (m+2)) (ts : Fin m→Term)
    (ht : ∀ j,∀ x∈(ts j).vars,x<lo)
    (hb : GraphFunctional T b) (hs : GraphFunctional T s) :
    FrameFunctional T (compileFrame lo b s ts) := by
  constructor
  · intro Γ u v hu hv d e
    exact hb Γ ts u v ((compileFrameInitial lo b s ts ht hu).mp d)
      ((compileFrameInitial lo b s ts ht hv).mp e)
  · intro Γ i u u' v v' hi hu hu' hv hv' eq d e
    let args : Fin (m+2)→Term:=Fin.cases u (Fin.cases i ts)
    let args' : Fin (m+2)→Term:=Fin.cases u' (Fin.cases i ts)
    have eqs (j : Fin (m+2)) : D T Γ (.eq (args' j) (args j)) := by
      refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>?_) j) j
      · exact eqSymm eq
      · exact eqRefl _
      · exact eqRefl _
    have dg : D T Γ (graph s args v):=(compileFrameStep lo b s ts ht hi hu hv).mp d
    have eg : D T Γ (graph s args' v'):=(compileFrameStep lo b s ts ht hi hu' hv').mp e
    exact hs Γ args v v' dg (graphEqArgs s args' args v' eqs eg)

#print axioms compileFrameFunctional
end L2Logic.ACA0.Context
