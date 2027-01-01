import ParameterFreeReadersPhysicalRank.CPS.PrimitiveIRAdmission
import ParameterFreeReadersPhysical.ScopedAnnotation

namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.Port Aperture.Bridge
set_option autoImplicit false
set_option linter.unusedSimpArgs false
local infixr:55 " ⇒ " => Form.arr
local infixl:65 " @@" => IR.app

theorem namedCodeArgsChecked (m n d c : Nat) (ctx : List PoolMark)
    (hx : PoolMark.val d N∈ctx) (hy : PoolMark.val (d+1) N∈ctx) :
    IRArgsChecked m n ctx (namedCodeArgs d c) := by
  refine ⟨namedCodeArgsForm d c,?_⟩
  intro i k ctx' inc
  refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun t=>Fin.elim0 t) i) i) i
  · exact numIRChecked _ _ _ _ _
  · exact ckVar (numGoal _ _ _) (inc _ hx)
  · exact ckVar (numGoal _ _ _) (inc _ hy)

theorem dispatchIRChecked (p : PR 3) (m n d c : Nat) (ctx : List PoolMark)
    (hx : PoolMark.val d N∈ctx) (hy : PoolMark.val (d+1) N∈ctx) :
    (dispatchIR p d c).checkedCore true m n false ctx :=
  prIRChecked p m n ctx _ _ _ (namedCodeArgsChecked m n d c ctx hx hy)

theorem sourceLocal {m n : Nat} {Γ : List Form} {t : IR}
    (h : t.sourceChecked m n Γ) : FormLocal m n t.form := by
  cases t <;> exact h.1

theorem localGoal {m n : Nat} {a : Form} (h : FormLocal m n a) : GoalValid m n false a :=
  ⟨h.1,h.2,rfl⟩

/-- Original stack marks are preserved by the actual renaming and
the target pool. Extra administrative bindings need not come from
the source context. -/
def IRPoolRel (Γ : List Form) (σ : Nat→Nat) (ctx : List PoolMark) : Prop :=
  ∀ i j a, findName i (namesAt Γ.length)=some j → Γ[j]?=some a → PoolMark.val (σ i) a∈ctx

theorem IRPoolRel.extra {Γ : List Form} {σ : Nat→Nat} {ctx : List PoolMark}
    (h : IRPoolRel Γ σ ctx) (e : PoolMark) : IRPoolRel Γ σ (e::ctx) :=
  fun i j a hi ha=>List.mem_cons_of_mem _ (h i j a hi ha)

theorem IRPoolRel.bind {Γ : List Form} {σ : Nat→Nat} {ctx : List PoolMark}
    (h : IRPoolRel Γ σ ctx) (a : Form) (d : Nat) :
    IRPoolRel (a::Γ) (renameBind σ Γ.length d) (.val d a::ctx) := by
  intro i j b hi hb
  by_cases e : i=Γ.length
  · subst i
    simp [namesAt,findName] at hi
    subst j
    simp at hb
    subst b
    simp [renameBind]
  · simp only [List.length_cons,namesAt,findName,e,ite_false] at hi
    cases he:findName i (namesAt Γ.length) with
    | none=>simp [he] at hi
    | some k=>
      simp [he] at hi
      subst j
      have hb' : Γ[k]?=some b := hb
      have hm := h i k b he hb'
      simp [renameBind,Ne.symm e,hm]

theorem IRPoolRel.raise {Γ : List Form} {σ : Nat→Nat} {ctx : List PoolMark}
    (h : IRPoolRel Γ σ ctx) : IRPoolRel (Γ.map Form.raise) σ (ctx.map PoolMark.raise) := by
  intro i j a hi ha
  simp only [List.length_map] at hi
  cases e : Γ[j]? with
  | none=>simp [List.getElem?_map,e] at ha
  | some b=>
    simp [List.getElem?_map,e] at ha
    subst a
    exact List.mem_map.mpr ⟨.val (σ i) b,h i j b hi e,rfl⟩

theorem churchDispatchChecked (p : PR 3) (t : IR) :
    ∀ m n Γ ctx σ d, t.sourceChecked m n Γ → IRPoolRel Γ σ ctx →
      (churchDispatch p σ d t).checkedCore true m n false ctx := by
  induction t with
  | var i a =>
    intro m n Γ ctx σ d h rel
    obtain ⟨j,hj,ha⟩:=h.2
    exact ckVar (localGoal h.1) (rel _ _ _ hj ha)
  | lam i a t ih =>
    intro m n Γ ctx σ d h rel
    obtain ⟨he,ha,ht⟩:=h.2
    subst i
    exact ckLamOrd (localGoal ha) (ih _ _ _ _ _ _ ht (rel.bind a d))
  | app f x ihf ihx =>
    intro m n Γ ctx σ d h rel
    obtain ⟨hf,hx,he⟩:=h.2
    exact ckApp (b:=(f@@x).form) (ihf _ _ _ _ _ _ hf rel) (ihx _ _ _ _ _ _ hx rel)
      (by rw [churchDispatchForm,churchDispatchForm,he])
  | gen stored t ih =>
    intro m n Γ ctx σ d h rel
    obtain ⟨e,ht,hc⟩:=h.2
    subst stored
    refine ⟨?_,rfl,ih _ _ _ _ _ _ hc rel.raise⟩
    have eq := churchDispatchForm p (.gen false t) σ d
    exact eq.symm ▸ localGoal h.1
  | spec t a ih =>
    intro m n Γ ctx σ d h rel
    obtain ⟨ha,ht,b,hb⟩:=h.2
    refine ⟨?_,rfl,localGoal ha,ih _ _ _ _ _ _ ht rel,⟨b,?_⟩,rfl⟩
    · have eq := churchDispatchForm p (.spec t a) σ d
      exact eq.symm ▸ localGoal h.1
    · rw [churchDispatchForm,hb]; rfl
  | num k=>intros; exact numIRChecked _ _ _ _ _
  | draw=>intros; exact ⟨numGoal _ _ false,rfl,rfl⟩
  | recur c z s ihc ihz ihs =>
    intro m n Γ ctx σ d h rel
    obtain ⟨hc,hz,hs,ec,es⟩:=h.2
    have hN:=numGoal m n false
    have ha:=localGoal (sourceLocal hz)
    let Q:=N⇒z.form⇒z.form
    have hQ : GoalValid m n false Q:=hN.arr ha.ordinary (by simp)
    have cc:=ihc m n Γ ctx σ d hc rel
    have cz:=ihz m n Γ (.val d N::ctx) σ (d+1) hz (rel.extra _)
    have cs:=ihs m n Γ (.val (d+1) z.form::.val d N::ctx) σ (d+2) hs ((rel.extra _).extra _)
    have cloop : (loopIR z.form d).checkedCore true m n false (.val (d+2) Q::.val (d+1) z.form::.val d N::ctx) :=
      loopIRChecked ha (by simp) (by simp) (by simp [Q])
    have c1:=ckApp (b:=z.form) (ckLamOrd hQ cloop) cs
      (by change Q⇒(loopIR z.form d).form = _; rw [loopIRForm,churchDispatchForm,es])
    have c2:=ckApp (b:=z.form) (ckLamOrd ha c1) cz
      (by simp [IR.form,churchDispatchForm,loopIRForm,Q])
    exact ckApp (b:=z.form) (ckLamOrd hN c2) cc
      (by simp [IR.form,churchDispatchForm,ec,loopIRForm,Q])
  | prim c x y ihx ihy =>
    intro m n Γ ctx σ d h rel
    obtain ⟨hx,hy,ex,ey⟩:=h.2
    have hN:=numGoal m n false
    have cx:=ihx m n Γ ctx σ d hx rel
    have cy:=ihy m n Γ (.val d N::ctx) σ (d+1) hy (rel.extra _)
    have cb : (dispatchIR p d c).checkedCore true m n false (.val (d+1) N::.val d N::ctx) :=
      dispatchIRChecked p m n d c _ (by simp) (by simp)
    have c1:=ckApp (b:=N) (ckLamOrd hN cb) cy (by simp [IR.form,churchDispatchForm,dispatchIRForm,ey])
    exact ckApp (b:=N) (ckLamOrd hN c1) cx (by simp [IR.form,churchDispatchForm,dispatchIRForm,ex])
  | port | endMark => intro m n Γ ctx σ d h rel; exact False.elim h.2

theorem churchWithDispatcherChecked (p : PR 3) (m : Nat) (t : IR)
    (h : t.sourceChecked m 0 []) :
    (churchWithDispatcher p t).checkedCore true m 0 false [.port] :=
  churchDispatchChecked p t m 0 [] [.port] id 0 h (by intro i j a hi ha; simp [namesAt,findName] at hi)

#print axioms dispatchIRChecked
#print axioms churchDispatchChecked
#print axioms churchWithDispatcherChecked
end ParameterFreeReaders.PhysicalPlacement
