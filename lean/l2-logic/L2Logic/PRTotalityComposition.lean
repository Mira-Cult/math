import L2Logic.PRGraphTransport
import L2Logic.ArithmeticContext
import L2Logic.PAEmbedding

/-! Literal existence of outputs for the primitive and composition
constructors of the original primitive-recursive graph compiler. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.Spec.TraceEncoding PALogic.PRRepresentation Aperture.Bridge LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def GraphTotal {m : Nat} (T : L2.Form→Prop)
    (cf : (Fin m→Term)→Term→PALogic.Spec.PA.Form) : Prop :=
  ∀ ts y, (∀ i,y∉(ts i).vars) → D T [] (.ex0 y (ofPA (cf ts (.var y))))

def GraphScope {m : Nat} (cf : (Fin m→Term)→Term→PALogic.Spec.PA.Form) : Prop :=
  ∀ ts out v, v∈(ofPA (cf ts out)).freeNumVars → PALogic.PRRepresentation.InTerms ts out v

theorem compileScope {m : Nat} (p : PR m) : GraphScope (compile p) := by
  intro ts out v h
  exact compile_scope p _ _ _ (by rwa [L2Logic.ofPA_freeNumVars] at h)

theorem graphFreeFresh {m : Nat} {cf : (Fin m→Term)→Term→PALogic.Spec.PA.Form}
    (scope : GraphScope cf) (ts : Fin m→Term) (out : Term) (x : Nat)
    (hi : ∀ i,x∉(ts i).vars) (ho : x∉out.vars) : x∉(ofPA (cf ts out)).freeNumVars := by
  intro h
  rcases scope ts out x h with h|⟨i,h⟩
  · exact ho h
  · exact hi i h

theorem conjListIntro (ps : List PALogic.Spec.PA.Form) (h : ∀ p∈ps,D T Γ (ofPA p)) :
    D T Γ (ofPA (conjList ps)) := by
  induction ps with
  | nil=>exact eqRefl .zero
  | cons p ps ih =>
    cases ps with
    | nil=>exact h p (by simp)
    | cons q qs=>
      exact (under T Γ).and_intro (h p (by simp)) (ih (fun p h'=>h p (List.mem_cons_of_mem _ h')))

theorem quantifySelfIntro (lo m : Nat) (p : PALogic.Spec.PA.Form) (d : D T Γ (ofPA p)) :
    D T Γ (ofPA (quantify lo m p)) := by
  induction m generalizing lo with
  | zero=>exact d
  | succ m ih =>
    have h:=ih (lo+1)
    exact ex0Intro (s:=.var lo) (safeNumSelf _ _) (by rwa [substNumSelf])

theorem collectWitnesses (rows : List (Nat×L2.Form)) (goal : L2.Form)
    (existsRows : ∀ a∈rows,D T [] (.ex0 a.1 a.2))
    (pairwise : rows.Pairwise (fun a b=>b.1∉a.2.freeNumVars))
    (fΓ : ∀ a∈rows,∀ q∈Γ,a.1∉q.freeNumVars)
    (fgoal : ∀ a∈rows,a.1∉goal.freeNumVars)
    (branch : D T (Γ++rows.map Prod.snd) goal) : D T Γ goal := by
  induction rows generalizing Γ with
  | nil=>simpa using branch
  | cons a rows ih =>
    have p := List.pairwise_cons.mp pairwise
    apply ex0Elim (weaken (existsRows a (by simp)) (by simp))
    · apply ih (Γ:=Γ++[a.2])
      · intro b hb; exact existsRows b (List.mem_cons_of_mem _ hb)
      · exact p.2
      · intro b hb q hq
        rcases List.mem_append.mp hq with h|h
        · exact fΓ b (List.mem_cons_of_mem _ hb) q h
        · have e : q=a.2:=by simpa using h
          subst q
          exact p.1 b hb
      · intro b hb; exact fgoal b (List.mem_cons_of_mem _ hb)
      · simpa [List.append_assoc] using branch
    · exact fΓ a (by simp)
    · exact fgoal a (by simp)

theorem totalComp {m k : Nat}
    {cf : (Fin k→Term)→Term→PALogic.Spec.PA.Form}
    {cg : Fin k→(Fin m→Term)→Term→PALogic.Spec.PA.Form}
    (hf : GraphTotal T cf) (hg : ∀ i,GraphTotal T (cg i))
    (sg : ∀ i,GraphScope (cg i)) :
    GraphTotal T (compSyntax cf cg) := by
  intro ts y fy
  let lo:=bound ts (.var y)
  let zs : Fin k→Term:=fun i=>.var (lo+i.val)
  let ps:=List.ofFn (fun i=>cg i ts (zs i))
  let rows := List.ofFn (fun i : Fin k=>(lo+i.val,ofPA (cg i ts (zs i))))
  let current:=PALogic.Spec.PA.Form.and (conjList ps) (cf zs (.var y))
  let goal:=L2.Form.ex0 y (ofPA (quantify lo k current))
  have ylo : y<lo:=boundOut ts (.var y) y (by simp [Term.vars])
  have argsFresh (i : Fin k) (j : Fin m) : lo+i.val∉(ts j).vars := by
    intro h
    have h' :=boundArg ts (.var y) j _ h
    omega
  have existsRows : ∀ a∈rows,D T [] (.ex0 a.1 a.2) := by
    intro a h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact hg i ts (lo+i.val) (argsFresh i)
  have pw : rows.Pairwise (fun a b=>b.1∉a.2.freeNumVars) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hlt
    simp only [rows,List.getElem_ofFn]
    apply graphFreeFresh (sg ⟨i,by simpa [rows] using hi⟩)
    · intro z
      exact argsFresh ⟨j,by simpa [rows] using hj⟩ z
    · simp [zs,Term.vars]; omega
  have fgoal : ∀ a∈rows,a.1∉goal.freeNumVars := by
    intro a h
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
    intro mem
    have hs : lo+i.val ∈ (ofPA (compSyntax cf cg ts (.var y))).freeNumVars := by
      exact (List.mem_filter.mp mem).1
    rw [L2Logic.ofPA_freeNumVars] at hs
    obtain ⟨_,cut⟩:=quantify_free hs
    have ilt := i.isLt
    omega
  change D T [] goal
  apply collectWitnesses rows goal existsRows pw (by simp) fgoal
  let Δ:=rows.map Prod.snd
  have d : D T Δ (.ex0 y (ofPA (cf zs (.var y)))) :=
    weaken (hf zs y (by intro i; simp [zs,Term.vars]; omega)) (by simp)
  apply ex0Elim d
  · let E:=Δ++[ofPA (cf zs (.var y))]
    have p : D T E (ofPA (conjList ps)):=by
      apply conjListIntro
      intro p hp
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp
      apply hyp
      apply List.mem_append_left
      apply List.mem_map.mpr
      exact ⟨(lo+i.val,ofPA (cg i ts (zs i))),List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩
    have q : D T E (ofPA (cf zs (.var y))):=hyp (by simp [E])
    have body : D T E (ofPA current):=(under T E).and_intro p q
    have qf := quantifySelfIntro lo k current body
    exact ex0Intro (s:=.var y) (safeNumSelf _ _) (by rwa [substNumSelf])
  · intro q hq
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hq
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ha
    apply graphFreeFresh (sg i) ts (zs i) y fy
    simp [zs,Term.vars]; omega
  · simp [goal,L2.Form.ex0,L2.Form.freeNumVars]

theorem totalZero (m : Nat) : GraphTotal T (compile (PR.zero (n:=m))) := by
  intro ts y fy
  apply ex0Intro (s:=.zero)
  · trivial
  · simp [compile,ofPA,L2.Form.subst0,Term.subst]
    exact eqRefl .zero

theorem totalSucc : GraphTotal T (compile PR.succ) := by
  intro ts y fy
  apply ex0Intro (s:=.succ (ts 0))
  · trivial
  · simp [compile,ofPA,L2.Form.subst0,Term.subst,term_subst_of_not_mem _ _ _ (fy 0)]
    exact eqRefl _

theorem totalProj {m : Nat} (i : Fin m) : GraphTotal T (compile (.proj i)) := by
  intro ts y fy
  apply ex0Intro (s:=ts i)
  · trivial
  · simp [compile,ofPA,L2.Form.subst0,Term.subst,term_subst_of_not_mem _ _ _ (fy i)]
    exact eqRefl _

#print axioms totalComp
end L2Logic.ACA0.Context
