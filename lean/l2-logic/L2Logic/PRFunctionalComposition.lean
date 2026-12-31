import L2Logic.PRRecFullAccess

/-! Literal uniqueness of primitive and composite PR graph outputs.
Two independently fresh blocks expose the actual component graph
constraints; their equal intermediate values are transported by the
verified object equality rule. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.Spec.TraceEncoding PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def GraphFunctional {m : Nat} (T : L2.Form→Prop) (p : PR m) : Prop :=
  ∀ Γ ts a b,D T Γ (graph p ts a) → D T Γ (graph p ts b) → D T Γ (.eq a b)

theorem alphaEnvEquiv {P Q : L2.Form}
    (h : ∀n,alphaEnv Term.var P n=alphaEnv Term.var Q n) : D T Γ P ↔ D T Γ Q := by
  let used:=P.freeNumVars++boundNums P++Q.freeNumVars++boundNums Q
  let n:=freshVar used
  have f (v : Nat) (h : v∈used) : v<n:=by
    unfold n freshVar
    have :=le_maxVar h
    omega
  have hp : NamesBelow P n:=by
    intro v h; apply f; rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have hq : NamesBelow Q n:=by
    intro v h; apply f; rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have eq : alphaNormalize P n=alphaNormalize Q n := by
    rw [← alphaEnvIdentity P n hp,← alphaEnvIdentity Q n hq]
    exact h n
  exact ⟨alphaTransport hp hq eq,alphaTransport hq hp eq.symm⟩

theorem compFrameEquiv {m k : Nat} (f : PR k) (gs : Fin k→PR m) (ts : Fin m→Term) (out : Term)
    (lo : Nat) (ht : ∀ i,∀ x∈(ts i).vars,x<lo) (ho : ∀ x∈out.vars,x<lo) :
    D T Γ (graph (.comp f gs) ts out) ↔ D T Γ (ofPA (compSyntaxAt lo (compile f) (fun i=>compile (gs i)) ts out)) := by
  apply alphaEnvEquiv
  intro n
  exact alphaCompAt (compileAlpha f) (fun i=>compileAlpha (gs i)) ts ts out out Term.var Term.var n
    (bound ts out) lo (boundArg ts out) ht (boundOut ts out) ho (fun _=>rfl) rfl

theorem quantifyElimFresh {lo m : Nat} {p : PALogic.Spec.PA.Form} {goal : L2.Form}
    (d : D T Γ (ofPA (quantify lo m p)))
    (fg : ∀ x,lo≤x → x<lo+m → x∉goal.freeNumVars)
    (fc : ∀ x,lo≤x → x<lo+m → ∀ q∈Γ,x∉q.freeNumVars)
    (branch : D T (Γ++[ofPA p]) goal) : D T Γ goal := by
  induction m generalizing lo Γ with
  | zero => exact mp (introImp branch) d
  | succ m ih =>
    let q:=ofPA (quantify (lo+1) m p)
    apply ex0Elim d
    · let Δ:=Γ++[q]
      have new : D T Δ q:=hyp (by simp [Δ])
      apply ih (lo:=lo+1) new
      · intro x h1 h2; exact fg x (by omega) (by omega)
      · intro x h1 h2 r hr
        rcases List.mem_append.mp hr with h|h
        · exact fc x (by omega) (by omega) r h
        · have e : r=q:=by simpa using h
          subst r
          intro h
          rw [L2Logic.ofPA_freeNumVars] at h
          have cut:=(quantify_free h).2
          omega
      · exact weaken branch (by
          intro r hr
          rcases List.mem_append.mp hr with e|e
          · exact List.mem_append_left _ (List.mem_append_left _ e)
          · exact List.mem_append_right _ e)
    · exact fc lo (by omega) (by omega)
    · exact fg lo (by omega) (by omega)

theorem conjListElim {ps : List PALogic.Spec.PA.Form} (d : D T Γ (ofPA (conjList ps)))
    (p : PALogic.Spec.PA.Form) (h : p∈ps) : D T Γ (ofPA p) := by
  induction ps with
  | nil=>simp at h
  | cons q qs ih =>
    cases qs with
    | nil=>have e : p=q:=by simpa using h
           subst p; exact d
    | cons r rs =>
      rcases List.mem_cons.mp h with rfl|h
      · exact (under T Γ).mp ((under T Γ).and_left _ _) d
      · exact ih ((under T Γ).mp ((under T Γ).and_right _ _) d) h

theorem graphCompBodyFree {m k : Nat} (f : PR k) (gs : Fin k→PR m)
    (ts : Fin m→Term) (out : Term) (zs : Fin k→Term) {v : Nat}
    (h : v∈(ofPA (.and (conjList (List.ofFn fun i=>compile (gs i) ts (zs i))) (compile f zs out))).freeNumVars) :
    v∈out.vars ∨ (∃ i,v∈(ts i).vars) ∨ (∃ i,v∈(zs i).vars) := by
  rw [L2Logic.ofPA_freeNumVars] at h
  simp only [PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.freeVars,List.mem_append] at h
  rcases h with h|h
  · obtain ⟨p,hp,mem⟩:=freeVars_conjList_subset h
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp
    rcases compile_scope (gs i) ts (zs i) v mem with h|h
    · exact .inr (.inr ⟨i,h⟩)
    · exact .inr (.inl h)
  · rcases compile_scope f zs out v h with h|h
    · exact .inl h
    · exact .inr (.inr h)

theorem functionalComp {m k : Nat} (f : PR k) (gs : Fin k→PR m)
    (hf : GraphFunctional T f) (hg : ∀ i,GraphFunctional T (gs i)) :
    GraphFunctional T (.comp f gs) := by
  intro Γ ts a b d e
  let used:=a.vars++b.vars++(List.ofFn ts).flatMap Term.vars++Γ.flatMap L2.Form.freeNumVars
  let lo:=freshVar used
  let lo':=lo+k
  have low (v : Nat) (h : v∈used) : v<lo:=by
    unfold lo freshVar; have :=le_maxVar h; omega
  have ha : ∀ v∈a.vars,v<lo:=fun v h=>low v (by simp [used,h])
  have hb : ∀ v∈b.vars,v<lo:=fun v h=>low v (by simp [used,h])
  have ht (i : Fin m) : ∀ v∈(ts i).vars,v<lo:=by
    intro v h
    have e : v∈(List.ofFn ts).flatMap Term.vars := List.mem_flatMap.mpr ⟨ts i,(by simp : ts i∈List.ofFn ts),h⟩
    exact low v (by simp [used,e])
  let zs : Fin k→Term:=fun i=>.var (lo+i.val)
  let zs' : Fin k→Term:=fun i=>.var (lo'+i.val)
  let P:=PALogic.Spec.PA.Form.and (conjList (List.ofFn fun i=>compile (gs i) ts (zs i))) (compile f zs a)
  let Q:=PALogic.Spec.PA.Form.and (conjList (List.ofFn fun i=>compile (gs i) ts (zs' i))) (compile f zs' b)
  have dP : D T Γ (ofPA (quantify lo k P)):= (compFrameEquiv f gs ts a lo ht ha).mp d
  have dQ : D T Γ (ofPA (quantify lo' k Q)):=
    (compFrameEquiv f gs ts b lo' (fun i v h=>Nat.lt_of_lt_of_le (ht i v h) (by unfold lo'; omega))
      (fun v h=>Nat.lt_of_lt_of_le (hb v h) (by unfold lo'; omega))).mp e
  have fg (x : Nat) (hx : lo≤x) : x∉(L2.Form.eq a b).freeNumVars := by
    intro h
    simp only [L2.Form.freeNumVars,List.mem_append] at h
    rcases h with h|h
    · exact Nat.not_lt_of_ge hx (ha _ h)
    · exact Nat.not_lt_of_ge hx (hb _ h)
  have fc (x : Nat) (hx : lo≤x) (p : L2.Form) (hp : p∈Γ) : x∉p.freeNumVars := by
    intro h
    have e :=List.mem_flatMap.mpr ⟨p,hp,h⟩
    exact Nat.not_lt_of_ge hx (low x (by simp [used,e]))
  apply quantifyElimFresh dP (fun x hx _=>fg x hx) (fun x hx _=>fc x hx)
  let Δ:=Γ++[ofPA P]
  have dQ' := weaken (Δ:=Δ) dQ (fun f hf=>List.mem_append_left _ hf)
  apply quantifyElimFresh dQ' (fun x hx _=>fg x (Nat.le_trans (by unfold lo'; omega) hx))
  · intro x hx _ p hp
    rcases List.mem_append.mp hp with h|h
    · exact fc x (Nat.le_trans (by unfold lo'; omega) hx) p h
    · have e : p=ofPA P:=by simpa using h
      subst p
      intro mem
      rcases graphCompBodyFree f gs ts a zs mem with h|⟨i,h⟩|⟨i,h⟩
      · have :=ha x h; unfold lo' at hx; omega
      · have :=ht i x h; unfold lo' at hx; omega
      · have e : x=lo+i.val:=by simpa [zs,Term.vars] using h
        have :=i.isLt
        unfold lo' at hx
        omega
  · let Φ:=Δ++[ofPA Q]
    let H:=under T Φ
    have bodyP : D T Φ (ofPA P):=hyp (by simp [Φ,Δ])
    have bodyQ : D T Φ (ofPA Q):=hyp (by simp [Φ])
    have hps : D T Φ (ofPA (conjList (List.ofFn fun i=>compile (gs i) ts (zs i)))):= H.mp (H.and_left _ _) bodyP
    have hqs : D T Φ (ofPA (conjList (List.ofFn fun i=>compile (gs i) ts (zs' i)))):= H.mp (H.and_left _ _) bodyQ
    have eqs (i : Fin k) : D T Φ (.eq (zs' i) (zs i)) :=
      hg i Φ ts (zs' i) (zs i)
        (conjListElim hqs _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
        (conjListElim hps _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    have f1 : D T Φ (graph f zs a):=H.mp (H.and_right _ _) bodyP
    have f2 : D T Φ (graph f zs' b):=H.mp (H.and_right _ _) bodyQ
    exact hf Φ zs a b f1 (graphEqArgs f zs' zs b eqs f2)

theorem functionalZero (m : Nat) : GraphFunctional T (PR.zero (n:=m)) := by
  intro Γ ts a b d e
  exact eqTrans (eqSymm d) e

theorem functionalSucc : GraphFunctional T PR.succ := by
  intro Γ ts a b d e
  exact eqTrans (eqSymm d) e

theorem functionalProj {m : Nat} (i : Fin m) : GraphFunctional T (.proj i) := by
  intro Γ ts a b d e
  exact eqTrans (eqSymm d) e

#print axioms functionalComp
end L2Logic.ACA0.Context
