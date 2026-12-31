import L2Logic.AlphaRename
import L2Logic.StrongInduction

/-! Deterministic numeric alpha-normalization. All numeric binders at a
given nesting depth receive a supplied fresh name; siblings may share
the name. The result is provably equivalent in the original calculus
even when the original formula has repeated/shadowed names. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop}

def alphaNormalize : L2.Form→Nat→L2.Form
  | .eq a b,_=>.eq a b
  | .lt a b,_=>.lt a b
  | .mem a X,_=>.mem a X
  | .imp p q,n=>.imp (alphaNormalize p n) (alphaNormalize q n)
  | .neg p,n=>.neg (alphaNormalize p n)
  | .all1 X p,n=>.all1 X (alphaNormalize p n)
  | .all0 x p,n=>.all0 n ((alphaNormalize p (n+1)).subst0 x (.var n))

theorem termFreeReplace (t : Term) (x y v : Nat) :
    v∈(t.subst x (.var y)).vars ↔
      (v∈t.vars ∧ v≠x) ∨ (x∈t.vars ∧ v=y) := by
  induction t with
  | var z =>
    by_cases e : z=x
    · subst z; simp [Term.subst,Term.vars]
    · simp [Term.subst,Term.vars,e]; omega
  | zero=>simp [Term.subst,Term.vars]
  | succ t ih=>exact ih
  | add t u ih jh =>
    simp only [Term.subst,Term.vars,List.mem_append,ih,jh]
    constructor
    · rintro ((⟨h,hx⟩|⟨h,hy⟩)|(⟨h,hx⟩|⟨h,hy⟩))
      · exact .inl ⟨.inl h,hx⟩
      · exact .inr ⟨.inl h,hy⟩
      · exact .inl ⟨.inr h,hx⟩
      · exact .inr ⟨.inr h,hy⟩
    · rintro (⟨h|h,hx⟩|⟨h|h,hy⟩)
      · exact .inl (.inl ⟨h,hx⟩)
      · exact .inr (.inl ⟨h,hx⟩)
      · exact .inl (.inr ⟨h,hy⟩)
      · exact .inr (.inr ⟨h,hy⟩)
  | mul t u ih jh =>
    simp only [Term.subst,Term.vars,List.mem_append,ih,jh]
    constructor
    · rintro ((⟨h,hx⟩|⟨h,hy⟩)|(⟨h,hx⟩|⟨h,hy⟩))
      · exact .inl ⟨.inl h,hx⟩
      · exact .inr ⟨.inl h,hy⟩
      · exact .inl ⟨.inr h,hx⟩
      · exact .inr ⟨.inr h,hy⟩
    · rintro (⟨h|h,hx⟩|⟨h|h,hy⟩)
      · exact .inl (.inl ⟨h,hx⟩)
      · exact .inr (.inl ⟨h,hx⟩)
      · exact .inl (.inr ⟨h,hy⟩)
      · exact .inr (.inr ⟨h,hy⟩)

theorem replaceMembership {A B C D U V : Prop} :
    ((A∧U)∨(B∧V))∨((C∧U)∨(D∧V)) ↔
      ((A∨C)∧U)∨((B∨D)∧V) := by
  constructor
  · rintro ((⟨h,hu⟩|⟨h,hv⟩)|(⟨h,hu⟩|⟨h,hv⟩))
    · exact .inl ⟨.inl h,hu⟩
    · exact .inr ⟨.inl h,hv⟩
    · exact .inl ⟨.inr h,hu⟩
    · exact .inr ⟨.inr h,hv⟩
  · rintro (⟨h|h,hu⟩|⟨h|h,hv⟩)
    · exact .inl (.inl ⟨h,hu⟩)
    · exact .inr (.inl ⟨h,hu⟩)
    · exact .inl (.inr ⟨h,hv⟩)
    · exact .inr (.inr ⟨h,hv⟩)

theorem freeReplace (p : L2.Form) (x y v : Nat) (fresh : y∉boundNums p) :
    v∈(p.subst0 x (.var y)).freeNumVars ↔
      (v∈p.freeNumVars ∧ v≠x) ∨ (x∈p.freeNumVars ∧ v=y) := by
  induction p with
  | eq a b => simpa only [L2.Form.subst0,L2.Form.freeNumVars,List.mem_append,termFreeReplace] using
      (replaceMembership (A:=v∈a.vars) (B:=x∈a.vars) (C:=v∈b.vars) (D:=x∈b.vars) (U:=v≠x) (V:=v=y))
  | lt a b => simpa only [L2.Form.subst0,L2.Form.freeNumVars,List.mem_append,termFreeReplace] using
      (replaceMembership (A:=v∈a.vars) (B:=x∈a.vars) (C:=v∈b.vars) (D:=x∈b.vars) (U:=v≠x) (V:=v=y))
  | mem a X=>exact termFreeReplace _ _ _ _
  | imp p q ih jh =>
    simp only [boundNums,List.mem_append,not_or] at fresh
    rw [L2.Form.subst0,L2.Form.freeNumVars,List.mem_append,ih fresh.1,jh fresh.2]
    simp only [L2.Form.freeNumVars,List.mem_append]
    exact replaceMembership
  | neg p ih=>exact ih fresh
  | all1 X p ih=>exact ih fresh
  | all0 z p ih =>
    simp only [boundNums,List.mem_cons,not_or] at fresh
    by_cases e : z=x
    · subst z
      simp [L2.Form.subst0,L2.Form.freeNumVars]
    · simp only [L2.Form.subst0,ite_eq_right e,L2.Form.freeNumVars,List.mem_filter,bne_iff_ne,ih fresh.2]
      constructor
      · rintro ⟨(⟨h,hx⟩|⟨h,hy⟩),hz⟩
        · exact .inl ⟨⟨h,hz⟩,hx⟩
        · exact .inr ⟨⟨h,Ne.symm e⟩,hy⟩
      · rintro (⟨⟨h,hz⟩,hx⟩|⟨⟨h,_⟩,hy⟩)
        · exact ⟨.inl ⟨h,hx⟩,hz⟩
        · exact ⟨.inr ⟨h,hy⟩,hy ▸ fresh.1⟩

theorem freeAlpha (p : L2.Form) (x y v : Nat) (_xy : x≠y)
    (fy : y∉p.freeNumVars) (by' : y∉boundNums p) :
    v∈(L2.Form.all0 y (p.subst0 x (.var y))).freeNumVars ↔
      v∈(L2.Form.all0 x p).freeNumVars := by
  simp only [L2.Form.freeNumVars,List.mem_filter,bne_iff_ne,freeReplace _ _ _ _ by']
  constructor
  · rintro ⟨⟨h,hx⟩|⟨_,hy⟩,hn⟩
    · exact ⟨h,hx⟩
    · exact False.elim (hn hy)
  · rintro ⟨h,hx⟩
    refine ⟨.inl ⟨h,hx⟩,?_⟩
    intro e; exact fy (e ▸ h)

theorem allCongr (x : Nat) {p q : L2.Form} (d : D T [] (.imp p q)) :
    D T [] (.imp (.all0 x p) (.all0 x q)) := by
  apply introImp
  apply gen0 (mp (weaken d (by simp)) (all0Self (hyp (by simp) : D T [.all0 x p] (.all0 x p))))
  intro f hf
  have e : f=.all0 x p:=by simpa using hf
  subst f
  simp [L2.Form.freeNumVars]

theorem allSetCongr (X : Nat) {p q : L2.Form} (d : D T [] (.imp p q)) :
    D T [] (.imp (.all1 X p) (.all1 X q)) := by
  apply introImp
  apply gen1 (mp (weaken d (by simp)) (all1Self (hyp (by simp) : D T [.all1 X p] (.all1 X p))))
  intro f hf
  have e : f=.all1 X p:=by simpa using hf
  subst f
  simp [L2.Form.freeSetVars]

theorem impCongr {p q r s : L2.Form} (d : D T [] (.imp r p)) (e : D T [] (.imp q s)) :
    D T [] (.imp (.imp p q) (.imp r s)) := by
  apply introImp
  apply introImp
  exact mp (weaken e (by simp)) (mp (hyp (by simp)) (mp (weaken d (by simp)) (hyp (by simp))))

theorem alphaBound (p : L2.Form) (n : Nat) : ∀ x∈boundNums (alphaNormalize p n),n≤x := by
  induction p generalizing n with
  | eq a b=>simp [alphaNormalize,boundNums]
  | lt a b=>simp [alphaNormalize,boundNums]
  | mem a X=>simp [alphaNormalize,boundNums]
  | imp p q ih jh =>
    simp only [alphaNormalize,boundNums,List.mem_append]
    intro x h; exact h.elim (ih n x) (jh n x)
  | neg p ih=>exact ih n
  | all1 X p ih=>exact ih n
  | all0 x p ih =>
    simp only [alphaNormalize,boundNums,boundNums_subst,List.mem_cons]
    intro z h
    rcases h with rfl|h
    · exact Nat.le_refl _
    · have :=ih (n+1) _ h
      omega

def NamesBelow (p : L2.Form) (n : Nat) : Prop :=
  ∀ x∈p.freeNumVars++boundNums p,x<n

theorem alphaSpec (p : L2.Form) (n : Nat) (fresh : NamesBelow p n) :
    (∀ x,x∈(alphaNormalize p n).freeNumVars ↔ x∈p.freeNumVars) ∧
      D T [] (.imp p (alphaNormalize p n)) ∧ D T [] (.imp (alphaNormalize p n) p) := by
  induction p generalizing n with
  | eq a b =>
    exact ⟨fun _=>Iff.rfl,(under T []).imp_id _,(under T []).imp_id _⟩
  | lt a b =>
    exact ⟨fun _=>Iff.rfl,(under T []).imp_id _,(under T []).imp_id _⟩
  | mem a X =>
    exact ⟨fun _=>Iff.rfl,(under T []).imp_id _,(under T []).imp_id _⟩
  | imp p q ih jh =>
    have hp : NamesBelow p n := by
      intro x h; apply fresh; simpa [L2.Form.freeNumVars,boundNums,List.mem_append] using
        (show x∈p.freeNumVars∨x∈q.freeNumVars∨x∈boundNums p∨x∈boundNums q by
          rcases List.mem_append.mp h with h|h
          · exact .inl h
          · exact .inr (.inr (.inl h)))
    have hq : NamesBelow q n := by
      intro x h; apply fresh; simp only [L2.Form.freeNumVars,boundNums,List.mem_append]
      rcases List.mem_append.mp h with h|h
      · exact .inl (.inr h)
      · exact .inr (.inr h)
    obtain ⟨hpf,hpl,hpr⟩:=ih n hp
    obtain ⟨hqf,hql,hqr⟩:=jh n hq
    exact ⟨by simp [alphaNormalize,L2.Form.freeNumVars,hpf,hqf],impCongr hpr hql,impCongr hpl hqr⟩
  | neg p ih =>
    obtain ⟨hf,hl,hr⟩:=ih n fresh
    exact ⟨hf,(under T []).contrapos hr,(under T []).contrapos hl⟩
  | all1 X p ih =>
    obtain ⟨hf,hl,hr⟩:=ih n fresh
    exact ⟨hf,allSetCongr X hl,allSetCongr X hr⟩
  | all0 x p ih =>
    have hx : x<n:=fresh x (by simp [boundNums])
    have hp : NamesBelow p n := by
      intro v hv
      by_cases e : v=x
      · simpa [e] using hx
      · apply fresh
        rcases List.mem_append.mp hv with h|h
        · simp [L2.Form.freeNumVars,h,e]
        · simp [boundNums,h]
    obtain ⟨hf,hl,hr⟩:=ih (n+1) (fun v h=>Nat.lt_succ_of_lt (hp v h))
    let q:=alphaNormalize p (n+1)
    let r:=q.subst0 x (.var n)
    have xq : x∉boundNums q:=by
      intro h; have :=alphaBound p (n+1) x h; omega
    have nq : n∉boundNums q:=by
      intro h; have :=alphaBound p (n+1) n h; omega
    have nf : n∉q.freeNumVars:=by
      intro h; have :=hp n (List.mem_append_left _ ((hf n).mp h)); omega
    have e : r.subst0 n (.var x)=q := formBack q x n (Nat.ne_of_lt hx) nf xq nq
    have forward : D T [] (.imp (.all0 x q) (.all0 n r)) := by
      apply introImp
      exact all0Rename nf nq (hyp (by simp))
    have backward : D T [] (.imp (.all0 n r) (.all0 x q)) := by
      apply introImp
      have xr : x∉r.freeNumVars:=formVarRemoved _ _ _ (Nat.ne_of_lt hx)
      have xb : x∉boundNums r:=by rwa [boundNums_subst]
      have d := all0Rename xr xb (hyp (by simp) : D T [.all0 n r] (.all0 n r))
      rwa [e] at d
    refine ⟨?_,(under T []).imp_syl (allCongr x hl) forward,
      (under T []).imp_syl backward (allCongr x hr)⟩
    intro v
    change v∈(L2.Form.all0 n r).freeNumVars↔v∈(L2.Form.all0 x p).freeNumVars
    rw [freeAlpha q x n v (Nat.ne_of_lt hx) nf nq]
    simp [L2.Form.freeNumVars,q,hf]

#print axioms alphaSpec
end L2Logic.ACA0.Context
