import ParameterFreeReaders.BuchholzIDSubstitution

namespace ParameterFreeReaders.Buchholz.ID

theorem NTerm.free_add (t : NTerm) (n : Nat) : (t.add n).free=t.free := by
  cases t <;> cases n <;> rfl

theorem NTerm.free_rename (t : NTerm) (f : Nat → Nat) :
    (t.rename f).free=t.free.map f := by cases t <;> rfl

theorem NTerm.subst_congr (t : NTerm) (f g : Nat → NTerm)
    (h : ∀ n∈t.free,f n=g n) : t.subst f=t.subst g := by
  cases t with
  | var n => exact h n (by simp [NTerm.free])
  | shifted n k =>
    change (f n).add (k+1)=(g n).add (k+1)
    rw [h n (by simp [NTerm.free])]
  | num n => rfl

theorem NTerm.free_subst (t : NTerm) (f : Nat → NTerm) {v : Nat}
    (h : v∈(t.subst f).free) : ∃ n∈t.free,v∈(f n).free := by
  cases t with
  | var n => exact ⟨n,by simp [NTerm.free],h⟩
  | shifted n k => exact ⟨n,by simp [NTerm.free],by simpa [NTerm.subst,free_add] using h⟩
  | num n => cases h

theorem mem_bindFree {xs : List Nat} {n : Nat} : n∈bindFree xs ↔ n+1∈xs := by
  simp [bindFree,List.mem_filterMap]
  constructor
  · intro ⟨k,hk,he⟩
    cases k with
    | zero => cases he
    | succ k =>
      have h : k=n := Option.some.inj he
      subst k
      exact hk
  · intro h
    exact ⟨n+1,h,rfl⟩

theorem Formula.subst_congr (p : Formula) (f g : Nat → NTerm)
    (h : ∀ n∈p.free,f n=g n) : p.subst f=p.subst g := by
  induction p generalizing f g with
  | arith sym args positive =>
    simp only [Formula.subst,Formula.arith.injEq,true_and,and_true]
    apply List.map_congr_left
    intro t ht
    exact NTerm.subst_congr t f g (fun n hn=>h n (List.mem_flatMap.mpr ⟨t,ht,hn⟩))
  | row i t positive =>
    exact congrArg (fun t=>Formula.row i t positive) (NTerm.subst_congr t f g h)
  | conj a b ia ib | disj a b ia ib =>
    have ha := ia f g (fun n hn=>h n (List.mem_append.mpr (Or.inl hn)))
    have hb := ib f g (fun n hn=>h n (List.mem_append.mpr (Or.inr hn)))
    simp [Formula.subst,ha,hb]
  | all a ia | ex a ia =>
    have hh : ∀ n∈a.free,subLift f n=subLift g n := by
      intro n hn
      cases n with
      | zero => rfl
      | succ n => simp only [subLift]; rw [h n (mem_bindFree.mpr hn)]
    simp [Formula.subst,ia _ _ hh]

theorem Formula.free_subst (p : Formula) (f : Nat → NTerm) {v : Nat}
    (h : v∈(p.subst f).free) : ∃ n∈p.free,v∈(f n).free := by
  induction p generalizing f v with
  | arith sym args positive =>
    obtain ⟨t,ht,hv⟩ := List.mem_flatMap.mp h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    obtain ⟨n,hn,hv⟩ := NTerm.free_subst r f hv
    exact ⟨n,List.mem_flatMap.mpr ⟨r,hr,hn⟩,hv⟩
  | row i t positive => exact NTerm.free_subst t f h
  | conj a b ia ib | disj a b ia ib =>
    rcases List.mem_append.mp h with ha|hb
    · obtain ⟨n,hn,hu⟩ := ia f ha
      exact ⟨n,List.mem_append.mpr (Or.inl hn),hu⟩
    · obtain ⟨n,hn,hu⟩ := ib f hb
      exact ⟨n,List.mem_append.mpr (Or.inr hn),hu⟩
  | all a ia | ex a ia =>
    have h' : v+1∈(a.subst (subLift f)).free := mem_bindFree.mp h
    obtain ⟨n,hn,hv⟩ := ia (subLift f) h'
    cases n with
    | zero =>
      change v+1∈[0] at hv
      simp at hv
    | succ n =>
      change v+1∈((f n).rename Nat.succ).free at hv
      rw [NTerm.free_rename] at hv
      obtain ⟨w,hw,he⟩ := List.mem_map.mp hv
      have e : w=v := by omega
      subst w
      exact ⟨n,mem_bindFree.mpr hn,hw⟩

theorem Formula.noFreeZero_lift (p : Formula) (f : Nat → NTerm) (h : 0∉p.free) :
    0∉(p.subst (subLift f)).free := by
  intro h'
  obtain ⟨n,hn,hm⟩ := p.free_subst (subLift f) h'
  cases n with
  | zero => exact h hn
  | succ n =>
    change 0∈((f n).rename Nat.succ).free at hm
    rw [NTerm.free_rename] at hm
    obtain ⟨w,_,hw⟩ := List.mem_map.mp hm
    omega

theorem Formula.closed_subst (p : Formula) (f : Nat → NTerm) (h : p.free=[]) :
    p.subst f=p := by
  calc
    p.subst f=p.subst NTerm.var := by
      apply p.subst_congr
      intro n hn; rw [h] at hn; cases hn
    _=p := p.subst_var

theorem Formula.dropSubst (p : Formula) (f : Nat → NTerm) (h : 0∉p.free) :
    (p.subst (subLift f)).rename dropRen=(p.rename dropRen).subst f := by
  rw [Formula.subst_rename,Formula.rename_subst]
  apply p.subst_congr
  intro n hn
  cases n with
  | zero => exact False.elim (h hn)
  | succ n =>
    change ((f n).rename Nat.succ).rename dropRen=f n
    rw [NTerm.rename_comp]
    have he : dropRen ∘ Nat.succ=id := by funext v; rfl
    rw [he,NTerm.rename_id]

theorem Formula.shiftParamsSubst (p : Formula) (f : Nat → NTerm) :
    p.shiftParams.subst (subLift (subLift f))=(p.subst (subLift f)).shiftParams := by
  rw [Formula.shiftParams,Formula.shiftParams,Formula.rename_subst,Formula.subst_rename]
  congr 1
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    change ((f n).rename Nat.succ).rename Nat.succ=
      ((f n).rename Nat.succ).rename (renLift Nat.succ)
    rw [NTerm.rename_comp,NTerm.rename_comp]
    rfl

theorem Formula.replaceSubst (p F : Formula) (i : Nat) (f : Nat → NTerm) :
    (p.replace i F).subst f=(p.subst f).replace i (F.subst (subLift f)) := by
  induction p generalizing F f with
  | arith => rfl
  | row j t pos =>
    by_cases h : j=i
    · subst j; cases pos <;> simp [Formula.replace,Formula.subst,Formula.at_subst,Formula.neg_subst]
    · simp [Formula.replace,Formula.subst,h]
  | conj a b ia ib | disj a b ia ib => simp [Formula.replace,Formula.subst,ia,ib]
  | all a ia | ex a ia =>
    simp only [Formula.replace,Formula.subst,ia]
    have he := Formula.shiftParamsSubst F f
    unfold Formula.shiftParams at he
    rw [he]

/-- The ordinary ID bank has unary defining operators with no hidden
free parameters. A source with parameters can add them as explicit
numerical variables before translating to this presentation. -/
def Bank.scoped (B : Bank) : Prop :=
  ∀ (i : Nat) (A : Formula),B.operators[i]?=some A → ∀ n∈A.free,n=0

theorem Formula.unarySubst (A : Formula) (f : Nat → NTerm)
    (h : ∀ n∈A.free,n=0) : A.subst (subLift f)=A := by
  calc
    A.subst (subLift f)=A.subst NTerm.var := by
      apply A.subst_congr
      intro n hn; have he := h n hn; subst n; rfl
    _=A := A.subst_var

theorem Bank.operatorUnary (B : Bank) (hB : B.scoped) (i : Nat) :
    ∀ n∈(B.operator i).free,n=0 := by
  cases h : B.operators[i]? with
  | none => simp [Bank.operator,h,Formula.free]
  | some A => simpa [Bank.operator,h] using hB i A h

theorem Bank.operatorAtSubst (B : Bank) (hB : B.scoped) (i : Nat)
    (t : NTerm) (f : Nat → NTerm) :
    ((B.operator i).at t).subst f=(B.operator i).at (t.subst f) := by
  rw [Formula.at_subst,Formula.unarySubst _ _ (B.operatorUnary hB i)]

theorem Bank.closureFailureSubst (B : Bank) (hB : B.scoped) (i : Nat)
    (F : Formula) (f : Nat → NTerm) :
    (B.closureFailure i F).subst f=B.closureFailure i (F.subst (subLift f)) := by
  simp only [Bank.closureFailure,Formula.subst,Formula.neg_subst,Formula.replaceSubst,
    Formula.shiftParamsSubst]
  rw [Formula.unarySubst _ _ (B.operatorUnary hB i)]

theorem Formula.inductionFailureSubst (F : Formula) (f : Nat → NTerm) :
    F.inductionFailure.subst f=(F.subst (subLift f)).inductionFailure := by
  simp only [Formula.inductionFailure,Formula.subst,Formula.neg_subst,Formula.at_subst,
    Formula.shiftParamsSubst]
  rfl

theorem Formula.free_rename (p : Formula) (f : Nat → Nat) {v : Nat}
    (hv : v∈(p.rename f).free) : ∃ n∈p.free,f n=v := by
  rw [Formula.rename_as_subst] at hv
  obtain ⟨n,hn,h⟩ := p.free_subst (NTerm.var ∘ f) hv
  exact ⟨n,hn,by simpa [NTerm.free,Function.comp_def,eq_comm] using h⟩

theorem Formula.shiftedBinderFresh (p : Formula) : 0∉(Formula.ex p.shiftParams).free := by
  intro h
  have h' : 1∈p.shiftParams.free := mem_bindFree.mp h
  obtain ⟨n,_,he⟩ := p.free_rename (renLift Nat.succ) h'
  cases n with
  | zero => cases he
  | succ n => simp [renLift] at he

theorem liftFreeDown (f : Nat → NTerm) (xs : List Nat) (v : Nat)
    (h : ∃ n∈xs,v+1∈(subLift f n).free) :
    ∃ n∈bindFree xs,v∈(f n).free := by
  obtain ⟨n,hn,hv⟩ := h
  cases n with
  | zero => change v+1∈[0] at hv; simp at hv
  | succ n =>
    change v+1∈((f n).rename Nat.succ).free at hv
    rw [NTerm.free_rename] at hv
    obtain ⟨w,hw,he⟩ := List.mem_map.mp hv
    have he' : w=v := by omega
    subst w
    exact ⟨n,mem_bindFree.mpr hn,hw⟩

theorem Proof.freeSubst (h : Proof) (f : Nat → NTerm) {v : Nat}
    (hv : v∈(h.subst f).free) : ∃ n∈h.free,v∈(f n).free := by
  induction h generalizing f v with
  | ax Γ =>
    obtain ⟨p,hp,hu⟩ := List.mem_flatMap.mp hv
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    obtain ⟨n,hn,hu⟩ := r.free_subst f hu
    exact ⟨n,List.mem_flatMap.mpr ⟨r,hr,hn⟩,hu⟩
  | conj A C x y ix iy =>
    simp only [Proof.subst,Proof.free,List.mem_append] at hv ⊢
    rcases hv with ((h|h)|h)|h
    · obtain ⟨n,hn,hu⟩ := A.free_subst f h; exact ⟨n,Or.inl (Or.inl (Or.inl hn)),hu⟩
    · obtain ⟨n,hn,hu⟩ := C.free_subst f h; exact ⟨n,Or.inl (Or.inl (Or.inr hn)),hu⟩
    · obtain ⟨n,hn,hu⟩ := ix f h; exact ⟨n,Or.inl (Or.inr hn),hu⟩
    · obtain ⟨n,hn,hu⟩ := iy f h; exact ⟨n,Or.inr hn,hu⟩
  | disj A C r h ih =>
    simp only [Proof.subst,Proof.free,List.mem_append] at hv ⊢
    rcases hv with (h|h)|h
    · obtain ⟨n,hn,hu⟩ := A.free_subst f h; exact ⟨n,Or.inl (Or.inl hn),hu⟩
    · obtain ⟨n,hn,hu⟩ := C.free_subst f h; exact ⟨n,Or.inl (Or.inr hn),hu⟩
    · obtain ⟨n,hn,hu⟩ := ih f h; exact ⟨n,Or.inr hn,hu⟩
  | all A h ih =>
    change v∈bindFree ((A.subst (subLift f)).free++(h.subst (subLift f)).free) at hv
    apply liftFreeDown
    rcases List.mem_append.mp (mem_bindFree.mp hv) with h|h
    · obtain ⟨n,hn,hu⟩ := A.free_subst (subLift f) h
      exact ⟨n,List.mem_append.mpr (Or.inl hn),hu⟩
    · obtain ⟨n,hn,hu⟩ := ih (subLift f) h
      exact ⟨n,List.mem_append.mpr (Or.inr hn),hu⟩
  | ex A t h ih =>
    simp only [Proof.subst,Proof.free,List.mem_append] at hv ⊢
    rcases hv with (h|h)|h
    · obtain ⟨n,hn,hu⟩ := liftFreeDown f A.free v (A.free_subst _ (mem_bindFree.mp h))
      exact ⟨n,Or.inl (Or.inl hn),hu⟩
    · obtain ⟨n,hn,hu⟩ := t.free_subst f h; exact ⟨n,Or.inl (Or.inr hn),hu⟩
    · obtain ⟨n,hn,hu⟩ := ih f h; exact ⟨n,Or.inr hn,hu⟩
  | closure i t h ih =>
    simp only [Proof.subst,Proof.free,List.mem_append] at hv ⊢
    rcases hv with h|h
    · obtain ⟨n,hn,hu⟩ := t.free_subst f h; exact ⟨n,Or.inl hn,hu⟩
    · obtain ⟨n,hn,hu⟩ := ih f h; exact ⟨n,Or.inr hn,hu⟩
  | ind F t | least i F t =>
    simp only [Proof.subst,Proof.free,List.mem_append] at hv ⊢
    rcases hv with h|h
    · obtain ⟨n,hn,hu⟩ := liftFreeDown f F.free v (F.free_subst _ (mem_bindFree.mp h))
      exact ⟨n,Or.inl hn,hu⟩
    · obtain ⟨n,hn,hu⟩ := t.free_subst f h; exact ⟨n,Or.inr hn,hu⟩
  | J C n h ih =>
    simp only [Proof.subst,Proof.free,List.mem_append] at hv ⊢
    rcases hv with h|h
    · obtain ⟨n,hn,hu⟩ := C.free_subst f h; exact ⟨n,Or.inl hn,hu⟩
    · obtain ⟨n,hn,hu⟩ := ih f h; exact ⟨n,Or.inr hn,hu⟩
  | R C x y ix iy =>
    simp only [Proof.subst,Proof.free,List.mem_append] at hv ⊢
    rcases hv with (h|h)|h
    · obtain ⟨n,hn,hu⟩ := C.free_subst f h; exact ⟨n,Or.inl (Or.inl hn),hu⟩
    · obtain ⟨n,hn,hu⟩ := ix f h; exact ⟨n,Or.inl (Or.inr hn),hu⟩
    · obtain ⟨n,hn,hu⟩ := iy f h; exact ⟨n,Or.inr hn,hu⟩
  | S i F Pi h ih =>
    simp only [Proof.subst,Proof.free,List.mem_append] at hv ⊢
    rcases hv with (h|h)|h
    · obtain ⟨n,hn,hu⟩ := liftFreeDown f F.free v (F.free_subst _ (mem_bindFree.mp h))
      exact ⟨n,Or.inl (Or.inl hn),hu⟩
    · obtain ⟨p,hp,hu⟩ := List.mem_flatMap.mp h
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
      obtain ⟨n,hn,hu⟩ := r.free_subst f hu
      exact ⟨n,Or.inl (Or.inr (List.mem_flatMap.mpr ⟨r,hr,hn⟩)),hu⟩
    · obtain ⟨n,hn,hu⟩ := ih f h; exact ⟨n,Or.inr hn,hu⟩
  | E h ih | D i h ih => exact ih f hv

theorem Proof.closedNumeral {h : Proof} (hscope : ∀ n∈h.free,n=0) (n : Nat) :
    (h.subst (argSub (.num n))).closed := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  obtain ⟨k,hk,hw⟩ := Proof.freeSubst h _ hv
  have he := hscope k hk
  subst k
  cases hw

#print axioms Proof.freeSubst
#print axioms Proof.closedNumeral
#print axioms Formula.replaceSubst
#print axioms Formula.dropSubst
#print axioms Bank.closureFailureSubst

end ParameterFreeReaders.Buchholz.ID
