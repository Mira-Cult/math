import GuardedSequent.Semantics.Respect
/-! Guarded translations of the induction schema, extensionality and
arithmetic are valid in all cut-free phase contexts. -/
namespace RichGentzen
open Z3Source
variable {k : Nat} {C D : Br} {s : S} {c : Ctx} {ρ : Env k}

theorem ins_two (ρ : Env k) (s : S) (x y : V k s) :
    ins (ins ρ s 0 x) s 0 y = ins (ins ρ s 0 y) s 1 x := by
  simpa [under] using ins_weave ρ s 0 x s y

theorem ev_succ (ρ : Env k) (x : V k .nat) (a : Fm) :
    ev (ins ρ .nat 0 x) a.substSucc = ev (ins ρ .nat 0 (su x)) a := by
  unfold Fm.substSucc
  rw [ev_subst _ .nat 0 (.num (.succ (.var 0))) rfl]
  simp only [tv,nv,↓reduceDIte,ins_here]
  rw [ins_two, ev_lift]

theorem Stable.ind (h : Stable c ρ ρ C) (hk : 1 < k) (l : c.length = k)
    (g : c.allows .nat = true) {a : Fm} (p : a.wf (c.push .nat) = true) :
    ev ρ (indFormula a) C := by
  unfold indFormula
  simp only [ev]
  rw [ev_subst _ .nat 0 (.num .zero) rfl]
  apply Fact.introArr
  intro D d b
  apply Fact.introArr
  intro R e step u
  apply Fact.introArr
  intro W f n
  have offer := stockOffer ρ hk l g p
  have eW := (d.trans e).trans f
  have H := h.mono eW
  suffices (Good .nat u).conj (ev (ins ρ .nat 0 u) a) |>.sat W by exact this.2
  apply N.recognize n offer
  · intro U j v w eq r
    have m : Rel .nat v w U := ⟨r.1,N.transport r.1 eq,eq⟩
    exact ⟨Rel.right m,(((H.mono j).more m).resp hk p U (List.Subset.refl _)).mp r.2⟩
  · exact ⟨N.zero _, (ev (ins ρ .nat 0 (z k)) a).mono b (e.trans f)⟩
  · intro U j v r
    have y := Fact.applyArrAt (step v) (f.trans j) r.1
    have a' := Fact.applyArr y r.2
    rw [ev_succ] at a'
    exact ⟨N.succ r.1,a'⟩

theorem extensional (ρ : Env k) (s : S) (C : Br) :
    ev ρ (extFormula s) C := by
  have diff : s ≠ SortTy.set s := fun x =>
    Nat.ne_of_lt (Nat.lt_succ_self s.level) (congrArg SortTy.level x)
  simp only [extFormula,Fm.iff,ev,tv_var0]
  intro X
  apply Fact.introArr
  intro D _ _
  intro Y
  apply Fact.introArr
  intro R _ y
  apply Fact.introArr
  intro W e w
  simp only [tv,↓reduceIte,ins_tail,ins_here,ins_ne _ _ _ _ _ (Ne.symm diff)] at w ⊢
  intro u v
  apply Fact.introArr
  intro U f r
  have a := Fact.applyArrAt (w u) f (Rel.left r)
  have b := Fact.applyArrAt (y u v) (e.trans f) r
  exact ⟨Fact.introArr (fun _ j i => Fact.applyArrAt b.1 j (Fact.applyArrAt a.1 j i)),
    Fact.introArr (fun _ j i => Fact.applyArrAt a.2 j (Fact.applyArrAt b.2 j i))⟩

theorem arithmetic (ρ : Env k) (hk : 1 < k) (ax : PAAxiom) (C : Br) :
    ev ρ ax.formula C := by
  have w := lv_nat hk
  cases ax <;> simp only [PAAxiom.formula,Fm.eqN,ev,tv,nv,↓reduceDIte,ins_here,ins_tail]
  · intro x
    apply Fact.introArr
    exact fun _ _ _ _ _ e => HasEq.absurd e.2.2
  · intro x
    apply Fact.introArr
    intro D _ p y
    apply Fact.introArr
    intro R r q
    apply Fact.introArr
    intro U u e
    exact ⟨(N x).mono p (r.trans u),(N y).mono q u,HasEq.inj e.2.2⟩
  · intro x
    apply Fact.introArr
    intro D _ p
    exact ⟨N.add hk p (N.zero _),p,HasEq.here (.addZ (tag_ok x w))⟩
  · intro x
    apply Fact.introArr
    intro D _ p y
    apply Fact.introArr
    intro R r q
    have t := (N x).mono p r
    exact ⟨N.add hk t (N.succ q),N.succ (N.add hk t q),
      HasEq.here (.addS (tag_ok x w) (tag_ok y w))⟩
  · intro x
    apply Fact.introArr
    intro D _ p
    exact ⟨N.mul hk p (N.zero _),N.zero _,HasEq.here (.mulZ (tag_ok x w))⟩
  · intro x
    apply Fact.introArr
    intro D _ p y
    apply Fact.introArr
    intro R r q
    have t := (N x).mono p r
    exact ⟨N.mul hk t (N.succ q),N.add hk (N.mul hk t q) t,
      HasEq.here (.mulS (tag_ok x w) (tag_ok y w))⟩
end RichGentzen
