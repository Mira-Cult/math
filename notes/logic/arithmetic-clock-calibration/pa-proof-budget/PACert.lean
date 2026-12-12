import PABound
/-! The same finite Hilbert proof, retained as data. The budget computation
inspects only this tree and the finite goal. It never searches through P,
through a model of arithmetic, or through an oracle reply stream. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary
open BeeperPA.Ordinal Rank

inductive Cert : Form → Type
  | mp   {p q : Form} : Cert (.imp p q) → Cert p → Cert q
  | gen  (x : Nat) {p : Form} : Cert p → Cert (.all x p)
  | k1   (p q : Form) : Cert (.imp p (.imp q p))
  | k2   (p q r : Form) :
      Cert (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | k3   (p q : Form) :
      Cert (.imp (.imp (.neg q) (.neg p)) (.imp p q))
  | allDist (x : Nat) (p q : Form) :
      Cert (.imp (.all x (.imp p q)) (.imp (.all x p) (.all x q)))
  | allVacuous (x : Nat) (p : Form) (hx : x ∉ p.freeVars) :
      Cert (.imp p (.all x p))
  | allElim (x : Nat) (t : Term) (p : Form) (h : SafeSubst x t p) :
      Cert (.imp (.all x p) (p.subst x t))
  | eqRefl (t : Term) : Cert (.eq t t)
  | eqSubst (x : Nat) (t u : Term) (p : Form)
      (ht : SafeSubst x t p) (hu : SafeSubst x u p) :
      Cert (.imp (.eq t u) (.imp (p.subst x t) (p.subst x u)))
  | pa1 (t : Term) : Cert (.neg (.eq (.succ t) .zero))
  | pa2 (t u : Term) : Cert (.imp (.eq (.succ t) (.succ u)) (.eq t u))
  | pa3 (t : Term) : Cert (.eq (.add t .zero) t)
  | pa4 (t u : Term) : Cert (.eq (.add t (.succ u)) (.succ (.add t u)))
  | pa5 (t : Term) : Cert (.eq (.mul t .zero) .zero)
  | pa6 (t u : Term) : Cert (.eq (.mul t (.succ u)) (.add (.mul t u) t))
  | ltZero (t : Term) : Cert (.neg (.lt t .zero))
  | ltSucc (t u : Term) :
      Cert (.iff (.lt t (.succ u)) (.or (.lt t u) (.eq t u)))
  | ind (x : Nat) (p : Form)
      (h0 : SafeSubst x .zero p) (hs : SafeSubst x (.succ (.var x)) p) :
      Cert (inductionAx x p)

theorem certificate {q : Form} : Nonempty (Cert q) ↔ Derives q := by
  constructor
  · rintro ⟨h⟩
    induction h with
    | mp _ _ i j => exact .mp i j
    | gen x _ i => exact .gen x i
    | k1 => apply Derives.k1
    | k2 => apply Derives.k2
    | k3 => apply Derives.k3
    | allDist => apply Derives.allDist
    | allVacuous => apply Derives.allVacuous <;> assumption
    | allElim => apply Derives.allElim <;> assumption
    | eqRefl => apply Derives.eqRefl
    | eqSubst => apply Derives.eqSubst <;> assumption
    | pa1 => apply Derives.pa1
    | pa2 => apply Derives.pa2
    | pa3 => apply Derives.pa3
    | pa4 => apply Derives.pa4
    | pa5 => apply Derives.pa5
    | pa6 => apply Derives.pa6
    | ltZero => apply Derives.ltZero
    | ltSucc => apply Derives.ltSucc
    | ind => apply Derives.ind <;> assumption
  · intro h
    induction h with
    | mp _ _ i j => obtain ⟨l⟩ := i; obtain ⟨r⟩ := j; exact ⟨.mp l r⟩
    | gen x _ i => obtain ⟨r⟩ := i; exact ⟨.gen x r⟩
    | k1 => apply Nonempty.intro; apply Cert.k1
    | k2 => apply Nonempty.intro; apply Cert.k2
    | k3 => apply Nonempty.intro; apply Cert.k3
    | allDist => apply Nonempty.intro; apply Cert.allDist
    | allVacuous => apply Nonempty.intro; apply Cert.allVacuous <;> assumption
    | allElim => apply Nonempty.intro; apply Cert.allElim <;> assumption
    | eqRefl => apply Nonempty.intro; apply Cert.eqRefl
    | eqSubst => apply Nonempty.intro; apply Cert.eqSubst <;> assumption
    | pa1 => apply Nonempty.intro; apply Cert.pa1
    | pa2 => apply Nonempty.intro; apply Cert.pa2
    | pa3 => apply Nonempty.intro; apply Cert.pa3
    | pa4 => apply Nonempty.intro; apply Cert.pa4
    | pa5 => apply Nonempty.intro; apply Cert.pa5
    | pa6 => apply Nonempty.intro; apply Cert.pa6
    | ltZero => apply Nonempty.intro; apply Cert.ltZero
    | ltSucc => apply Nonempty.intro; apply Cert.ltSucc
    | ind => apply Nonempty.intro; apply Cert.ind <;> assumption

def weight : {q : Form} → Cert q → Nat
  | _, @Cert.mp p q l r => weight l + weight r + cost p + cost q + 4
  | _, .gen _ r => weight r + 1
  | _, .k1 p _ => cost p + 3
  | _, .k2 p q r => cost p + cost q + cost r + 8
  | _, .k3 p q => cost p + cost q + 4
  | _, .allDist _ p q => cost p + cost q + 7
  | _, .allVacuous _ p _ | _, .allElim _ _ p _
  | _, .eqSubst _ _ _ p _ _ | _, .ind _ p _ _ => cost p + 3
  | q, _ => cost q

def Funded (a : Nat) (p : Form) :=
  ∀ (E : Edge) (ρ : Env) (w : List Nat) (Γ : Seq),
    ground ρ p ∈ Γ → Raw E a a 0 w Γ

theorem paidArithmetic (a : PA.Form) (h : PA.SentenceTrue a) :
    Funded (cost (lift a)) (lift a) :=
  fun E ρ w Γ => (arithmetic a ρ E w Γ _).1 (h ρ)

theorem financed {q : Form} (h : Cert q) : Funded (weight h) q := by
  induction h with
  | @mp p q l r left right =>
    rw [weight]
    intro E ρ w Γ z
    apply cutAt ((bound (.imp p q) ρ).more (by simp only [cost]; omega))
    · exact pad ((left E ρ w _ List.mem_cons_self).relax (by omega)) (by omega)
    simp only [ground,G.rev,Bool.not_false,G.flip]
    apply meet List.mem_cons_self
    · exact pad ((right E ρ w _ List.mem_cons_self).relax (by omega)) (by omega)
    · exact clash (bound q ρ) (by simp [z]) (by simp) (by omega)
  | @gen x p r ih =>
    rw [weight]
    intro E ρ w Γ z
    simp only [ground] at z
    exact allAt z fun n =>
      (ih E (ρ.update x n) w _ List.mem_cons_self).relax (Nat.le_succ _)
  | k1 p q =>
    rw [weight]
    intro E ρ w Γ u
    simp only [ground] at u
    apply alt u
    apply alt (List.mem_cons_of_mem _ List.mem_cons_self)
    exact identity (bound p ρ) (by simp) (by simp)
  | k2 p q r =>
    rw [weight]
    intro E ρ w Γ u
    simp only [ground,G.rev,Bool.not_false,G.flip] at u
    apply alt u
    apply alt (List.mem_cons_of_mem _ List.mem_cons_self)
    apply alt (List.mem_cons_of_mem _ List.mem_cons_self)
    apply meet (x:=ground ρ p) (y:=G.pair true (ground ρ q) (ground ρ r).rev) (by simp)
    · exact clash (bound p ρ) (by simp) (by simp) (by omega)
    apply meet List.mem_cons_self
    · apply meet (x:=ground ρ p) (y:=(ground ρ q).rev) (by simp)
      · exact clash (bound p ρ) (by simp) (by simp) (by omega)
      · exact clash (bound q ρ) (by simp) (by simp) (by omega)
    · exact clash (bound r ρ) (by simp) (by simp) (by omega)
  | k3 p q =>
    rw [weight]
    intro E ρ w Γ u
    simp only [ground,G.rev,Bool.not_false,G.flip] at u
    apply alt u
    apply alt (List.mem_cons_of_mem _ List.mem_cons_self)
    apply meet (x:=(ground ρ q).rev) (y:=ground ρ p) (by simp)
    · exact clash (bound q ρ) (by simp) (by simp) (by omega)
    · exact clash (bound p ρ) (by simp) (by simp) (by omega)
  | allDist x p q =>
    rw [weight]
    intro E ρ w Γ u
    simp only [ground,G.rev,Bool.not_false,Bool.not_true,G.flip] at u
    apply alt u
    apply alt (List.mem_cons_of_mem _ List.mem_cons_self)
    apply allAt (List.mem_cons_of_mem _ List.mem_cons_self)
    intro n
    apply someAt (f:=fun i => G.pair true (ground (ρ.update x i) p)
      (ground (ρ.update x i) q).rev) (by simp) n
    apply meet List.mem_cons_self
    · apply someAt (f:=fun i => (ground (ρ.update x i) p).rev) (by simp) n
      exact clash (bound p (ρ.update x n)) (by simp) (by simp) (by omega)
    · exact clash (bound q (ρ.update x n)) (by simp) (by simp) (by omega)
  | allVacuous x p hx =>
    rw [weight]
    intro E ρ w Γ u
    simp only [ground] at u
    apply alt u
    apply allAt (List.mem_cons_of_mem _ List.mem_cons_self)
    intro n
    have e : ground (ρ.update x n) p = ground ρ p := by
      apply agree
      intro i hi
      have v : i ≠ x := by intro h; subst i; contradiction
      simp [Env.update,v]
    rw [e]
    exact identity (bound p ρ) (by simp) (by simp)
  | allElim x t p h =>
    rw [weight]
    intro E ρ w Γ u
    simp only [ground,G.rev,Bool.not_true,opened p x t h] at u
    apply alt u
    apply someAt List.mem_cons_self (t.eval ρ)
    exact identity (bound p (ρ.update x (t.eval ρ))) (by simp) (by simp)
  | eqSubst x t u p v s =>
    rw [weight]
    intro E ρ w Γ z
    simp only [ground,G.rev,Bool.not_true,opened p x t v,opened p x u s] at z
    apply alt z
    by_cases e : t.eval ρ = u.eval ρ
    · apply alt (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [e]
      exact identity (bound p (ρ.update x (u.eval ρ))) (by simp) (by simp)
    · exact Raw.close List.mem_cons_self (by simp [known,e])
  | ind x p u v =>
    rw [weight]
    intro E ρ w Γ z
    exact ((inductionRank E w x p ρ z).relax (by omega)).raise (by omega)
  | eqRefl t => exact paidArithmetic (.eq t t) (fun _ => rfl)
  | pa1 t => exact paidArithmetic (.neg (.eq (.succ t) .zero)) (fun _ => Nat.succ_ne_zero _)
  | pa2 t u => exact paidArithmetic (.imp (.eq (.succ t) (.succ u)) (.eq t u)) (fun _ => Nat.succ.inj)
  | pa3 t => exact paidArithmetic (.eq (.add t .zero) t) (fun _ => rfl)
  | pa4 t u => exact paidArithmetic (.eq (.add t (.succ u)) (.succ (.add t u))) (fun _ => rfl)
  | pa5 t => exact paidArithmetic (.eq (.mul t .zero) .zero) (fun _ => rfl)
  | pa6 t u => exact paidArithmetic (.eq (.mul t (.succ u)) (.add (.mul t u) t)) (fun _ => rfl)
  | ltZero t => exact paidArithmetic (.neg (.lt t .zero)) (fun _ => Nat.not_lt_zero _)
  | ltSucc t u =>
    exact paidArithmetic (.iff (.lt t (.succ u)) (.or (.lt t u) (.eq t u))) (by
      intro ρ
      simp only [PA.Form.iff,PA.Form.and,PA.Form.or,PA.Form.holds,Term.eval]
      omega)

def allowance {e : PA.Form} (p : Cert (TI e)) :=
  weight p + cost (TI e) + cost (lift e) + 7

theorem prepared {E : Edge} {e : PA.Form} {ρ : Env} (p : Cert (TI e))
    (d : Directed E e ρ) (w : List Nat) :
    Raw E (allowance p) (allowance p) 0 w [goal] := by
  unfold allowance
  apply cutAt ((bound (TI e) ρ).more (by omega))
  · exact pad ((financed p E ρ w _ List.mem_cons_self).relax (by omega)) (by omega)
  rw [counter]
  apply meet List.mem_cons_self
  · exact pad (advance d List.mem_cons_self (by simp)) (by omega)
  · exact pad (visited List.mem_cons_self) (by omega)

theorem pricesOf {E : Edge} {e : PA.Form} {ρ : Env} (u : Cert (TI e)) (d : Directed E e ρ) :
    ∃ p : List Nat → E0,
      (∀ w, p w < E0.tau (allowance u+4)) ∧
      (∀ w, Live E w → ∀ i, p (w++[i]) < p w) ∧
      (∀ w, ¬Live E w → p w = 0) := by
  let n := allowance u
  have q (w : List Nat) : Tagged E 0 (tower (n+1) (tag n 0)) w [goal] :=
    clean (initial (prepared u d w))
  have b (w) : Available E w (tower (n+1) (tag n 0)) :=
    ⟨[goal],fun _ u => .inl (List.mem_singleton.mp u),q w⟩
  have k (w) := least (Available E w) ⟨_,b w⟩
  let p (w) := Classical.choose (k w)
  have m (w) : Available E w (p w) ∧ ∀ t, Available E w t → ¬ t < p w :=
    Classical.choose_spec (k w)
  refine ⟨p,?_,?_,?_⟩
  · intro w
    refine atMost ((m w).2 _ (b w)) ?_
    change _ < E0.tau (n+4)
    simpa only [show 3+(n+1)=n+4 by omega] using high (tagCeiling n) (n+1)
  · intro w l i
    obtain ⟨Γ,r,t⟩ := (m w).1
    obtain ⟨u,z,v⟩ := actual t r l i
    exact atMost ((m _).2 u v) z
  · intro w u
    exact (E0.le_iff_lt_or_eq.mp (E0.zero_le (p w))).resolve_left
      ((m w).2 _ (outside u)) |>.symm

theorem boundedOf {E : Edge} {e : PA.Form} {ρ : Env} (u : Cert (TI e)) (d : Directed E e ρ) :
    ∃ f : Nat → E0, (∀ x, f x < E0.tau (allowance u+4)) ∧
      (∀ y x, E y x = true → f y < f x) := by
  obtain ⟨p,t,s,_⟩ := pricesOf u d
  let P (x : Nat) (a : E0) := ∃ v, Live E (v++[x]) ∧ a=p (v++[x])
  have ex (x) := least (P x) ⟨_,[],oneLive E x,rfl⟩
  let f (x) := Classical.choose (ex x)
  have m (x) : P x (f x) ∧ ∀ b, P x b → ¬ b < f x := Classical.choose_spec (ex x)
  refine ⟨f,?_,?_⟩
  · intro x
    obtain ⟨v,_,l⟩ := (m x).1
    exact l.symm ▸ t (v++[x])
  · intro y x r
    obtain ⟨v,u,l⟩ := (m x).1
    rw [l]
    exact atMost ((m y).2 _ ⟨_,snoc u r,rfl⟩) (s _ u y)


end PALogic.Spec.PA.Unary
#print axioms PALogic.Spec.PA.Unary.certificate
#print axioms PALogic.Spec.PA.Unary.allowance
#print axioms PALogic.Spec.PA.Unary.pricesOf
#print axioms PALogic.Spec.PA.Unary.boundedOf
