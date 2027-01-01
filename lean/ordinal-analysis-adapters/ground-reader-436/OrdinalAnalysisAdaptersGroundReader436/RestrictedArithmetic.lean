import OrdinalAnalysisAdaptersGroundReader436.TupleProofs

/-!
# Arithmetic equations for the restricted checker

Search terms · RCA₀ | semiring | division algorithm | Gödel beta |
Σ₁ predecessor | induction over terms | cancellation

The calculation follows L2Logic.ArithmeticRing and ArithmeticDistributive.
All inductions on equations use quantifier-free predicates. For the number
cases lemma the existential moves outside the disjunction to meet the
restricted syntactic guard.
-/
set_option autoImplicit false
namespace L2Logic.RCA0.Context
open L2Logic.L2 LogicCommon.Hilbert PALogic.PAControls
open PALogic.Spec.PA (Term)
variable {Γ : List Form}

private theorem congrAt {a b : Term} (h : D Γ (.eq a b))
    (f : Term → Term) (x : Nat) (fresh : x ∉ (f a).vars)
    (sub : ∀ t, (f (.var x)).subst x t = f t) : D Γ (.eq (f a) (f b)) := by
  let p := Form.eq (f a) (f (.var x))
  have d : D Γ (.imp (.eq a b) (.imp (p.subst0 x a) (p.subst0 x b))) :=
    lift (.ax (.eqSubst x a b p) ⟨trivial,trivial⟩ trivial)
  have e : D Γ (.imp (.eq (f a) (f a)) (.eq (f a) (f b))) := by
    simpa [p,Form.subst0,term_subst_of_not_mem (f a) x _ fresh,sub] using mp d h
  exact mp e (eqRefl _)

theorem congrAddLeft {a b : Term} (c : Term) (h : D Γ (.eq a b)) :
    D Γ (.eq (.add a c) (.add b c)) := by
  let x := freshVar (Term.add a c).vars
  have hx : x ∉ (Term.add a c).vars := freshVar_not_mem _
  apply congrAt h (fun t => Term.add t c) x hx
  have hc : x ∉ c.vars := fun e => hx (List.mem_append_right _ e)
  intro t
  simp [Term.subst,term_subst_of_not_mem c x t hc]

theorem congrAddRight (a : Term) {b c : Term} (h : D Γ (.eq b c)) :
    D Γ (.eq (.add a b) (.add a c)) := by
  let x := freshVar (Term.add a b).vars
  have hx : x ∉ (Term.add a b).vars := freshVar_not_mem _
  apply congrAt h (fun t => Term.add a t) x hx
  have ha : x ∉ a.vars := fun e => hx (List.mem_append_left _ e)
  intro t
  simp [Term.subst,term_subst_of_not_mem a x t ha]

theorem congrAdd {a b c d : Term} (h : D Γ (.eq a b)) (k : D Γ (.eq c d)) :
    D Γ (.eq (.add a c) (.add b d)) :=
  eqTrans (congrAddLeft c h) (congrAddRight b k)

theorem congrMulLeft {a b : Term} (c : Term) (h : D Γ (.eq a b)) :
    D Γ (.eq (.mul a c) (.mul b c)) := by
  let x := freshVar (Term.mul a c).vars
  have hx : x ∉ (Term.mul a c).vars := freshVar_not_mem _
  apply congrAt h (fun t => Term.mul t c) x hx
  have hc : x ∉ c.vars := fun e => hx (List.mem_append_right _ e)
  intro t
  simp [Term.subst,term_subst_of_not_mem c x t hc]

theorem congrMulRight (a : Term) {b c : Term} (h : D Γ (.eq b c)) :
    D Γ (.eq (.mul a b) (.mul a c)) := by
  let x := freshVar (Term.mul a b).vars
  have hx : x ∉ (Term.mul a b).vars := freshVar_not_mem _
  apply congrAt h (fun t => Term.mul a t) x hx
  have ha : x ∉ a.vars := fun e => hx (List.mem_append_left _ e)
  intro t
  simp [Term.subst,term_subst_of_not_mem a x t ha]

theorem congrMul {a b c d : Term} (h : D Γ (.eq a b)) (k : D Γ (.eq c d)) :
    D Γ (.eq (.mul a c) (.mul b d)) :=
  eqTrans (congrMulLeft c h) (congrMulRight b k)

private theorem inductionAt (P : Term → Form) (x : Nat) (u : Term)
    (guard : SigmaOne (P (.var x)))
    (safe : ∀ w, SafeSubst0 x w (P (.var x)))
    (sub : ∀ w, (P (.var x)).subst0 x w = P w)
    (base : D [] (P .zero))
    (step : ∀ w, D [P w] (P w) → D [P w] (P (.succ w))) :
    Derives false (P u) := by
  have d : D [] (.all0 x (P (.var x))) :=
    ind guard (safe _) (safe _) (by rwa [sub])
      (by rw [sub]; exact step _ (hyp (by simp))) (by simp)
  have f := all0Elim d u (safe u)
  rw [sub] at f
  exact f

private theorem addZ (a : Term) : D Γ (.eq (.add a .zero) a) :=
  lift (.ax (.pa3 a) trivial trivial)

private theorem addS (a b : Term) : D Γ (.eq (.add a (.succ b)) (.succ (.add a b))) :=
  lift (.ax (.pa4 a b) trivial trivial)

private theorem mulZ (a : Term) : D Γ (.eq (.mul a .zero) .zero) :=
  lift (.ax (.pa5 a) trivial trivial)

private theorem mulS (a b : Term) : D Γ (.eq (.mul a (.succ b)) (.add (.mul a b) a)) :=
  lift (.ax (.pa6 a b) trivial trivial)

theorem zero_add (t : Term) : Derives false (.eq (.add .zero t) t) := by
  apply inductionAt (fun v => .eq (.add .zero v) v) 0 t trivial (fun _ => trivial) (fun _ => rfl)
  · exact addZ _
  · intro v h
    exact eqTrans (addS _ _) (congrSucc h)

theorem zero_mul (t : Term) : Derives false (.eq (.mul .zero t) .zero) := by
  apply inductionAt (fun v => .eq (.mul .zero v) .zero) 0 t trivial (fun _ => trivial) (fun _ => rfl)
  · exact mulZ _
  · intro v h
    exact eqTrans (eqTrans (mulS _ _) (addZ _)) h

theorem succ_add (t u : Term) :
    Derives false (.eq (.add (.succ t) u) (.succ (.add t u))) := by
  let x := freshVar t.vars
  have hx : x ∉ t.vars := freshVar_not_mem _
  apply inductionAt (fun v => .eq (.add (.succ t) v) (.succ (.add t v))) x u trivial (fun _ => trivial)
  · intro v
    simp [Form.subst0,Term.subst,term_subst_of_not_mem t x v hx]
  · exact eqTrans (addZ _) (congrSucc (eqSymm (addZ _)))
  · intro v h
    exact eqTrans (addS _ _) (congrSucc (eqTrans h (eqSymm (addS _ _))))

theorem ltAddSucc (a b : Term) : Derives false (.lt a (.succ (.add a b))) := by
  let x := freshVar a.vars
  have hx : x ∉ a.vars := freshVar_not_mem _
  apply inductionAt (fun v => .lt a (.succ (.add a v))) x b trivial (fun _ => trivial)
  · intro v
    simp [Form.subst0,Term.subst,term_subst_of_not_mem a x v hx]
  · exact ltSuccFromEq (eqSymm (addZ _))
  · intro v h
    exact mp (ltRwRight a (congrSucc (eqSymm (addS _ _)))) (ltSuccRight h)

/-- The induction formula is ∃ z, x = 0 ∨ x = S z. The unrestricted
form x = 0 ∨ ∃ z, x = S z is recovered only after induction. -/
theorem natCases (a : Term) (z : Nat) (hz : z∉a.vars) :
    Derives false (.or (.eq a .zero) (.ex0 z (.eq a (.succ (.var z))))) := by
  let x := freshVar (z :: a.vars)
  have xz : x ≠ z := fun e => freshVar_not_mem (z :: a.vars) (by simp [x,e])
  let Q (v : Term) := Form.or (.eq v .zero) (.eq v (.succ (.var z)))
  let P (v : Term) := Form.ex0 z (Q v)
  have sub (t : Term) : (P (.var x)).subst0 x t = P t := by
    simp [P,Q,Form.or,Form.ex0,Form.subst0,Term.subst,Ne.symm xz]
  have base : D [] (P .zero) := by
    apply ex0Intro (s:=.zero)
    · exact ⟨trivial,trivial⟩
    · exact (under []).or_inl (eqRefl _)
  have step : D [P (.var x)] (P (.succ (.var x))) := by
    apply ex0Intro (s:=.var x)
    · exact ⟨trivial,trivial⟩
    · simp only [Q,Form.or,Form.subst0,Term.subst,xz,ite_false,ite_true]
      exact (under _).or_inr (eqRefl _)
  have d : D [] (.all0 x (P (.var x))) :=
    ind (.inr ⟨trivial,trivial⟩)
      (by simp [P,Q,Form.or,Form.ex0,SafeSubst0,Term.vars])
      (by simp [P,Q,Form.or,Form.ex0,SafeSubst0,Term.vars,Ne.symm xz])
      (by rwa [sub]) (by rw [sub]; exact step) (by simp)
  have e := all0Elim d a (by simp [P,Q,Form.or,Form.ex0,SafeSubst0,hz])
  rw [sub] at e
  change D [] (.or (.eq a .zero) (.ex0 z (.eq a (.succ (.var z)))))
  apply ex0Elim e
  · apply introImp
    let Δ := [Q a,Form.neg (.eq a .zero)]
    have h : D Δ (Q a) := hyp (by simp [Δ])
    have k : D Δ (.neg (.eq a .zero)) := hyp (by simp [Δ])
    exact ex0Self z (mp h k)
  · simp
  · simp [Form.or,Form.ex0,Form.freeNumVars,Term.vars,hz]

theorem addAssoc (t u w : Term) :
    Derives false (.eq (.add (.add t u) w) (.add t (.add u w))) := by
  let x := freshVar (t.vars ++ u.vars)
  have hx : x ∉ t.vars ∧ x ∉ u.vars := by simpa [x] using freshVar_not_mem (t.vars ++ u.vars)
  apply inductionAt (fun v => .eq (.add (.add t u) v) (.add t (.add u v))) x w trivial (fun _ => trivial)
  · intro v
    simp [Form.subst0,Term.subst,term_subst_of_not_mem t x v hx.1,term_subst_of_not_mem u x v hx.2]
  · exact eqTrans (addZ _) (eqSymm (congrAddRight t (addZ _)))
  · intro v h
    exact eqTrans (eqTrans (addS _ _) (congrSucc h))
      (eqSymm (eqTrans (congrAddRight t (addS u v)) (addS t _)))

theorem addComm (t u : Term) : Derives false (.eq (.add t u) (.add u t)) := by
  let x := freshVar t.vars
  have hx : x ∉ t.vars := freshVar_not_mem _
  apply inductionAt (fun v => .eq (.add t v) (.add v t)) x u trivial (fun _ => trivial)
  · intro v
    simp [Form.subst0,Term.subst,term_subst_of_not_mem t x v hx]
  · exact eqTrans (addZ _) (eqSymm (lift (zero_add t)))
  · intro v h
    exact eqTrans (eqTrans (addS _ _) (congrSucc h)) (eqSymm (lift (succ_add v t)))

theorem addCancelRight (t u w : Term) :
    Derives false (.imp (.eq (.add t w) (.add u w)) (.eq t u)) := by
  let x := freshVar (t.vars ++ u.vars)
  have hx : x ∉ t.vars ∧ x ∉ u.vars := by simpa [x] using freshVar_not_mem (t.vars ++ u.vars)
  let E (v : Term) := Form.eq (.add t v) (.add u v)
  apply inductionAt (fun v => .imp (E v) (.eq t u)) x w ⟨trivial,trivial⟩ (fun _ => ⟨trivial,trivial⟩)
  · intro v
    simp [E,Form.subst0,Term.subst,term_subst_of_not_mem t x v hx.1,term_subst_of_not_mem u x v hx.2]
  · apply introImp
    exact eqTrans (eqTrans (eqSymm (addZ _)) (hyp (p:=E .zero) (by simp))) (addZ _)
  · intro v h
    apply introImp
    apply mp (more _ h)
    exact succInject (eqTrans (eqTrans (eqSymm (addS t v)) (hyp (p:=E (.succ v)) (by simp))) (addS u v))

theorem addCancelLeft {a b c : Term} (h : D Γ (.eq (.add a b) (.add a c))) : D Γ (.eq b c) :=
  mp (lift (addCancelRight b c a)) (eqTrans (eqTrans (eqSymm (lift (addComm a b))) h) (lift (addComm a c)))

theorem succMul (t u : Term) :
    Derives false (.eq (.mul (.succ t) u) (.add (.mul t u) u)) := by
  let x := freshVar t.vars
  have hx : x ∉ t.vars := freshVar_not_mem _
  apply inductionAt (fun v => .eq (.mul (.succ t) v) (.add (.mul t v) v)) x u trivial (fun _ => trivial)
  · intro v
    simp [Form.subst0,Term.subst,term_subst_of_not_mem t x v hx]
  · exact eqTrans (mulZ _) (eqSymm (eqTrans (addZ _) (mulZ _)))
  · intro v h
    let a := Term.mul t v
    have swap : D [Form.eq (.mul (.succ t) v) (.add (.mul t v) v)] (.eq (.add (.add a v) t) (.add (.add a t) v)) :=
      eqTrans (eqTrans (lift (addAssoc a v t)) (congrAddRight a (lift (addComm v t))))
        (eqSymm (lift (addAssoc a t v)))
    exact eqTrans
      (eqTrans (eqTrans (mulS _ _) (congrAddLeft (.succ t) h)) (addS _ _))
      (eqTrans (congrSucc swap)
        (eqSymm (eqTrans (congrAddLeft (.succ v) (mulS t v)) (addS _ _))))

theorem addMul (a b c : Term) :
    Derives false (.eq (.mul (.add a b) c) (.add (.mul a c) (.mul b c))) := by
  let x := freshVar (a.vars ++ c.vars)
  have hx : x ∉ a.vars ∧ x ∉ c.vars := by simpa [x] using freshVar_not_mem (a.vars ++ c.vars)
  apply inductionAt (fun v => .eq (.mul (.add a v) c) (.add (.mul a c) (.mul v c))) x b trivial (fun _ => trivial)
  · intro v
    simp [Form.subst0,Term.subst,term_subst_of_not_mem a x v hx.1,term_subst_of_not_mem c x v hx.2]
  · exact eqTrans (congrMulLeft c (addZ a))
      (eqSymm (eqTrans (congrAddRight (.mul a c) (lift (zero_mul c))) (addZ _)))
  · intro v h
    exact eqTrans
      (eqTrans (congrMulLeft c (addS a v)) (lift (succMul (.add a v) c)))
      (eqTrans (congrAddLeft c h) (eqTrans (lift (addAssoc (.mul a c) (.mul v c) c))
        (congrAddRight (.mul a c) (eqSymm (lift (succMul v c))))))

end L2Logic.RCA0.Context
